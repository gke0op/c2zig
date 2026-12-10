//! Live differential test suite: compiles C fixtures with `zig cc -O3` and
//! `c2zig` (`-OReleaseSafe`, zero `-lc` on native object builds), asserts bit-exact
//! output parity, verifies zero wrapper disguises, and checks zero-import
//! `wasm32-freestanding` linking across all 4 fixtures (`crc32`, `ringbuf`, `matrix3`, `rle`).

const std = @import("std");
const builtin = @import("builtin");
const build_options = @import("build_options");

fn exitedOk(term: anytype) bool {
    return switch (term) {
        .exited => |c| c == 0,
        else => false,
    };
}

/// Parses a WebAssembly binary and returns the number of entries in Section 2 (Import).
fn countWasmImports(wasm: []const u8) !usize {
    if (wasm.len < 8 or !std.mem.eql(u8, wasm[0..4], "\x00asm")) return error.InvalidWasmMagic;
    var pos: usize = 8;
    while (pos < wasm.len) {
        const sec_id = wasm[pos];
        pos += 1;
        const sec_len = try readUleb128(wasm, &pos);
        if (pos + sec_len > wasm.len) return error.TruncatedWasmSection;
        if (sec_id == 2) {
            var p = pos;
            return try readUleb128(wasm, &p);
        }
        pos += sec_len;
    }
    return 0;
}

fn readUleb128(buf: []const u8, pos: *usize) !usize {
    var result: usize = 0;
    var shift: u6 = 0;
    while (pos.* < buf.len) {
        const byte = buf[pos.*];
        pos.* += 1;
        result |= @as(usize, byte & 0x7F) << shift;
        if ((byte & 0x80) == 0) return result;
        shift += 7;
    }
    return error.TruncatedLeb128;
}

const DRIVER_C =
    \\#include <stdio.h>
    \\#include <stdint.h>
    \\#include <stddef.h>
    \\
    \\extern uint32_t crc32_ieee(const uint8_t *data, size_t len);
    \\extern uint64_t fnv1a_64(const uint8_t *data, size_t len);
    \\extern uint32_t bit_mix_summary(uint32_t seed, uint32_t rounds);
    \\extern uint32_t ring64_checksum(uint32_t ops);
    \\extern uint64_t mat3_workload(uint32_t steps);
    \\extern uint32_t rle_roundtrip_check(size_t n);
    \\
    \\int main(void) {
    \\    const uint8_t msg[] = "c2zig-deterministic-differential-proof-0123456789";
    \\    uint32_t c = crc32_ieee(msg, sizeof(msg) - 1);
    \\    uint64_t f = fnv1a_64(msg, sizeof(msg) - 1);
    \\    uint32_t b = bit_mix_summary(0xCAFEBABEu, 512);
    \\    uint32_t r = ring64_checksum(4096);
    \\    uint64_t m = mat3_workload(256);
    \\    uint32_t e = rle_roundtrip_check(2048);
    \\    printf("CRC=%08x FNV=%016llx BIT=%08x RING=%08x MAT=%016llx RLE=%08x\n",
    \\           c, (unsigned long long)f, b, r, (unsigned long long)m, e);
    \\    return 0;
    \\}
;

const FIXTURES = [_][]const u8{
    "crc32",
    "ringbuf",
    "matrix3",
    "rle",
};

test "live differential C vs c2zig --natural-zig bit-exact parity and zero-import wasm32" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    const zig_exe = build_options.zig_exe;
    const c2zig_bin = build_options.c2zig_bin;

    const work = "/tmp/c2zig_diff_test_work";
    std.Io.Dir.cwd().deleteTree(io, work) catch {};
    try std.Io.Dir.cwd().createDirPath(io, work);
    defer std.Io.Dir.cwd().deleteTree(io, work) catch {};

    const drv_path = work ++ "/driver.c";
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = drv_path, .data = DRIVER_C });

    const host_target = if (builtin.os.tag == .macos and builtin.cpu.arch == .aarch64)
        "aarch64-macos"
    else if (builtin.os.tag == .macos and builtin.cpu.arch == .x86_64)
        "x86_64-macos"
    else if (builtin.cpu.arch == .aarch64)
        "aarch64-linux-gnu"
    else
        "x86_64-linux-gnu";

    var zig_objs: std.ArrayListUnmanaged([]const u8) = .empty;
    defer {
        for (zig_objs.items) |p| gpa.free(p);
        zig_objs.deinit(gpa);
    }

    for (FIXTURES) |name| {
        const c_path = try std.fmt.allocPrint(gpa, "tests/fixtures/{s}.c", .{name});
        defer gpa.free(c_path);
        const z_path = try std.fmt.allocPrint(gpa, "{s}/{s}.zig", .{ work, name });
        defer gpa.free(z_path);
        const obj_path = try std.fmt.allocPrint(gpa, "{s}/{s}.o", .{ work, name });
        try zig_objs.append(gpa, obj_path);
        const wdir = try std.fmt.allocPrint(gpa, "{s}/w_{s}", .{ work, name });
        defer gpa.free(wdir);

        // 1. Transpile with ergonomic CLI: c2zig <in.c> --natural-zig -o <out.zig>
        const r_tr = try std.process.run(gpa, io, .{
            .argv = &.{
                c2zig_bin,     c_path,
                "--natural-zig",
                "--target",    host_target,
                "--zig-bin",   zig_exe,
                "--work-dir",  wdir,
                "-o",          z_path,
            },
            .stderr_limit = .limited(2 << 20),
        });
        defer gpa.free(r_tr.stdout);
        defer gpa.free(r_tr.stderr);
        if (!exitedOk(r_tr.term)) {
            std.debug.print("TRANSPILE FAILED ({s}):\n{s}\n{s}\n", .{ name, r_tr.stdout, r_tr.stderr });
            return error.TranspileFailed;
        }

        // 2. Assert zero wrapper disguises in --natural-zig output
        const z_src = try std.Io.Dir.cwd().readFileAlloc(io, z_path, gpa, .limited(8 << 20));
        defer gpa.free(z_src);
        try std.testing.expect(std.mem.indexOf(u8, z_src, "C2zCStruct") == null);
        try std.testing.expect(std.mem.indexOf(u8, z_src, "C2zCUnion") == null);
        try std.testing.expect(std.mem.indexOf(u8, z_src, "C2zCPtrLazy") == null);
        try std.testing.expect(std.mem.indexOf(u8, z_src, "C2zCFn") == null);

        // 3. Compile transpiled Zig to native object WITHOUT -lc (-OReleaseSafe)
        const emit_arg = try std.fmt.allocPrint(gpa, "-femit-bin={s}", .{obj_path});
        defer gpa.free(emit_arg);
        const r_obj = try std.process.run(gpa, io, .{
            .argv = &.{ zig_exe, "build-obj", "-OReleaseSafe", emit_arg, z_path },
            .stderr_limit = .limited(2 << 20),
        });
        defer gpa.free(r_obj.stdout);
        defer gpa.free(r_obj.stderr);
        if (!exitedOk(r_obj.term)) {
            std.debug.print("ZIG BUILD-OBJ FAILED ({s}):\n{s}\n", .{ name, r_obj.stderr });
            return error.ZigObjFailed;
        }

        // 4. Verify zero-import wasm32-freestanding executable link across ALL 4 fixtures (including rle.c)
        {
            const wasm_z = try std.fmt.allocPrint(gpa, "{s}/{s}_wasm.zig", .{ work, name });
            defer gpa.free(wasm_z);
            const wasm_bin = try std.fmt.allocPrint(gpa, "{s}/{s}.wasm", .{ work, name });
            defer gpa.free(wasm_bin);
            const wwdir = try std.fmt.allocPrint(gpa, "{s}/ww_{s}", .{ work, name });
            defer gpa.free(wwdir);

            const r_wtr = try std.process.run(gpa, io, .{
                .argv = &.{
                    c2zig_bin,     c_path,
                    "--natural-zig",
                    "--wasm",
                    "--zig-bin",   zig_exe,
                    "--work-dir",  wwdir,
                    "-o",          wasm_z,
                },
                .stderr_limit = .limited(2 << 20),
            });
            defer gpa.free(r_wtr.stdout);
            defer gpa.free(r_wtr.stderr);
            if (!exitedOk(r_wtr.term)) {
                std.debug.print("WASM TRANSPILE FAILED ({s}):\n{s}\n", .{ name, r_wtr.stderr });
                return error.WasmTranspileFailed;
            }

            const w_emit = try std.fmt.allocPrint(gpa, "-femit-bin={s}", .{wasm_bin});
            defer gpa.free(w_emit);
            const r_wlink = try std.process.run(gpa, io, .{
                .argv = &.{
                    zig_exe,               "build-exe",
                    "-OReleaseSafe",       "-fno-entry",
                    "-rdynamic",           "-target",
                    "wasm32-freestanding", w_emit,
                    wasm_z,
                },
                .stderr_limit = .limited(2 << 20),
            });
            defer gpa.free(r_wlink.stdout);
            defer gpa.free(r_wlink.stderr);
            if (!exitedOk(r_wlink.term)) {
                std.debug.print("WASM LINK FAILED ({s}):\n{s}\n", .{ name, r_wlink.stderr });
                return error.WasmLinkFailed;
            }

            const wasm_bytes = try std.Io.Dir.cwd().readFileAlloc(io, wasm_bin, gpa, .limited(8 << 20));
            defer gpa.free(wasm_bytes);
            const imports = try countWasmImports(wasm_bytes);
            try std.testing.expectEqual(@as(usize, 0), imports);
        }
    }

    // 5. Build C reference binary with `zig cc -O3`
    const ref_bin = work ++ "/diff_ref";
    const r_ref = try std.process.run(gpa, io, .{
        .argv = &.{
            zig_exe,                    "cc",
            "-O3",                      drv_path,
            "tests/fixtures/crc32.c",   "tests/fixtures/ringbuf.c",
            "tests/fixtures/matrix3.c", "tests/fixtures/rle.c",
            "-o",                       ref_bin,
        },
        .stderr_limit = .limited(2 << 20),
    });
    defer gpa.free(r_ref.stdout);
    defer gpa.free(r_ref.stderr);
    if (!exitedOk(r_ref.term)) {
        std.debug.print("C REF BUILD FAILED:\n{s}\n", .{r_ref.stderr});
        return error.RefBuildFailed;
    }

    // 6. Link transpiled zero-libc Zig objects with C driver
    const zig_bin = work ++ "/diff_zig";
    var ld_argv: std.ArrayListUnmanaged([]const u8) = .empty;
    defer ld_argv.deinit(gpa);
    try ld_argv.appendSlice(gpa, &.{ zig_exe, "cc", "-O3", drv_path });
    try ld_argv.appendSlice(gpa, zig_objs.items);
    try ld_argv.appendSlice(gpa, &.{ "-o", zig_bin });

    const r_ld = try std.process.run(gpa, io, .{
        .argv = ld_argv.items,
        .stderr_limit = .limited(2 << 20),
    });
    defer gpa.free(r_ld.stdout);
    defer gpa.free(r_ld.stderr);
    if (!exitedOk(r_ld.term)) {
        std.debug.print("ZIG LINK FAILED:\n{s}\n", .{r_ld.stderr});
        return error.ZigLinkFailed;
    }

    // 7. Execute both and assert bit-exact output parity (including RLE=437575b4)
    const out_ref = try std.process.run(gpa, io, .{ .argv = &.{ref_bin} });
    defer gpa.free(out_ref.stdout);
    defer gpa.free(out_ref.stderr);
    try std.testing.expect(exitedOk(out_ref.term));

    const out_zig = try std.process.run(gpa, io, .{ .argv = &.{zig_bin} });
    defer gpa.free(out_zig.stdout);
    defer gpa.free(out_zig.stderr);
    try std.testing.expect(exitedOk(out_zig.term));

    try std.testing.expectEqualStrings(out_ref.stdout, out_zig.stdout);
    try std.testing.expect(std.mem.indexOf(u8, out_zig.stdout, "RLE=437575b4") != null);
}
