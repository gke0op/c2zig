//! c2zig — Standalone C-to-Zig 0.17 Transpiler
//!
//! Usage:
//!   c2zig <input.c> -o <output.zig> [--natural-zig | --keep-wrappers] [--wasm] [--target <triple>] [-I <dir>] [-D <macro>]
//!   c2zig transpile --input <in.c> --output <out.zig> [options...]
//!   c2zig workspace --compile-commands <compile_commands.json> --output-dir <dir> [options...]
//!   c2zig audit <file_or_dir> [--strict] [--json <out.json>]
//!   c2zig --version | --help

const std = @import("std");
const builtin = @import("builtin");
const pipeline = @import("pipeline.zig");
const audit = @import("audit.zig");
const workspace = @import("workspace.zig");

const p_allocator_lift = @import("passes/allocator_lift.zig");
const p_aro_phase = @import("passes/aro_phase.zig");
const p_ast_canonicalizer = @import("passes/ast_canonicalizer.zig");
const p_context_hoist = @import("passes/context_hoist.zig");
const p_freestanding_rt = @import("passes/freestanding_rt.zig");
const p_multi_tu_purifier = @import("passes/multi_tu_purifier.zig");
const p_multi_tu_wasm = @import("passes/multi_tu_wasm.zig");
const p_natural_zig = @import("passes/natural_zig.zig");
const p_pointer_lift = @import("passes/pointer_lift.zig");
const p_prod_purifier = @import("passes/prod_purifier.zig");
const p_pure_abi_deep = @import("passes/pure_abi_deep.zig");
const p_pure_abi_purifier = @import("passes/pure_abi_purifier.zig");
const p_pure_abi_zero = @import("passes/pure_abi_zero.zig");
const p_simd_arena_wasm = @import("passes/simd_arena_wasm.zig");
const p_simd_lift = @import("passes/simd_lift.zig");
const p_simd_memfs = @import("passes/simd_memfs.zig");
const p_simd_vectorize = @import("passes/simd_vectorize.zig");
const p_sota_engine = @import("passes/sota_engine.zig");
const p_ssa_unframe = @import("passes/ssa_unframe.zig");
const p_static_extern_elim = @import("passes/static_extern_elim.zig");
const p_system_c_tail = @import("passes/system_c_tail.zig");
const p_tail_purifier = @import("passes/tail_purifier.zig");
const p_tile_zbuf_simd = @import("passes/tile_zbuf_simd.zig");
const p_ub_shield = @import("passes/ub_shield.zig");
const p_wasm_fast_opt = @import("passes/wasm_fast_opt.zig");
const p_wasm_tile_opt = @import("passes/wasm_tile_opt.zig");
const p_wasm_totality = @import("passes/wasm_totality.zig");
const p_wild_c_norm = @import("passes/wild_c_norm.zig");

pub const VERSION = "0.1.1";

const USAGE =
    \\c2zig — Standalone C-to-Zig 0.17 transpiler
    \\
    \\Usage:
    \\  c2zig <input.c> -o <output.zig> [options]
    \\  c2zig transpile --input <in.c> --output <out.zig> [options]
    \\  c2zig workspace --compile-commands <compile_commands.json> --output-dir <dir> [options]
    \\  c2zig audit <file_or_dir> [--strict] [--json <report.json>]
    \\
    \\Options:
    \\  -o, --output <path>       Output Zig source file
    \\  --natural-zig             Emit wrapper-free natural Zig (enabled by default)
    \\  --keep-wrappers           Retain internal C2z* type wrapper helpers
    \\  --wasm                    Target wasm32-freestanding (zero-import WebAssembly)
    \\  --target <triple>         Target triple (default: current host OS/CPU)
    \\  --pure-zig-abi            Emit idiomatic camelCase pure-Zig ABI module
    \\  --idiomatic-slices        Lift pointer+length parameters to Zig slices
    \\  --zig-bin <path>          Path to Zig 0.17 executable (or set ZIG_BIN)
    \\  --work-dir <dir>          Explicit scratch directory (default: unique /tmp/c2zig_work_*)
    \\  -I <dir>                  Add C include directory
    \\  -isystem <dir>            Add C system include directory
    \\  -D <macro[=val]>          Define C preprocessor macro
    \\  -U <macro>                Undefine C preprocessor macro
    \\  -V, --version             Print version and exit
    \\  -h, --help                Show this help text
    \\
;

var work_seq_counter: std.atomic.Value(u64) = .init(1);

pub fn defaultHostTargetTriple() []const u8 {
    return switch (builtin.os.tag) {
        .macos => switch (builtin.cpu.arch) {
            .aarch64 => "aarch64-macos",
            .x86_64 => "x86_64-macos",
            else => "aarch64-macos",
        },
        .linux => switch (builtin.cpu.arch) {
            .aarch64 => "aarch64-linux-gnu",
            .riscv64 => "riscv64-linux-gnu",
            else => "x86_64-linux-gnu",
        },
        else => "x86_64-linux-gnu",
    };
}

fn isTwoArgTranspileFlag(flag: []const u8) bool {
    const two_arg = [_][]const u8{
        "-o",
        "--output",
        "--input",
        "--report",
        "--oracle-tail",
        "--c-source",
        "--zig-bin",
        "--zig",
        "--target",
        "--work-dir",
        "--local-cache-dir",
        "--global-cache-dir",
        "--lock-path",
        "--c-abi-shim-out",
        "--max-sema-checks",
        "-I",
        "-isystem",
        "-D",
        "-U",
    };
    for (two_arg) |f| {
        if (std.mem.eql(u8, flag, f)) return true;
    }
    return false;
}

pub const NormalizedTranspileInvoke = struct {
    argv: [][]const u8,
    output_path: []const u8,
    target_triple: []const u8,
    zig_bin: []const u8,
    work_dir: []const u8,
    owns_work_dir: bool,
    natural_zig: bool,

    pub fn deinit(self: NormalizedTranspileInvoke, gpa: std.mem.Allocator) void {
        if (self.owns_work_dir) gpa.free(self.work_dir);
        gpa.free(self.argv);
    }
};

/// Normalizes either `c2zig <in.c> [flags...]` OR `c2zig transpile [flags...]` into a complete,
/// race-free `pipeline.runTranspileCmd` argv:
///   - Parses 2-arg flags (`-I <dir>`, `-D <macro>`, `-o <out>`, `--target <triple>`, etc.) in ANY position
///     without mistaking flag arguments for positional `<input.c>`.
///   - Defaults `--natural-zig` ON unless `--keep-wrappers` is passed.
///   - Defaults `--target` to `defaultHostTargetTriple()` unless `--target` or `--wasm` is supplied.
///   - Allocates a unique `/tmp/c2zig_work_<clock>_<seq>` workdir if `--work-dir` is omitted.
pub fn normalizeTranspileArgs(
    gpa: std.mem.Allocator,
    io: std.Io,
    raw_args: []const []const u8,
) !NormalizedTranspileInvoke {
    var fwd: std.ArrayListUnmanaged([]const u8) = .empty;
    errdefer fwd.deinit(gpa);
    try fwd.append(gpa, "transpile");

    const start_idx: usize = if (raw_args.len > 0 and std.mem.eql(u8, raw_args[0], "transpile")) 1 else 0;

    var seen_input = false;
    var output_path: []const u8 = "";
    var explicit_target: ?[]const u8 = null;
    var explicit_work_dir: ?[]const u8 = null;
    var zig_bin: []const u8 = "";
    var keep_wrappers = false;
    var saw_natural_flag = false;

    var i: usize = start_idx;
    while (i < raw_args.len) : (i += 1) {
        const a = raw_args[i];
        if (std.mem.eql(u8, a, "-o") or std.mem.eql(u8, a, "--output")) {
            if (i + 1 >= raw_args.len) return error.MissingOutputPath;
            output_path = raw_args[i + 1];
            try fwd.appendSlice(gpa, &.{ "--output", output_path });
            i += 1;
        } else if (std.mem.eql(u8, a, "--input")) {
            if (i + 1 >= raw_args.len) return error.MissingInputPath;
            seen_input = true;
            try fwd.appendSlice(gpa, &.{ "--input", raw_args[i + 1] });
            i += 1;
        } else if (std.mem.eql(u8, a, "--wasm")) {
            explicit_target = "wasm32-freestanding";
        } else if (std.mem.eql(u8, a, "--target")) {
            if (i + 1 >= raw_args.len) return error.MissingTargetTriple;
            explicit_target = raw_args[i + 1];
            i += 1;
        } else if (std.mem.eql(u8, a, "--work-dir")) {
            if (i + 1 >= raw_args.len) return error.MissingWorkDir;
            explicit_work_dir = raw_args[i + 1];
            i += 1;
        } else if (std.mem.eql(u8, a, "--zig-bin") or std.mem.eql(u8, a, "--zig")) {
            if (i + 1 >= raw_args.len) return error.MissingZigBin;
            zig_bin = raw_args[i + 1];
            try fwd.appendSlice(gpa, &.{ "--zig-bin", zig_bin });
            i += 1;
        } else if (std.mem.eql(u8, a, "--keep-wrappers")) {
            keep_wrappers = true;
        } else if (std.mem.eql(u8, a, "--natural-zig") or std.mem.eql(u8, a, "--no-wrappers")) {
            saw_natural_flag = true;
            keep_wrappers = false;
        } else if (isTwoArgTranspileFlag(a)) {
            if (i + 1 >= raw_args.len) return error.MissingFlagValue;
            try fwd.appendSlice(gpa, &.{ a, raw_args[i + 1] });
            i += 1;
        } else if (!std.mem.startsWith(u8, a, "-") and !seen_input) {
            seen_input = true;
            try fwd.appendSlice(gpa, &.{ "--input", a });
        } else {
            try fwd.append(gpa, a);
        }
    }

    const final_target = explicit_target orelse defaultHostTargetTriple();
    try fwd.appendSlice(gpa, &.{ "--target", final_target });

    const natural_on = !keep_wrappers or saw_natural_flag;
    if (!keep_wrappers) {
        try fwd.append(gpa, "--natural-zig");
    }

    const owns_work = (explicit_work_dir == null);
    const final_work_dir: []const u8 = if (explicit_work_dir) |ew|
        ew
    else blk_w: {
        const now_ns: u64 = @intCast(@max(@as(i96, 1), std.Io.Clock.awake.now(io).nanoseconds));
        const seq = work_seq_counter.fetchAdd(1, .monotonic);
        break :blk_w try std.fmt.allocPrint(gpa, "/tmp/c2zig_work_{d}_{d}", .{ now_ns, seq });
    };
    errdefer if (owns_work) gpa.free(final_work_dir);
    try fwd.appendSlice(gpa, &.{ "--work-dir", final_work_dir });

    if (std.mem.startsWith(u8, final_target, "wasm32-freestanding")) {
        const wasm_hdr_dir = try std.fmt.allocPrint(gpa, "{s}/wasm_c_headers", .{final_work_dir});
        defer gpa.free(wasm_hdr_dir);
        try p_freestanding_rt.materializeFreestandingC11Headers(io, wasm_hdr_dir);
        // Duplicate slice into `fwd`? Keep lifetime valid by allocating on `gpa`? To avoid leaks, allocate only when needed or store inside work_dir before cleanup:
    }

    return .{
        .argv = try fwd.toOwnedSlice(gpa),
        .output_path = output_path,
        .target_triple = final_target,
        .zig_bin = zig_bin,
        .work_dir = final_work_dir,
        .owns_work_dir = owns_work,
        .natural_zig = natural_on,
    };
}

const SemaCheckCtx = struct {
    zig_bin: []const u8,
    target_triple: []const u8,
    work_dir: []const u8,
};

fn verifyCandidateWithZigSema(
    gpa: std.mem.Allocator,
    io: std.Io,
    raw_ctx: ?*anyopaque,
    cand: [:0]const u8,
) anyerror!bool {
    const ctx: *const SemaCheckCtx = @ptrCast(@alignCast(raw_ctx.?));
    var tree = try std.zig.Ast.parse(gpa, cand, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) return false;

    std.Io.Dir.cwd().createDirPath(io, ctx.work_dir) catch {};
    const probe_path = try std.fmt.allocPrint(gpa, "{s}/c2z_post_sema_probe.zig", .{ctx.work_dir});
    defer gpa.free(probe_path);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = probe_path, .data = cand });
    defer std.Io.Dir.cwd().deleteFile(io, probe_path) catch {};

    const zig_exe = if (ctx.zig_bin.len > 0) ctx.zig_bin else "zig";
    const is_wasm = std.mem.startsWith(u8, ctx.target_triple, "wasm32");
    const argv_wasm = [_][]const u8{
        zig_exe,       "build-obj",
        "-fno-emit-bin",
        "-target",     ctx.target_triple,
        "-mcpu=generic+simd128",
        probe_path,
    };
    const argv_native = [_][]const u8{
        zig_exe,       "build-obj",
        "-fno-emit-bin",
        "-target",     ctx.target_triple,
        probe_path,
    };

    const res = std.process.run(gpa, io, .{
        .argv = if (is_wasm) &argv_wasm else &argv_native,
        .stderr_limit = .limited(512 << 10),
    }) catch return false;
    defer gpa.free(res.stdout);
    defer gpa.free(res.stderr);
    return switch (res.term) {
        .exited => |c| c == 0,
        else => false,
    };
}

fn postProcessTranspiledOutput(
    gpa: std.mem.Allocator,
    io: std.Io,
    inv: NormalizedTranspileInvoke,
) !void {
    if (inv.output_path.len == 0) return;
    const raw = std.Io.Dir.cwd().readFileAlloc(io, inv.output_path, gpa, .limited(64 << 20)) catch return;
    defer gpa.free(raw);

    var cur: [:0]u8 = try gpa.dupeSentinel(u8, raw, 0);
    defer gpa.free(cur);

    // 0. Prune unreferenced OS/SDK header tag/system types (`struct_*`, `union_*`, `__darwin_*`, etc.)
    {
        const pruned_sys = try p_natural_zig.pruneUnreferencedCSystemTypeDeclsAst(gpa, cur);
        gpa.free(cur);
        cur = pruned_sys;
    }

    // 1. Upgrade any stubbed `c2zHeapMalloc/Calloc/Realloc/Free` (`return null;`) to 16-byte-header zero-libc allocator
    {
        const up_heap = try p_pointer_lift.upgradeZeroLibcHeapHelpers(gpa, cur);
        gpa.free(cur);
        cur = up_heap;
    }

    // 1b. Lift any remaining direct `extern fn` stdlib/libm/string/ctype prototypes (`qsort`, `cos`, `sqrt`, `strlen`, etc.)
    if (std.mem.indexOf(u8, cur, "extern fn ") != null or std.mem.indexOf(u8, cur, "c2zExtSym(") != null) {
        const up_wasm = try p_wasm_totality.purifyWasmTotalityAst(gpa, cur);
        gpa.free(cur);
        cur = up_wasm;
    }

    // 2. Apply universal Pass 10i (`__v4su` wrapping) + Pass 10j (`@Vector` comparison `@select` masks)
    {
        const up_vec = try p_tail_purifier.applyUniversalVectorMaskFixes(gpa, cur);
        gpa.free(cur);
        cur = up_vec;
    }

    // 3. When `--natural-zig` is active, perform Sema-gated `[*c]T -> [*]T` / `?[*]T` promotion
    if (inv.natural_zig and std.mem.indexOf(u8, cur, "[*c]") != null) {
        var ctx = SemaCheckCtx{
            .zig_bin = inv.zig_bin,
            .target_triple = inv.target_triple,
            .work_dir = inv.work_dir,
        };
        const promoted = try p_natural_zig.promoteNaturalManyPointersSema(
            gpa,
            io,
            cur,
            @ptrCast(&ctx),
            verifyCandidateWithZigSema,
        );
        gpa.free(cur);
        cur = promoted;
    }

    if (!std.mem.eql(u8, cur, raw)) {
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = inv.output_path, .data = cur });
    }
}

fn executeNormalizedTranspile(
    gpa: std.mem.Allocator,
    io: std.Io,
    raw_args: []const []const u8,
) !void {
    const inv = try normalizeTranspileArgs(gpa, io, raw_args);
    defer inv.deinit(gpa);
    defer if (inv.owns_work_dir) {
        std.Io.Dir.cwd().deleteTree(io, inv.work_dir) catch {};
    };

    var run_argv: std.ArrayListUnmanaged([]const u8) = .empty;
    defer run_argv.deinit(gpa);
    try run_argv.appendSlice(gpa, inv.argv);

    var wasm_hdr_owned: ?[]u8 = null;
    defer if (wasm_hdr_owned) |p| gpa.free(p);
    if (std.mem.startsWith(u8, inv.target_triple, "wasm32-freestanding")) {
        const hdr_dir = try std.fmt.allocPrint(gpa, "{s}/wasm_c_headers", .{inv.work_dir});
        wasm_hdr_owned = hdr_dir;
        try p_freestanding_rt.materializeFreestandingC11Headers(io, hdr_dir);
        try run_argv.appendSlice(gpa, &.{ "-isystem", hdr_dir });
    }

    try pipeline.runTranspileCmd(gpa, io, run_argv.items);
    try postProcessTranspiledOutput(gpa, io, inv);
}

fn strLess(_: void, a: []const u8, b: []const u8) bool {
    return std.mem.order(u8, a, b) == .lt;
}

fn runEnhancedAuditCmd(gpa: std.mem.Allocator, io: std.Io, args: []const []const u8) !void {
    var target_path: []const u8 = "";
    var json_out: []const u8 = "";
    var strict = false;

    var i: usize = 1;
    while (i < args.len) : (i += 1) {
        const a = args[i];
        if (std.mem.eql(u8, a, "--strict")) {
            strict = true;
        } else if (std.mem.eql(u8, a, "--json") and i + 1 < args.len) {
            json_out = args[i + 1];
            i += 1;
        } else if (std.mem.eql(u8, a, "--input") and i + 1 < args.len) {
            target_path = args[i + 1];
            i += 1;
        } else if (!std.mem.startsWith(u8, a, "-") and target_path.len == 0) {
            target_path = a;
        }
    }
    if (target_path.len == 0) return error.MissingAuditTarget;

    const t0 = std.Io.Clock.awake.now(io);
    var total = audit.AuditSummary{};

    if (std.Io.Dir.cwd().openDir(io, target_path, .{ .iterate = true })) |dir_val| {
        var dir = dir_val;
        defer dir.close(io);

        var names: std.ArrayListUnmanaged([]const u8) = .empty;
        defer {
            for (names.items) |nm| gpa.free(nm);
            names.deinit(gpa);
        }
        var it = dir.iterate();
        while (try it.next(io)) |entry| {
            if (entry.kind == .file and std.mem.endsWith(u8, entry.name, ".zig")) {
                try names.append(gpa, try gpa.dupe(u8, entry.name));
            }
        }
        std.mem.sort([]const u8, names.items, {}, strLess);

        for (names.items) |fname| {
            const src = try dir.readFileAlloc(io, fname, gpa, .limited(1 << 24));
            defer gpa.free(src);
            const file_audit = try audit.auditSource(gpa, src);
            total.add(file_audit);
        }
    } else |_| {
        const src = try std.Io.Dir.cwd().readFileAlloc(io, target_path, gpa, .limited(1 << 24));
        defer gpa.free(src);
        total = try audit.auditSource(gpa, src);
    }

    const dt_ns = t0.untilNow(io, .awake).nanoseconds;
    const dt_ms: f64 = @as(f64, @floatFromInt(dt_ns)) / 1_000_000.0;

    const json_txt = try audit.formatJsonAlloc(gpa, total);
    defer gpa.free(json_txt);
    if (json_out.len > 0) {
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = json_out, .data = json_txt });
    }

    var out_buf: [4096]u8 = undefined;
    var stdout_w = std.Io.File.stdout().writer(io, &out_buf);
    try stdout_w.interface.print(
        "c2zig audit: files={d} code_lines={d} total_hits={d} hard_gates={} elapsed_ms={d:.2}\n{s}",
        .{ total.files, total.code_lines, total.totalHits(), total.passesHardZeroGates(), dt_ms, json_txt },
    );
    try stdout_w.interface.flush();

    if (strict and !total.passesHardZeroGates()) {
        return error.AuditHardZeroGatesFailed;
    }
}

fn writeStdout(io: std.Io, msg: []const u8) !void {
    var buf: [4096]u8 = undefined;
    var w = std.Io.File.stdout().writer(io, &buf);
    try w.interface.writeAll(msg);
    try w.interface.flush();
}

pub fn main(init: std.process.Init) !void {
    const gpa = std.heap.c_allocator;
    const io = init.io;

    const args = try init.minimal.args.toSlice(gpa);
    if (args.len < 2) {
        try writeStdout(io, USAGE);
        return;
    }

    const first = args[1];
    if (std.mem.eql(u8, first, "-h") or std.mem.eql(u8, first, "--help")) {
        try writeStdout(io, USAGE);
        return;
    }
    if (std.mem.eql(u8, first, "-V") or std.mem.eql(u8, first, "--version")) {
        try writeStdout(io, "c2zig " ++ VERSION ++ "\n");
        return;
    }

    if (std.mem.eql(u8, first, "audit")) {
        try runEnhancedAuditCmd(gpa, io, args[1..]);
    } else if (std.mem.eql(u8, first, "transpile")) {
        try executeNormalizedTranspile(gpa, io, args[1..]);
    } else if (std.mem.eql(u8, first, "project") or std.mem.eql(u8, first, "workspace")) {
        const Bridge = struct {
            fn call(g: std.mem.Allocator, i_io: std.Io, _: ?*anyopaque, sub_args: []const []const u8) anyerror!void {
                try executeNormalizedTranspile(g, i_io, sub_args);
            }
        };
        try workspace.runProjectCmd(gpa, io, args[1..], null, Bridge.call);
    } else {
        try executeNormalizedTranspile(gpa, io, args[1..]);
    }
}

test "all c2zig modules and 28 compiler passes" {
    _ = pipeline;
    _ = audit;
    _ = workspace;
    _ = p_allocator_lift;
    _ = p_aro_phase;
    _ = p_ast_canonicalizer;
    _ = p_context_hoist;
    _ = p_freestanding_rt;
    _ = p_multi_tu_purifier;
    _ = p_multi_tu_wasm;
    _ = p_natural_zig;
    _ = p_pointer_lift;
    _ = p_prod_purifier;
    _ = p_pure_abi_deep;
    _ = p_pure_abi_purifier;
    _ = p_pure_abi_zero;
    _ = p_simd_arena_wasm;
    _ = p_simd_lift;
    _ = p_simd_memfs;
    _ = p_simd_vectorize;
    _ = p_sota_engine;
    _ = p_ssa_unframe;
    _ = p_static_extern_elim;
    _ = p_system_c_tail;
    _ = p_tail_purifier;
    _ = p_tile_zbuf_simd;
    _ = p_ub_shield;
    _ = p_wasm_fast_opt;
    _ = p_wasm_tile_opt;
    _ = p_wasm_totality;
    _ = p_wild_c_norm;
}

test "CLI normalizeTranspileArgs handles 2-arg flags before positional input, default --natural-zig, and --keep-wrappers" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;

    const inv1 = try normalizeTranspileArgs(gpa, io, &.{
        "-I",       "inc/dir",
        "-D",       "FOO=1",
        "src/foo.c",
        "-o",       "out/foo.zig",
    });
    defer inv1.deinit(gpa);

    try std.testing.expectEqualStrings("out/foo.zig", inv1.output_path);
    try std.testing.expectEqualStrings(defaultHostTargetTriple(), inv1.target_triple);
    try std.testing.expect(inv1.natural_zig);
    try std.testing.expect(inv1.owns_work_dir);

    var found_input = false;
    var found_natural = false;
    for (inv1.argv, 0..) |tok, idx| {
        if (std.mem.eql(u8, tok, "--input") and idx + 1 < inv1.argv.len) {
            try std.testing.expectEqualStrings("src/foo.c", inv1.argv[idx + 1]);
            found_input = true;
        }
        if (std.mem.eql(u8, tok, "--natural-zig")) found_natural = true;
    }
    try std.testing.expect(found_input);
    try std.testing.expect(found_natural);

    const inv2 = try normalizeTranspileArgs(gpa, io, &.{
        "bar.c",
        "--wasm",
        "--keep-wrappers",
        "-o",
        "bar.zig",
    });
    defer inv2.deinit(gpa);
    try std.testing.expectEqualStrings("wasm32-freestanding", inv2.target_triple);
    try std.testing.expect(!inv2.natural_zig);
}

test "Pass 10i/10j universal @Vector comparison mask lowering and zero-libc heap upgrader pass hard-zero audit gates" {
    const gpa = std.testing.allocator;

    const raw_heap: [:0]const u8 =
        \\fn c2zHeapMalloc(sz: usize) ?*anyopaque {
        \\    if (@import("builtin").link_libc) return @import("std").c.malloc(sz);
        \\    return null;
        \\}
        \\fn c2zHeapFree(ptr: ?*anyopaque) void {
        \\    if (@import("builtin").link_libc) @import("std").c.free(ptr);
        \\}
        \\pub fn allocCheck(n: usize) u8 {
        \\    const p = c2zHeapMalloc(n) orelse return 0;
        \\    c2zHeapFree(p);
        \\    return 1;
        \\}
    ;
    const up_heap = try p_pointer_lift.upgradeZeroLibcHeapHelpers(gpa, raw_heap);
    defer gpa.free(up_heap);
    try std.testing.expect(std.mem.indexOf(u8, up_heap, "fn c2zZeroLibcAlloc(") != null);
    try std.testing.expect(std.mem.indexOf(u8, up_heap, "return null;\n}") == null);
    const heap_aud = try audit.auditSource(gpa, up_heap);
    try std.testing.expect(heap_aud.passesHardZeroGates());

    const raw_vec: [:0]const u8 =
        \\pub const Vec4i = @Vector(4, i32);
        \\pub const Vec4u = @Vector(4, u32);
        \\pub fn cmpMask(a: Vec4u, b: Vec4u) Vec4u {
        \\    return @bitCast(@as(Vec4i, @bitCast(a)) <= @as(Vec4i, @bitCast(b)));
        \\}
    ;
    const up_vec = try p_tail_purifier.applyUniversalVectorMaskFixes(gpa, raw_vec);
    defer gpa.free(up_vec);
    try std.testing.expect(std.mem.indexOf(u8, up_vec, "c2zVecMask(Vec4i,") != null);
    const vec_aud = try audit.auditSource(gpa, up_vec);
    try std.testing.expect(vec_aud.passesHardZeroGates());
}
