//! c2zig — Standalone C-to-Zig 0.17 Transpiler
//!
//! Usage:
//!   c2zig <input.c> -o <output.zig> [--natural-zig] [--wasm] [--target <triple>] [-I <dir>] [-D <macro>]
//!   c2zig transpile --input <in.c> --output <out.zig> [options...]
//!   c2zig workspace --compile-commands <compile_commands.json> --output-dir <dir> [options...]
//!   c2zig audit <file.zig>
//!   c2zig --version | --help

const std = @import("std");
const pipeline = @import("pipeline.zig");

pub const VERSION = "0.1.0";

const USAGE =
    \\c2zig — Standalone C-to-Zig 0.17 transpiler
    \\
    \\Usage:
    \\  c2zig <input.c> -o <output.zig> [options]
    \\  c2zig transpile --input <in.c> --output <out.zig> [options]
    \\  c2zig workspace [options]
    \\  c2zig audit [options]
    \\
    \\Options:
    \\  -o, --output <path>       Output Zig source file
    \\  --natural-zig             Run Sema-verified natural unwrapper (zero wrapper disguises)
    \\  --wasm                    Target wasm32-freestanding (zero-import WebAssembly)
    \\  --target <triple>         Target triple (default: x86_64-linux-musl)
    \\  --pure-zig-abi            Emit pure-Zig ABI module
    \\  --idiomatic-slices        Lift pointer+length parameters to Zig slices
    \\  --zig-bin <path>          Path to Zig 0.17 executable (or set ZIG_BIN)
    \\  -I <dir>                  Add C include directory
    \\  -D <macro[=val]>          Define C preprocessor macro
    \\  -U <macro>                Undefine C preprocessor macro
    \\  -V, --version             Print version and exit
    \\  -h, --help                Show this help text
    \\
;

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
        try pipeline.runAuditCmd(gpa, io, args[1..]);
    } else if (std.mem.eql(u8, first, "smelt")) {
        try pipeline.runSmeltCmd(gpa, io, args[1..]);
    } else if (std.mem.eql(u8, first, "transpile")) {
        try pipeline.runTranspileCmd(gpa, io, args[1..]);
    } else if (std.mem.eql(u8, first, "project") or std.mem.eql(u8, first, "workspace")) {
        const Bridge = struct {
            fn call(g: std.mem.Allocator, i_io: std.Io, _: ?*anyopaque, sub_args: []const []const u8) anyerror!void {
                try pipeline.runTranspileCmd(g, i_io, sub_args);
            }
        };
        try pipeline.workspace.runProjectCmd(gpa, io, args[1..], null, Bridge.call);
    } else {
        // Ergonomic shorthand: c2zig <in.c> [--natural-zig] [--wasm] -o <out.zig>
        var fwd: std.ArrayListUnmanaged([]const u8) = .empty;
        defer fwd.deinit(gpa);
        try fwd.append(gpa, "transpile");

        var seen_input = false;
        var i: usize = 1;
        while (i < args.len) : (i += 1) {
            const a = args[i];
            if (std.mem.eql(u8, a, "-o")) {
                if (i + 1 >= args.len) return error.MissingOutputPath;
                try fwd.append(gpa, "--output");
                try fwd.append(gpa, args[i + 1]);
                i += 1;
            } else if (std.mem.eql(u8, a, "--wasm")) {
                try fwd.append(gpa, "--target");
                try fwd.append(gpa, "wasm32-freestanding");
            } else if (!seen_input and !std.mem.startsWith(u8, a, "-")) {
                try fwd.append(gpa, "--input");
                try fwd.append(gpa, a);
                seen_input = true;
            } else {
                try fwd.append(gpa, a);
            }
        }
        try pipeline.runTranspileCmd(gpa, io, fwd.items);
    }
}

test "pipeline and submodules" {
    _ = pipeline;
}
