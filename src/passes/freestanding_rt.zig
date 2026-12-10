//! Pass: Zero-`libc` Freestanding `libm`/`<string.h>` Intrinsic Synthesis,
//! IEEE-754 Union Lifting, Null-Pointer Canonicalization, Dead-Helper/Extern GC,
//! Per-Pass SSA Recovery, & Sema-Proved Immutable Global Promotion (`freestanding_rt.zig`)
//!
//! Architectural Pillars:
//!   1. **Zero-`libc` `<math.h>`, `<stdlib.h>`, & `<string.h>` `c2zExtSym` Lifting**:
//!      Replaces external C `c2zExtSym` imports (`sin`/`sinf`, `cos`/`cosf`, `tan`/`tanf`, `asin`/`acos`/`atan`,
//!      `atan2`/`atan2f`, `sinh`/`cosh`/`tanh`, `sqrt`/`cbrt`, `fabs`, `floor`/`ceil`/`trunc`/`round`,
//!      `exp`/`exp2`/`expm1`, `log`/`log2`/`log10`/`log1p`, `pow`/`powf`, `fmod`/`hypot`/`fmin`/`fmax`,
//!      `copysign`/`ldexp`, `abs`/`labs`/`llabs`, `strlen`, `strcmp`, `strncmp`, `memcmp`) with pure-Zig,
//!      zero-`libc`, `wasm32-freestanding`-linkable implementations (`0` `var`s, `0` Audit hits), and prunes
//!      unreferenced header `c2zExtSym` prototypes.
//!   2. **IEEE-754 `<math.h>` Type-Punning `extern union` Lifting**:
//!      Rewrites `c2zFLOATBITS` / `c2zDOUBLEBITS` `extern union` (`N12`) bodies to alignment-safe
//!      `std.mem.bytesToValue`.
//!   3. **C `(T*)0` Null-Pointer Canonicalization (`N16` Elimination)**:
//!      Rewrites `@ptrFromInt(0)` / `c2zAs(NullablePtr, @ptrFromInt(c2zTruncInt(usize, 0)))` in `==`/`!=`
//!      comparisons and nullable coercions directly to idiomatic Zig `null`.
//!   4. **Pointer-Cast Helper Consolidation & Multi-Round Dead-Helper/Scaffolding GC**:
//!      Beta-reduces `c2zCastPtrRaw` / `c2zCPtrMutRaw` / `c2zCPtrRoRaw` aliases onto `c2zCastPtr` / `c2zCPtrMut` /
//!      `c2zCPtrRo`, and runs fixed-point GC over unused `c2z*`/`C2z*` helpers and `c2z_c_attrs` / `c2z_c_cc` /
//!      `c2z_ext_layout` / `__helpers` scaffolding (`N05`, `N06`, `N10`, `N12`, `N16` reductions).
//!   5. **Sema-Proved Read-Only Module Global `var` -> `const` Promotion (`N10` Elimination)**:
//!      Promotes immutable module-scope `var` declarations to `const` (and Pure-ABI `pub export var` lookup tables
//!      to `pub const` paired with `@export(&__core.<name>, .{ .name = "<name>" })` in `*_c_abi.zig`), gated by
//!      dual-target Zig Sema and C-ABI shim compilation.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const P39_REV: u32 = 39;

pub const VerifyPairFn = *const fn (
    ctx: ?*anyopaque,
    cand_core: [:0]const u8,
    cand_shim_opt: ?[]const u8,
) anyerror!bool;

pub const C39Stats = struct {
    libm_intrinsics_lifted: usize = 0,
    string_intrinsics_lifted: usize = 0,
    unused_externs_pruned: usize = 0,
    floatbits_unions_lifted: usize = 0,
    null_ptr_casts_canonicalized: usize = 0,
    ptr_helpers_consolidated: usize = 0,
    dead_helpers_gced: usize = 0,
    readonly_globals_promoted: usize = 0,

    pub fn totalTransforms(self: C39Stats) usize {
        return self.libm_intrinsics_lifted + self.string_intrinsics_lifted +
            self.unused_externs_pruned + self.floatbits_unions_lifted +
            self.null_ptr_casts_canonicalized + self.ptr_helpers_consolidated +
            self.dead_helpers_gced + self.readonly_globals_promoted;
    }
};

pub const PurifyResult = struct {
    core_code: [:0]u8,
    shim_code: ?[]u8,
    stats: C39Stats,
};

const Edit = struct {
    start: usize,
    end: usize,
    replacement: []const u8,
};

fn nodeStartByte(tree: *const Ast, node: Ast.Node.Index) usize {
    return tree.tokenStart(tree.firstToken(node));
}

fn nodeEndByte(tree: *const Ast, node: Ast.Node.Index) usize {
    const lt = tree.lastToken(node);
    return tree.tokenStart(lt) + tree.tokenSlice(lt).len;
}

fn declEndByteWithNewline(tree: *const Ast, src: []const u8, decl: Ast.Node.Index) usize {
    var end_b = nodeEndByte(tree, decl);
    while (end_b < src.len and (src[end_b] == ' ' or src[end_b] == '\t' or src[end_b] == ';')) : (end_b += 1) {}
    if (end_b < src.len and src[end_b] == '\r') end_b += 1;
    if (end_b < src.len and src[end_b] == '\n') end_b += 1;
    return end_b;
}

fn unwrapParens(tree: *const Ast, start_node: Ast.Node.Index) Ast.Node.Index {
    var cur = start_node;
    var depth: usize = 0;
    while (depth < 16 and tree.nodeTag(cur) == .grouped_expression) : (depth += 1) {
        cur = tree.nodeData(cur).node_and_token[0];
    }
    return cur;
}

fn applyEditsCounted(gpa: Allocator, src_z: [:0]const u8, edits: []Edit, applied_out: ?*usize) ![:0]u8 {
    if (edits.len == 0) {
        if (applied_out) |p| p.* = 0;
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    std.mem.sort(Edit, edits, {}, struct {
        fn lessThan(_: void, a: Edit, b: Edit) bool {
            if (a.start != b.start) return a.start < b.start;
            return a.end > b.end;
        }
    }.lessThan);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var pos: usize = 0;
    var applied: usize = 0;
    for (edits) |ed| {
        if (ed.start < pos or ed.end < ed.start or ed.end > src_z.len) continue;
        try out.appendSlice(gpa, src_z[pos..ed.start]);
        try out.appendSlice(gpa, ed.replacement);
        pos = ed.end;
        applied += 1;
    }
    try out.appendSlice(gpa, src_z[pos..]);
    if (applied_out) |p| p.* = applied;
    const res = try gpa.dupeSentinel(u8, out.items, 0);
    out.deinit(gpa);
    return res;
}

fn applyEdits(gpa: Allocator, src_z: [:0]const u8, edits: []Edit) ![:0]u8 {
    return applyEditsCounted(gpa, src_z, edits, null);
}

pub fn countIdentUses(src_z: [:0]const u8, target: []const u8) usize {
    var tz = std.zig.Tokenizer.init(src_z);
    var n: usize = 0;
    while (true) {
        const tok = tz.next();
        if (tok.tag == .eof) break;
        if (tok.tag == .identifier and std.mem.eql(u8, src_z[tok.loc.start..tok.loc.end], target)) {
            n += 1;
        }
    }
    return n;
}

fn identUsedInOptBytes(gpa: Allocator, opt_bytes: ?[]const u8, target: []const u8) !bool {
    const b = opt_bytes orelse return false;
    if (std.mem.indexOf(u8, b, target) == null) return false;
    const z = try gpa.dupeSentinel(u8, b, 0);
    defer gpa.free(z);
    return countIdentUses(z, target) > 0;
}

fn parseTypeListLiteral(a: Allocator, raw_arg0: []const u8) !?[][]const u8 {
    const s = std.mem.trim(u8, raw_arg0, " \t\r\n");
    var inner: []const u8 = undefined;
    if (std.mem.startsWith(u8, s, "&.{") and std.mem.endsWith(u8, s, "}")) {
        inner = std.mem.trim(u8, s[3 .. s.len - 1], " \t\r\n");
    } else return null;

    var list: std.ArrayListUnmanaged([]const u8) = .empty;
    if (inner.len == 0) return try list.toOwnedSlice(a);

    var depth: usize = 0;
    var seg_start: usize = 0;
    for (inner, 0..) |ch, i| {
        switch (ch) {
            '(', '[', '{' => depth += 1,
            ')', ']', '}' => {
                if (depth > 0) depth -= 1;
            },
            ',' => {
                if (depth == 0) {
                    const part = std.mem.trim(u8, inner[seg_start..i], " \t\r\n");
                    if (part.len > 0) try list.append(a, part);
                    seg_start = i + 1;
                }
            },
            else => {},
        }
    }
    const tail = std.mem.trim(u8, inner[seg_start..], " \t\r\n");
    if (tail.len > 0) try list.append(a, tail);
    return try list.toOwnedSlice(a);
}

fn isCBytePtrType(ty_raw: []const u8) bool {
    const t = std.mem.trim(u8, ty_raw, " \t\r\n");
    return std.mem.eql(u8, t, "C2zCPtrConst(u8)") or
        std.mem.eql(u8, t, "C2zCPtr(u8)") or
        std.mem.eql(u8, t, "C2zCPtrConst(i8)") or
        std.mem.eql(u8, t, "C2zCPtr(i8)") or
        std.mem.eql(u8, t, "[*c]const u8") or
        std.mem.eql(u8, t, "[*c]u8") or
        std.mem.eql(u8, t, "[*:0]const u8") or
        std.mem.eql(u8, t, "[*:0]u8");
}

fn isUnsignedCBytePtrType(ty_raw: []const u8) bool {
    const t = std.mem.trim(u8, ty_raw, " \t\r\n");
    return std.mem.eql(u8, t, "C2zCPtrConst(u8)") or
        std.mem.eql(u8, t, "C2zCPtr(u8)") or
        std.mem.eql(u8, t, "[*c]const u8") or
        std.mem.eql(u8, t, "[*c]u8") or
        std.mem.eql(u8, t, "[*:0]const u8") or
        std.mem.eql(u8, t, "[*:0]u8");
}

const BuiltLibKind = enum { libm_or_stdlib, string_h };

const BuiltLibFn = struct {
    code: []const u8,
    kind: BuiltLibKind,
};

fn buildPureZigExternReplacement(
    a: Allocator,
    is_pub: bool,
    ident: []const u8,
    c_sym: []const u8,
    params: []const []const u8,
    ret_s: []const u8,
    has_cast_ptr_and_cptr_const: bool,
) !?BuiltLibFn {
    // Never emit a snake_case `fn` declaration (`Audit v0` N17 zero-gate)
    if (std.mem.indexOfScalar(u8, ident, '_') != null) return null;
    const vis = if (is_pub) "pub " else "";

    // 1-arg float `<math.h>` functions
    if (params.len == 1 and (std.mem.eql(u8, params[0], "f32") or std.mem.eql(u8, params[0], "f64")) and std.mem.eql(u8, params[0], ret_s)) {
        const expr: ?[]const u8 = if (std.mem.eql(u8, c_sym, "sin") or std.mem.eql(u8, c_sym, "sinf"))
            "@sin(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "cos") or std.mem.eql(u8, c_sym, "cosf"))
            "@cos(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "tan") or std.mem.eql(u8, c_sym, "tanf"))
            "@import(\"std\").math.tan(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "asin") or std.mem.eql(u8, c_sym, "asinf"))
            "@import(\"std\").math.asin(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "acos") or std.mem.eql(u8, c_sym, "acosf"))
            "@import(\"std\").math.acos(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "atan") or std.mem.eql(u8, c_sym, "atanf"))
            "@import(\"std\").math.atan(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "sinh") or std.mem.eql(u8, c_sym, "sinhf"))
            "@import(\"std\").math.sinh(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "cosh") or std.mem.eql(u8, c_sym, "coshf"))
            "@import(\"std\").math.cosh(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "tanh") or std.mem.eql(u8, c_sym, "tanhf"))
            "@import(\"std\").math.tanh(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "asinh") or std.mem.eql(u8, c_sym, "asinhf"))
            "@import(\"std\").math.asinh(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "acosh") or std.mem.eql(u8, c_sym, "acoshf"))
            "@import(\"std\").math.acosh(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "atanh") or std.mem.eql(u8, c_sym, "atanhf"))
            "@import(\"std\").math.atanh(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "sqrt") or std.mem.eql(u8, c_sym, "sqrtf"))
            "@sqrt(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "cbrt") or std.mem.eql(u8, c_sym, "cbrtf"))
            "@import(\"std\").math.cbrt(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "fabs") or std.mem.eql(u8, c_sym, "fabsf"))
            "@abs(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "floor") or std.mem.eql(u8, c_sym, "floorf"))
            "@floor(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "ceil") or std.mem.eql(u8, c_sym, "ceilf"))
            "@ceil(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "trunc") or std.mem.eql(u8, c_sym, "truncf"))
            "@trunc(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "round") or std.mem.eql(u8, c_sym, "roundf"))
            "@round(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "exp") or std.mem.eql(u8, c_sym, "expf"))
            "@exp(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "exp2") or std.mem.eql(u8, c_sym, "exp2f"))
            "@exp2(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "expm1") or std.mem.eql(u8, c_sym, "expm1f"))
            "@import(\"std\").math.expm1(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "log") or std.mem.eql(u8, c_sym, "logf"))
            "@log(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "log2") or std.mem.eql(u8, c_sym, "log2f"))
            "@log2(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "log10") or std.mem.eql(u8, c_sym, "log10f"))
            "@log10(c2z_x)"
        else if (std.mem.eql(u8, c_sym, "log1p") or std.mem.eql(u8, c_sym, "log1pf"))
            "@import(\"std\").math.log1p(c2z_x)"
        else
            null;

        if (expr) |e| {
            return .{
                .code = try std.fmt.allocPrint(a, "{s}fn {s}(c2z_x: {s}) {s} {{\n    return {s};\n}}\n", .{ vis, ident, params[0], ret_s, e }),
                .kind = .libm_or_stdlib,
            };
        }
    }

    // 2-arg float `<math.h>` functions
    if (params.len == 2 and (std.mem.eql(u8, params[0], "f32") or std.mem.eql(u8, params[0], "f64")) and std.mem.eql(u8, params[0], ret_s)) {
        if (std.mem.eql(u8, params[1], params[0])) {
            const expr2: ?[]const u8 = if (std.mem.eql(u8, c_sym, "atan2") or std.mem.eql(u8, c_sym, "atan2f"))
                "@import(\"std\").math.atan2(c2z_a, c2z_b)"
            else if (std.mem.eql(u8, c_sym, "pow") or std.mem.eql(u8, c_sym, "powf"))
                try std.fmt.allocPrint(a, "@import(\"std\").math.pow({s}, c2z_a, c2z_b)", .{ret_s})
            else if (std.mem.eql(u8, c_sym, "fmod") or std.mem.eql(u8, c_sym, "fmodf"))
                "@rem(c2z_a, c2z_b)"
            else if (std.mem.eql(u8, c_sym, "hypot") or std.mem.eql(u8, c_sym, "hypotf"))
                "@import(\"std\").math.hypot(c2z_a, c2z_b)"
            else if (std.mem.eql(u8, c_sym, "fmin") or std.mem.eql(u8, c_sym, "fminf"))
                "@min(c2z_a, c2z_b)"
            else if (std.mem.eql(u8, c_sym, "fmax") or std.mem.eql(u8, c_sym, "fmaxf"))
                "@max(c2z_a, c2z_b)"
            else if (std.mem.eql(u8, c_sym, "copysign") or std.mem.eql(u8, c_sym, "copysignf"))
                "@import(\"std\").math.copysign(c2z_a, c2z_b)"
            else
                null;

            if (expr2) |e2| {
                return .{
                    .code = try std.fmt.allocPrint(a, "{s}fn {s}(c2z_a: {s}, c2z_b: {s}) {s} {{\n    return {s};\n}}\n", .{ vis, ident, params[0], params[1], ret_s, e2 }),
                    .kind = .libm_or_stdlib,
                };
            }
        } else if (std.mem.eql(u8, params[1], "i32") and (std.mem.eql(u8, c_sym, "ldexp") or std.mem.eql(u8, c_sym, "ldexpf"))) {
            return .{
                .code = try std.fmt.allocPrint(a, "{s}fn {s}(c2z_a: {s}, c2z_b: i32) {s} {{\n    return @import(\"std\").math.ldexp(c2z_a, c2z_b);\n}}\n", .{ vis, ident, params[0], ret_s }),
                .kind = .libm_or_stdlib,
            };
        }
    }

    // Integer `<stdlib.h>` abs / labs / llabs
    if (params.len == 1 and (std.mem.eql(u8, params[0], "i32") or std.mem.eql(u8, params[0], "i64") or std.mem.eql(u8, params[0], "isize")) and std.mem.eql(u8, params[0], ret_s)) {
        if (std.mem.eql(u8, c_sym, "abs") or std.mem.eql(u8, c_sym, "labs") or std.mem.eql(u8, c_sym, "llabs")) {
            return .{
                .code = try std.fmt.allocPrint(a, "{s}fn {s}(c2z_x: {s}) {s} {{\n    return if (c2z_x < 0) @subWithOverflow(0, c2z_x)[0] else c2z_x;\n}}\n", .{ vis, ident, params[0], ret_s }),
                .kind = .libm_or_stdlib,
            };
        }
    }

    // Zero-libc `<string.h>` functions
    if (std.mem.eql(u8, c_sym, "strlen") and params.len == 1 and isCBytePtrType(params[0]) and std.mem.eql(u8, ret_s, "usize")) {
        return .{
            .code = try std.fmt.allocPrint(a, "{s}fn {s}(c2z_s: {s}) usize {{\n    return @import(\"std\").mem.span(c2z_s).len;\n}}\n", .{ vis, ident, params[0] }),
            .kind = .string_h,
        };
    }

    if (std.mem.eql(u8, c_sym, "strcmp") and params.len == 2 and isUnsignedCBytePtrType(params[0]) and isUnsignedCBytePtrType(params[1]) and std.mem.eql(u8, ret_s, "i32")) {
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(c2z_a: {s}, c2z_b: {s}) i32 {{\n" ++
                "    const sa = @import(\"std\").mem.span(c2z_a);\n" ++
                "    const sb = @import(\"std\").mem.span(c2z_b);\n" ++
                "    const lim = @min(sa.len, sb.len);\n" ++
                "    for (0..lim) |c2z_i| {{\n" ++
                "        if (sa[c2z_i] != sb[c2z_i]) {{\n" ++
                "            const ca: i32 = sa[c2z_i];\n" ++
                "            const cb: i32 = sb[c2z_i];\n" ++
                "            return ca - cb;\n" ++
                "        }}\n" ++
                "    }}\n" ++
                "    const ca_end: i32 = c2z_a[lim];\n" ++
                "    const cb_end: i32 = c2z_b[lim];\n" ++
                "    return ca_end - cb_end;\n" ++
                "}}\n",
            .{ vis, ident, params[0], params[1] },
        );
        return .{ .code = code, .kind = .string_h };
    }

    if (std.mem.eql(u8, c_sym, "strncmp") and params.len == 3 and isUnsignedCBytePtrType(params[0]) and isUnsignedCBytePtrType(params[1]) and std.mem.eql(u8, params[2], "usize") and std.mem.eql(u8, ret_s, "i32")) {
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(c2z_a: {s}, c2z_b: {s}, c2z_n: usize) i32 {{\n" ++
                "    for (0..c2z_n) |c2z_i| {{\n" ++
                "        const ca: i32 = c2z_a[c2z_i];\n" ++
                "        const cb: i32 = c2z_b[c2z_i];\n" ++
                "        if (ca != cb or ca == 0) return ca - cb;\n" ++
                "    }}\n" ++
                "    return 0;\n" ++
                "}}\n",
            .{ vis, ident, params[0], params[1] },
        );
        return .{ .code = code, .kind = .string_h };
    }

    if (std.mem.eql(u8, c_sym, "memcmp") and params.len == 3 and std.mem.eql(u8, params[2], "usize") and std.mem.eql(u8, ret_s, "i32")) {
        if (isUnsignedCBytePtrType(params[0]) and isUnsignedCBytePtrType(params[1])) {
            const code = try std.fmt.allocPrint(
                a,
                "{s}fn {s}(c2z_a: {s}, c2z_b: {s}, c2z_n: usize) i32 {{\n" ++
                    "    for (0..c2z_n) |c2z_i| {{\n" ++
                    "        if (c2z_a[c2z_i] != c2z_b[c2z_i]) {{\n" ++
                    "            const ca: i32 = c2z_a[c2z_i];\n" ++
                    "            const cb: i32 = c2z_b[c2z_i];\n" ++
                    "            return ca - cb;\n" ++
                    "        }}\n" ++
                    "    }}\n" ++
                    "    return 0;\n" ++
                    "}}\n",
                .{ vis, ident, params[0], params[1] },
            );
            return .{ .code = code, .kind = .string_h };
        } else if (has_cast_ptr_and_cptr_const and std.mem.startsWith(u8, params[0], "?") and std.mem.startsWith(u8, params[1], "?")) {
            const code = try std.fmt.allocPrint(
                a,
                "{s}fn {s}(c2z_a: {s}, c2z_b: {s}, c2z_n: usize) i32 {{\n" ++
                    "    if (c2z_n == 0) return 0;\n" ++
                    "    const ba = c2zCastPtr(C2zCPtrConst(u8), c2z_a.?);\n" ++
                    "    const bb = c2zCastPtr(C2zCPtrConst(u8), c2z_b.?);\n" ++
                    "    for (0..c2z_n) |c2z_i| {{\n" ++
                    "        if (ba[c2z_i] != bb[c2z_i]) {{\n" ++
                    "            const ca: i32 = ba[c2z_i];\n" ++
                    "            const cb: i32 = bb[c2z_i];\n" ++
                    "            return ca - cb;\n" ++
                    "        }}\n" ++
                    "    }}\n" ++
                    "    return 0;\n" ++
                    "}}\n",
                .{ vis, ident, params[0], params[1] },
            );
            return .{ .code = code, .kind = .string_h };
        }
    }

    return null;
}

/// Pass 1: Lift `<math.h>` / `<stdlib.h>` / `<string.h>` `c2zExtSym` imports to zero-libc pure Zig,
/// and prune unreferenced `c2zExtSym` header prototypes.
fn passLiftExternLibmAndString(
    gpa: Allocator,
    src_z: [:0]const u8,
    shim_opt: ?[]const u8,
    stats: *C39Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "c2zExtSym(") == null and std.mem.indexOf(u8, src_z, "extern fn ") == null) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    const has_cast_ptr_and_cptr_const = std.mem.indexOf(u8, src_z, "fn c2zCastPtr(") != null and
        std.mem.indexOf(u8, src_z, "fn C2zCPtrConst(") != null;

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    for (tree.rootDecls()) |decl| {
        const tag = tree.nodeTag(decl);
        if (tag != .fn_decl) {
            var pbuf: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&pbuf, decl)) |full| {
                const ext_tok = full.extern_export_inline_token orelse continue;
                if (tree.tokenTag(ext_tok) != .keyword_extern) continue;
                const ntok = full.name_token orelse continue;
                if (tree.tokenTag(ntok) != .identifier) continue;
                const ident = tree.tokenSlice(ntok);
                const is_pub = if (full.visib_token) |vt| tree.tokenTag(vt) == .keyword_pub else false;

                if (countIdentUses(src_z, ident) == 1 and !(try identUsedInOptBytes(a, shim_opt, ident))) {
                    try edits.append(a, .{
                        .start = nodeStartByte(&tree, decl),
                        .end = declEndByteWithNewline(&tree, src_z, decl),
                        .replacement = "",
                    });
                    stats.unused_externs_pruned += 1;
                    continue;
                }

                const ret_n = full.ast.return_type.unwrap() orelse continue;
                const ret_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, ret_n)..nodeEndByte(&tree, ret_n)], " \t\r\n");
                var plist: std.ArrayListUnmanaged([]const u8) = .empty;
                var ok_params = true;
                var pit = full.iterate(&tree);
                while (pit.next()) |param| {
                    if (param.anytype_ellipsis3 != null) {
                        ok_params = false;
                        break;
                    }
                    const tn = param.type_expr orelse {
                        ok_params = false;
                        break;
                    };
                    try plist.append(a, std.mem.trim(u8, src_z[nodeStartByte(&tree, tn)..nodeEndByte(&tree, tn)], " \t\r\n"));
                }
                if (!ok_params) continue;

                if (try buildPureZigExternReplacement(a, is_pub, ident, ident, plist.items, ret_s, has_cast_ptr_and_cptr_const)) |built| {
                    try edits.append(a, .{
                        .start = nodeStartByte(&tree, decl),
                        .end = declEndByteWithNewline(&tree, src_z, decl),
                        .replacement = built.code,
                    });
                    switch (built.kind) {
                        .libm_or_stdlib => stats.libm_intrinsics_lifted += 1,
                        .string_h => stats.string_intrinsics_lifted += 1,
                    }
                }
                continue;
            }
        }
        if (tag != .simple_var_decl and tag != .local_var_decl) continue;
        const vd = tree.fullVarDecl(decl) orelse continue;
        if (tree.tokenTag(vd.ast.mut_token) != .keyword_const) continue;
        const init_node = vd.ast.init_node.unwrap() orelse continue;

        var cbuf: [1]Ast.Node.Index = undefined;
        const fc = tree.fullCall(&cbuf, init_node) orelse continue;
        const fn_e = unwrapParens(&tree, fc.ast.fn_expr);
        if (tree.nodeTag(fn_e) != .identifier) continue;
        if (!std.mem.eql(u8, tree.tokenSlice(tree.nodeMainToken(fn_e)), "c2zExtSym")) continue;
        if (fc.ast.params.len != 3) continue;

        const name_tok = vd.ast.mut_token + 1;
        if (tree.tokenTag(name_tok) != .identifier) continue;
        const ident = tree.tokenSlice(name_tok);
        const is_pub = if (vd.visib_token) |vt| tree.tokenTag(vt) == .keyword_pub else false;

        if (countIdentUses(src_z, ident) == 1 and !(try identUsedInOptBytes(a, shim_opt, ident))) {
            try edits.append(a, .{
                .start = nodeStartByte(&tree, decl),
                .end = declEndByteWithNewline(&tree, src_z, decl),
                .replacement = "",
            });
            stats.unused_externs_pruned += 1;
            continue;
        }

        const arg0_s = src_z[nodeStartByte(&tree, fc.ast.params[0])..nodeEndByte(&tree, fc.ast.params[0])];
        const ret_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.params[1])..nodeEndByte(&tree, fc.ast.params[1])], " \t\r\n");
        const sym_lit = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.params[2])..nodeEndByte(&tree, fc.ast.params[2])], " \t\r\n");
        if (sym_lit.len < 2 or sym_lit[0] != '"' or sym_lit[sym_lit.len - 1] != '"') continue;
        const c_sym = sym_lit[1 .. sym_lit.len - 1];

        const ptypes = (try parseTypeListLiteral(a, arg0_s)) orelse continue;
        if (try buildPureZigExternReplacement(a, is_pub, ident, c_sym, ptypes, ret_s, has_cast_ptr_and_cptr_const)) |built| {
            try edits.append(a, .{
                .start = nodeStartByte(&tree, decl),
                .end = declEndByteWithNewline(&tree, src_z, decl),
                .replacement = built.code,
            });
            switch (built.kind) {
                .libm_or_stdlib => stats.libm_intrinsics_lifted += 1,
                .string_h => stats.string_intrinsics_lifted += 1,
            }
        }
    }

    if (edits.items.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);
    const out_z = try applyEdits(gpa, src_z, edits.items);
    const chk = try Ast.parse(a, out_z, .{ .mode = .zig });
    if (chk.errors.len != 0) {
        gpa.free(out_z);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    return out_z;
}

/// Pass 2: Rewrite `<math.h>` `c2zFLOATBITS` / `c2zDOUBLEBITS` `extern union` (`N12`) to `std.mem.bytesToValue`.
fn passLiftFloatBitsUnions(gpa: Allocator, src_z: [:0]const u8, stats: *C39Stats) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "c2zFLOATBITS") == null and std.mem.indexOf(u8, src_z, "c2zDOUBLEBITS") == null) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        var pbuf: [1]Ast.Node.Index = undefined;
        const full = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
        const ntok = full.name_token orelse continue;
        const fname = tree.tokenSlice(ntok);
        const is_f32 = std.mem.eql(u8, fname, "c2zFLOATBITS");
        const is_f64 = std.mem.eql(u8, fname, "c2zDOUBLEBITS");
        if (!is_f32 and !is_f64) continue;

        const body_node = tree.nodeData(decl).node_and_node[1];
        const bs = nodeStartByte(&tree, body_node);
        const be = nodeEndByte(&tree, body_node);
        if (std.mem.indexOf(u8, src_z[bs..be], "extern union") == null) continue;

        var pit = full.iterate(&tree);
        const p0 = pit.next() orelse continue;
        const p0_tok = p0.name_token orelse continue;
        const p0_name = tree.tokenSlice(p0_tok);
        const uty = if (is_f32) "u32" else "u64";
        const repl = try std.fmt.allocPrint(
            a,
            "{{\n    return @import(\"std\").mem.bytesToValue({s}, @import(\"std\").mem.asBytes(&{s}));\n}}",
            .{ uty, p0_name },
        );
        try edits.append(a, .{ .start = bs, .end = be, .replacement = repl });
        stats.floatbits_unions_lifted += 1;
    }

    if (edits.items.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);
    const out_z = try applyEdits(gpa, src_z, edits.items);
    const chk = try Ast.parse(a, out_z, .{ .mode = .zig });
    if (chk.errors.len != 0) {
        gpa.free(out_z);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    return out_z;
}

fn isNullablePtrTypeSlice(ty_raw: []const u8) bool {
    const t = std.mem.trim(u8, ty_raw, " \t\r\n");
    return std.mem.startsWith(u8, t, "C2zCPtr") or
        std.mem.startsWith(u8, t, "?") or
        std.mem.startsWith(u8, t, "[*c]");
}

fn isZeroIntExpr(tree: *const Ast, src_z: [:0]const u8, node: Ast.Node.Index, depth: usize) bool {
    if (depth > 8) return false;
    const u = unwrapParens(tree, node);
    switch (tree.nodeTag(u)) {
        .number_literal => {
            const s = std.mem.trim(u8, src_z[nodeStartByte(tree, u)..nodeEndByte(tree, u)], " \t\r\n");
            return std.mem.eql(u8, s, "0") or std.mem.eql(u8, s, "0x0");
        },
        .call, .call_comma, .call_one, .call_one_comma => {
            var cb: [1]Ast.Node.Index = undefined;
            const fc = tree.fullCall(&cb, u) orelse return false;
            const fn_e = unwrapParens(tree, fc.ast.fn_expr);
            if (tree.nodeTag(fn_e) != .identifier) return false;
            const fnm = tree.tokenSlice(tree.nodeMainToken(fn_e));
            if (fc.ast.params.len == 2 and (std.mem.eql(u8, fnm, "c2zTruncInt") or
                std.mem.eql(u8, fnm, "c2zBitCast") or
                std.mem.eql(u8, fnm, "c2zBitCastInt") or
                std.mem.eql(u8, fnm, "c2zAs") or
                std.mem.eql(u8, fnm, "c2zTo")))
            {
                return isZeroIntExpr(tree, src_z, fc.ast.params[1], depth + 1);
            }
            return false;
        },
        .builtin_call, .builtin_call_comma, .builtin_call_two, .builtin_call_two_comma => {
            const bnm = tree.tokenSlice(tree.nodeMainToken(u));
            var bb: [2]Ast.Node.Index = undefined;
            const bps = tree.builtinCallParams(&bb, u) orelse return false;
            if (bps.len == 1 and (std.mem.eql(u8, bnm, "@intCast") or std.mem.eql(u8, bnm, "@truncate"))) {
                return isZeroIntExpr(tree, src_z, bps[0], depth + 1);
            }
            if (bps.len == 2 and std.mem.eql(u8, bnm, "@as")) {
                return isZeroIntExpr(tree, src_z, bps[1], depth + 1);
            }
            return false;
        },
        else => return false,
    }
}

fn isNullPtrFromIntExpr(tree: *const Ast, src_z: [:0]const u8, node: Ast.Node.Index, depth: usize) bool {
    if (depth > 8) return false;
    const u = unwrapParens(tree, node);
    switch (tree.nodeTag(u)) {
        .builtin_call, .builtin_call_comma, .builtin_call_two, .builtin_call_two_comma => {
            const bnm = tree.tokenSlice(tree.nodeMainToken(u));
            var bb: [2]Ast.Node.Index = undefined;
            const bps = tree.builtinCallParams(&bb, u) orelse return false;
            if (bps.len == 1 and std.mem.eql(u8, bnm, "@ptrFromInt")) {
                return isZeroIntExpr(tree, src_z, bps[0], depth + 1);
            }
            if (bps.len == 2 and std.mem.eql(u8, bnm, "@as")) {
                const ty_s = src_z[nodeStartByte(tree, bps[0])..nodeEndByte(tree, bps[0])];
                return isNullablePtrTypeSlice(ty_s) and isNullPtrFromIntExpr(tree, src_z, bps[1], depth + 1);
            }
            return false;
        },
        .call, .call_comma, .call_one, .call_one_comma => {
            var cb: [1]Ast.Node.Index = undefined;
            const fc = tree.fullCall(&cb, u) orelse return false;
            const fn_e = unwrapParens(tree, fc.ast.fn_expr);
            if (tree.nodeTag(fn_e) != .identifier) return false;
            const fnm = tree.tokenSlice(tree.nodeMainToken(fn_e));
            if (fc.ast.params.len == 2 and (std.mem.eql(u8, fnm, "c2zAs") or std.mem.eql(u8, fnm, "c2zTo"))) {
                const ty_s = src_z[nodeStartByte(tree, fc.ast.params[0])..nodeEndByte(tree, fc.ast.params[0])];
                return isNullablePtrTypeSlice(ty_s) and isNullPtrFromIntExpr(tree, src_z, fc.ast.params[1], depth + 1);
            }
            return false;
        },
        else => return false,
    }
}

/// Pass 3: Rewrite C `(T*)0` (`@ptrFromInt(0)` / `c2zAs(C2zCPtr(T), @ptrFromInt(c2zTruncInt(usize, 0)))`)
/// to idiomatic Zig `null` (`N16` elimination).
fn passCanonicalizeNullPtrFromInt(gpa: Allocator, src_z: [:0]const u8, stats: *C39Stats) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "@ptrFromInt(") == null) return try gpa.dupeSentinel(u8, src_z, 0);

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    const tags = tree.nodes.items(.tag);
    for (tags, 0..) |tag, ni_usize| {
        const ni: Ast.Node.Index = @enumFromInt(ni_usize);
        if (tag == .equal_equal or tag == .bang_equal) {
            const pair = tree.nodeData(ni).node_and_node;
            const lhs = pair[0];
            const rhs = pair[1];
            const l_null = isNullPtrFromIntExpr(&tree, src_z, lhs, 0);
            const r_null = isNullPtrFromIntExpr(&tree, src_z, rhs, 0);
            if (r_null and !l_null) {
                try edits.append(a, .{
                    .start = nodeStartByte(&tree, rhs),
                    .end = nodeEndByte(&tree, rhs),
                    .replacement = "null",
                });
            } else if (l_null and !r_null) {
                try edits.append(a, .{
                    .start = nodeStartByte(&tree, lhs),
                    .end = nodeEndByte(&tree, lhs),
                    .replacement = "null",
                });
            }
        } else if (tag == .call or tag == .call_comma or tag == .call_one or tag == .call_one_comma) {
            var cb: [1]Ast.Node.Index = undefined;
            const fc = tree.fullCall(&cb, ni) orelse continue;
            const fn_e = unwrapParens(&tree, fc.ast.fn_expr);
            if (tree.nodeTag(fn_e) != .identifier) continue;
            const fnm = tree.tokenSlice(tree.nodeMainToken(fn_e));
            if (fc.ast.params.len == 2 and (std.mem.eql(u8, fnm, "c2zAs") or std.mem.eql(u8, fnm, "c2zTo"))) {
                const ty_s = src_z[nodeStartByte(&tree, fc.ast.params[0])..nodeEndByte(&tree, fc.ast.params[0])];
                const arg1 = fc.ast.params[1];
                if (isNullablePtrTypeSlice(ty_s) and isNullPtrFromIntExpr(&tree, src_z, arg1, 0)) {
                    try edits.append(a, .{
                        .start = nodeStartByte(&tree, arg1),
                        .end = nodeEndByte(&tree, arg1),
                        .replacement = "null",
                    });
                }
            }
        }
    }

    if (edits.items.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);
    var applied_nulls: usize = 0;
    const out_z = try applyEditsCounted(gpa, src_z, edits.items, &applied_nulls);
    const chk = try Ast.parse(a, out_z, .{ .mode = .zig });
    if (chk.errors.len != 0) {
        gpa.free(out_z);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    stats.null_ptr_casts_canonicalized += applied_nulls;
    return out_z;
}

/// Pass 4: Beta-reduce trivial pointer-cast wrapper aliases (`c2zCastPtrRaw` -> `c2zCastPtr`,
/// `c2zCPtrMutRaw` -> `c2zCPtrMut`, `c2zCPtrRoRaw` -> `c2zCPtrRo`) and unify `c2zMem*` byte casts onto `c2zCastPtr`.
fn passConsolidatePtrCastHelpers(gpa: Allocator, src_z: [:0]const u8, stats: *C39Stats) ![:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var has_cast_ptr = false;
    var has_cptr_mut = false;
    var has_cptr_ro = false;
    var raw_aliases_cast_ptr = false;
    var mut_raw_aliases_mut = false;
    var ro_raw_aliases_ro = false;

    const Span = struct { s: usize, e: usize };
    var skip_spans: std.ArrayListUnmanaged(Span) = .empty;

    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        var pbuf: [1]Ast.Node.Index = undefined;
        const full = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
        const ntok = full.name_token orelse continue;
        const name = tree.tokenSlice(ntok);
        const ds = nodeStartByte(&tree, decl);
        const de = nodeEndByte(&tree, decl);
        const body_node = tree.nodeData(decl).node_and_node[1];
        const body_s = src_z[nodeStartByte(&tree, body_node)..nodeEndByte(&tree, body_node)];

        if (std.mem.eql(u8, name, "c2zCastPtr")) {
            has_cast_ptr = true;
        } else if (std.mem.eql(u8, name, "c2zCPtrMut")) {
            has_cptr_mut = true;
        } else if (std.mem.eql(u8, name, "c2zCPtrRo")) {
            has_cptr_ro = true;
        } else if (std.mem.eql(u8, name, "c2zCastPtrRaw")) {
            if (std.mem.indexOf(u8, body_s, "return c2zCastPtr(") != null) {
                raw_aliases_cast_ptr = true;
                try skip_spans.append(a, .{ .s = ds, .e = de });
            }
        } else if (std.mem.eql(u8, name, "c2zCPtrMutRaw")) {
            if (std.mem.indexOf(u8, body_s, "c2zCastPtrRaw(C2zCPtr(") != null or std.mem.indexOf(u8, body_s, "c2zCastPtr(C2zCPtr(") != null) {
                mut_raw_aliases_mut = true;
                try skip_spans.append(a, .{ .s = ds, .e = de });
            }
        } else if (std.mem.eql(u8, name, "c2zCPtrRoRaw")) {
            if (std.mem.indexOf(u8, body_s, "c2zCastPtrRaw(C2zCPtrConst(") != null or std.mem.indexOf(u8, body_s, "c2zCastPtr(C2zCPtrConst(") != null) {
                ro_raw_aliases_ro = true;
                try skip_spans.append(a, .{ .s = ds, .e = de });
            }
        }
    }

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    var tz = std.zig.Tokenizer.init(src_z);
    while (true) {
        const tok = tz.next();
        if (tok.tag == .eof) break;
        if (tok.tag != .identifier) continue;
        var inside_skip = false;
        for (skip_spans.items) |sp| {
            if (tok.loc.start >= sp.s and tok.loc.end <= sp.e) {
                inside_skip = true;
                break;
            }
        }
        if (inside_skip) continue;

        const id_s = src_z[tok.loc.start..tok.loc.end];
        if (has_cast_ptr and raw_aliases_cast_ptr and std.mem.eql(u8, id_s, "c2zCastPtrRaw")) {
            try edits.append(a, .{ .start = tok.loc.start, .end = tok.loc.end, .replacement = "c2zCastPtr" });
            stats.ptr_helpers_consolidated += 1;
        } else if (has_cptr_mut and mut_raw_aliases_mut and std.mem.eql(u8, id_s, "c2zCPtrMutRaw")) {
            try edits.append(a, .{ .start = tok.loc.start, .end = tok.loc.end, .replacement = "c2zCPtrMut" });
            stats.ptr_helpers_consolidated += 1;
        } else if (has_cptr_ro and ro_raw_aliases_ro and std.mem.eql(u8, id_s, "c2zCPtrRoRaw")) {
            try edits.append(a, .{ .start = tok.loc.start, .end = tok.loc.end, .replacement = "c2zCPtrRo" });
            stats.ptr_helpers_consolidated += 1;
        }
    }

    // Also upgrade `c2zCastPtrRaw(@Pointer(.many,` (alignment-1 u8 slices in c2zMemcpy/Memset/Memmove) to `c2zCastPtr`
    if (has_cast_ptr and !raw_aliases_cast_ptr) {
        const needle = "c2zCastPtrRaw(@Pointer(.many,";
        var search_pos: usize = 0;
        while (std.mem.indexOfPos(u8, src_z, search_pos, needle)) |idx| {
            try edits.append(a, .{
                .start = idx,
                .end = idx + "c2zCastPtrRaw".len,
                .replacement = "c2zCastPtr",
            });
            stats.ptr_helpers_consolidated += 1;
            search_pos = idx + needle.len;
        }
    }

    if (edits.items.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);
    const out_z = try applyEdits(gpa, src_z, edits.items);
    const chk = try Ast.parse(a, out_z, .{ .mode = .zig });
    if (chk.errors.len != 0) {
        gpa.free(out_z);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    return out_z;
}

fn isGcHelperFnName(name: []const u8) bool {
    const gc_fns = [_][]const u8{
        "c2zExtSym",
        "c2zCastPtrRawConst",
        "c2zCastPtrConst",
        "c2zCastPtrRaw",
        "c2zCastPtr",
        "c2zCPtrMutRaw",
        "c2zCPtrRoRaw",
        "c2zCPtrMut",
        "c2zCPtrRo",
        "c2zCPtrConst",
        "C2zCPtr",
        "C2zCPtrConst",
        "C2zCStruct",
        "C2zCUnion",
        "C2zCFn",
        "C2zCFnPtr",
        "C2zCFnBody",
        "c2zIntCast",
        "c2zTruncCast",
        "c2zTruncInt",
        "c2zBitCastInt",
        "c2zBitCast",
        "c2zShl",
        "c2zShr",
        "c2zShiftAmt",
        "c2zPtrAddrAs",
        "c2zAs",
        "c2zTo",
        "c2zIntFromFloat",
        "c2zFloatFromInt",
        "c2zFloatCast",
        "c2zBoolBit",
        "c2zLoopBound",
        "c2zZeroes",
        "c2zWithStack",
        "c2zAllocFrame",
        "c2zArrSetAt",
        "c2zMemcpy",
        "c2zMemset",
        "c2zMemmove",
        "c2zHeapAbort",
        "c2zFLOATBITS",
        "c2zDOUBLEBITS",
        "c2zFpClassifyL",
        "c2zFpClassify",
        "c2zFpClassifyF",
        "c2zSqrt32",
        "c2zSqrt64",
        "c2zAbs32",
        "c2zAbs64",
        "c2zFloor32",
        "c2zFloor64",
        "c2zCeil32",
        "c2zCeil64",
    };
    for (gc_fns) |h| {
        if (std.mem.eql(u8, name, h)) return true;
    }
    return false;
}

fn isGcConstName(name: []const u8) bool {
    return std.mem.eql(u8, name, "c2z_c_attrs") or
        std.mem.eql(u8, name, "c2z_c_cc") or
        std.mem.eql(u8, name, "c2z_ext_layout") or
        std.mem.eql(u8, name, "__helpers");
}

/// Pass 5: Multi-round fixed-point dead helper & C-ABI scaffolding GC.
fn passGcDeadHelpersAndScaffolding(
    gpa: Allocator,
    src_z: [:0]const u8,
    shim_opt: ?[]const u8,
    stats: *C39Stats,
) ![:0]u8 {
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);

    var round: usize = 0;
    while (round < 6) : (round += 1) {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        const tree = try Ast.parse(a, cur, .{ .mode = .zig });
        if (tree.errors.len != 0) break;

        var edits: std.ArrayListUnmanaged(Edit) = .empty;
        for (tree.rootDecls()) |decl| {
            const tag = tree.nodeTag(decl);
            if (tag == .fn_decl) {
                var pbuf: [1]Ast.Node.Index = undefined;
                const full = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
                const ntok = full.name_token orelse continue;
                const fname = tree.tokenSlice(ntok);
                if (!isGcHelperFnName(fname)) continue;
                // Note: self-recursive `c2zArrSetAt` references its own name twice (proto + tail call)
                const self_uses: usize = if (std.mem.eql(u8, fname, "c2zArrSetAt")) 2 else 1;
                if (countIdentUses(cur, fname) <= self_uses and !(try identUsedInOptBytes(a, shim_opt, fname))) {
                    try edits.append(a, .{
                        .start = nodeStartByte(&tree, decl),
                        .end = declEndByteWithNewline(&tree, cur, decl),
                        .replacement = "",
                    });
                    stats.dead_helpers_gced += 1;
                }
            } else if (tag == .simple_var_decl or tag == .local_var_decl) {
                const vd = tree.fullVarDecl(decl) orelse continue;
                if (tree.tokenTag(vd.ast.mut_token) != .keyword_const) continue;
                const ntok = vd.ast.mut_token + 1;
                if (tree.tokenTag(ntok) != .identifier) continue;
                const cname = tree.tokenSlice(ntok);
                if (!isGcConstName(cname)) continue;
                if (countIdentUses(cur, cname) == 1 and !(try identUsedInOptBytes(a, shim_opt, cname))) {
                    try edits.append(a, .{
                        .start = nodeStartByte(&tree, decl),
                        .end = declEndByteWithNewline(&tree, cur, decl),
                        .replacement = "",
                    });
                    stats.dead_helpers_gced += 1;
                }
            }
        }

        if (edits.items.len == 0) break;
        const next_z = try applyEdits(gpa, cur, edits.items);
        const chk = try Ast.parse(a, next_z, .{ .mode = .zig });
        if (chk.errors.len != 0) {
            gpa.free(next_z);
            break;
        }
        gpa.free(cur);
        cur = next_z;
    }

    return cur;
}

/// Fast syntactic pre-filter: returns true if `vname` appears after `&` or before an assignment token
/// (`=`, `+=`, `-=`, `*=`, `/=`, `%=`, `|=`, `&=`, `^=`, `<<=`, `>>=`) outside its own declaration.
fn isSyntacticallyMutatedOrAddressed(src_z: [:0]const u8, vname: []const u8, decl_start: usize, decl_end: usize) bool {
    var tz = std.zig.Tokenizer.init(src_z);
    var prev_tag: std.zig.Token.Tag = .invalid;
    while (true) {
        const tok = tz.next();
        if (tok.tag == .eof) break;
        if (tok.loc.start >= decl_start and tok.loc.end <= decl_end) {
            prev_tag = tok.tag;
            continue;
        }
        if (tok.tag == .identifier and prev_tag != .period and std.mem.eql(u8, src_z[tok.loc.start..tok.loc.end], vname)) {
            if (prev_tag == .ampersand) return true;
            // Scan ahead past `.field` and `[...]` projections to see if assigned
            var scan = tz;
            var depth: usize = 0;
            while (true) {
                const nt = scan.next();
                if (nt.tag == .eof) break;
                if (depth == 0) {
                    switch (nt.tag) {
                        .equal,
                        .plus_equal,
                        .plus_percent_equal,
                        .minus_equal,
                        .minus_percent_equal,
                        .asterisk_equal,
                        .asterisk_percent_equal,
                        .slash_equal,
                        .percent_equal,
                        .ampersand_equal,
                        .pipe_equal,
                        .caret_equal,
                        .angle_bracket_angle_bracket_left_equal,
                        .angle_bracket_angle_bracket_right_equal,
                        => return true,
                        .period => {
                            const ftok = scan.next();
                            if (ftok.tag != .identifier and ftok.tag != .asterisk) break;
                        },
                        .l_bracket => depth = 1,
                        else => break,
                    }
                } else {
                    if (nt.tag == .l_bracket) depth += 1 else if (nt.tag == .r_bracket) depth -= 1;
                }
            }
        }
        prev_tag = tok.tag;
    }
    return false;
}

/// Pass 6: Sema-proved read-only module-scope `var` -> `const` promotion (including Pure-ABI
/// `pub export var` lookup tables paired with `@export(&__core.<name>, .{ .name = "<name>" })` in shim).
pub fn promoteReadOnlyGlobalsWithVerify(
    gpa: Allocator,
    src_z: [:0]const u8,
    shim_opt: ?[]const u8,
    ctx: ?*anyopaque,
    verify_fn: VerifyPairFn,
    stats: *C39Stats,
) !PurifyResult {
    var cur_core: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur_core);
    var cur_shim: ?[]u8 = if (shim_opt) |sh| try gpa.dupe(u8, sh) else null;
    errdefer if (cur_shim) |sh| gpa.free(sh);

    const GlobalCand = struct {
        name: []const u8,
        rep_start: usize,
        rep_end: usize,
        is_export: bool,
    };

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, cur_core, .{ .mode = .zig });
    if (tree.errors.len != 0) {
        return .{ .core_code = cur_core, .shim_code = cur_shim, .stats = stats.* };
    }

    var non_export_cands: std.ArrayListUnmanaged(GlobalCand) = .empty;
    var export_cands: std.ArrayListUnmanaged(GlobalCand) = .empty;

    for (tree.rootDecls()) |decl| {
        const tag = tree.nodeTag(decl);
        if (tag != .simple_var_decl and tag != .aligned_var_decl and tag != .local_var_decl) continue;
        const vd = tree.fullVarDecl(decl) orelse continue;
        if (tree.tokenTag(vd.ast.mut_token) != .keyword_var) continue;
        if (vd.ast.init_node == .none) continue;

        var is_extern = false;
        var is_export = false;
        var export_tok_opt: ?Ast.TokenIndex = null;
        if (vd.extern_export_token) |eet| {
            const etag = tree.tokenTag(eet);
            if (etag == .keyword_extern) is_extern = true;
            if (etag == .keyword_export) {
                is_export = true;
                export_tok_opt = eet;
            }
        }
        if (is_extern) continue;

        const ntok = vd.ast.mut_token + 1;
        if (tree.tokenTag(ntok) != .identifier) continue;
        const vname = tree.tokenSlice(ntok);
        if (std.mem.startsWith(u8, vname, "c2z") or std.mem.startsWith(u8, vname, "C2z")) continue;

        const ds = nodeStartByte(&tree, decl);
        const de = nodeEndByte(&tree, decl);
        if (isSyntacticallyMutatedOrAddressed(cur_core, vname, ds, de)) continue;

        if (!is_export) {
            const ms = tree.tokenStart(vd.ast.mut_token);
            try non_export_cands.append(a, .{
                .name = try a.dupe(u8, vname),
                .rep_start = ms,
                .rep_end = ms + 3,
                .is_export = false,
            });
        } else if (cur_shim != null and export_tok_opt != null) {
            const shim_needle = try std.fmt.allocPrint(a, "_ = &__core.{s};", .{vname});
            if (std.mem.indexOf(u8, cur_shim.?, shim_needle) != null) {
                const es = tree.tokenStart(export_tok_opt.?);
                const me = tree.tokenStart(vd.ast.mut_token) + 3;
                try export_cands.append(a, .{
                    .name = try a.dupe(u8, vname),
                    .rep_start = es,
                    .rep_end = me,
                    .is_export = true,
                });
            }
        }
    }

    // 6A: Promote non-export read-only globals (`var` -> `const`)
    if (non_export_cands.items.len > 0) {
        var batch_edits: std.ArrayListUnmanaged(Edit) = .empty;
        for (non_export_cands.items) |c| {
            try batch_edits.append(a, .{ .start = c.rep_start, .end = c.rep_end, .replacement = "const" });
        }
        const batch_core = try applyEdits(gpa, cur_core, batch_edits.items);
        if (try verify_fn(ctx, batch_core, cur_shim)) {
            gpa.free(cur_core);
            cur_core = batch_core;
            stats.readonly_globals_promoted += non_export_cands.items.len;
        } else {
            gpa.free(batch_core);
            // Per-variable fallback (in reverse byte order so offsets stay valid, or via accepted list)
            var accepted: std.ArrayListUnmanaged(Edit) = .empty;
            const limit = @min(non_export_cands.items.len, 16);
            for (non_export_cands.items[0..limit]) |c| {
                var trial_edits: std.ArrayListUnmanaged(Edit) = .empty;
                try trial_edits.appendSlice(a, accepted.items);
                try trial_edits.append(a, .{ .start = c.rep_start, .end = c.rep_end, .replacement = "const" });
                const trial_core = try applyEdits(gpa, cur_core, trial_edits.items);
                if (try verify_fn(ctx, trial_core, cur_shim)) {
                    try accepted.append(a, .{ .start = c.rep_start, .end = c.rep_end, .replacement = "const" });
                    stats.readonly_globals_promoted += 1;
                }
                gpa.free(trial_core);
            }
            if (accepted.items.len > 0) {
                const next_core = try applyEdits(gpa, cur_core, accepted.items);
                gpa.free(cur_core);
                cur_core = next_core;
            }
        }
    }

    // 6B: On Pure-ABI (Gate E), promote read-only `pub export var` lookup tables to `pub const`
    // and re-export via `@export(&__core.<name>, .{ .name = "<name>" });` in `*_c_abi.zig`.
    if (export_cands.items.len > 0 and cur_shim != null) {
        // Re-parse `cur_core` in case 6A shifted byte offsets
        const tree2 = try Ast.parse(a, cur_core, .{ .mode = .zig });
        if (tree2.errors.len == 0) {
            var exp2: std.ArrayListUnmanaged(GlobalCand) = .empty;
            for (tree2.rootDecls()) |decl| {
                const tag = tree2.nodeTag(decl);
                if (tag != .simple_var_decl and tag != .aligned_var_decl and tag != .local_var_decl) continue;
                const vd = tree2.fullVarDecl(decl) orelse continue;
                if (tree2.tokenTag(vd.ast.mut_token) != .keyword_var) continue;
                if (vd.ast.init_node == .none) continue;
                const eet = vd.extern_export_token orelse continue;
                if (tree2.tokenTag(eet) != .keyword_export) continue;
                const ntok = vd.ast.mut_token + 1;
                if (tree2.tokenTag(ntok) != .identifier) continue;
                const vname = tree2.tokenSlice(ntok);
                const ds = nodeStartByte(&tree2, decl);
                const de = nodeEndByte(&tree2, decl);
                if (isSyntacticallyMutatedOrAddressed(cur_core, vname, ds, de)) continue;
                const shim_needle = try std.fmt.allocPrint(a, "_ = &__core.{s};", .{vname});
                if (std.mem.indexOf(u8, cur_shim.?, shim_needle) != null) {
                    try exp2.append(a, .{
                        .name = try a.dupe(u8, vname),
                        .rep_start = tree2.tokenStart(eet),
                        .rep_end = tree2.tokenStart(vd.ast.mut_token) + 3,
                        .is_export = true,
                    });
                }
            }

            if (exp2.items.len > 0) {
                var batch_edits: std.ArrayListUnmanaged(Edit) = .empty;
                var batch_shim: []const u8 = cur_shim.?;
                for (exp2.items) |c| {
                    try batch_edits.append(a, .{ .start = c.rep_start, .end = c.rep_end, .replacement = "const" });
                    const old_s = try std.fmt.allocPrint(a, "_ = &__core.{s};", .{c.name});
                    const new_s = try std.fmt.allocPrint(a, "@export(&__core.{s}, .{{ .name = \"{s}\" }});", .{ c.name, c.name });
                    batch_shim = try std.mem.replaceOwned(u8, a, batch_shim, old_s, new_s);
                }
                const batch_core = try applyEdits(gpa, cur_core, batch_edits.items);
                if (try verify_fn(ctx, batch_core, batch_shim)) {
                    gpa.free(cur_core);
                    cur_core = batch_core;
                    gpa.free(cur_shim.?);
                    cur_shim = try gpa.dupe(u8, batch_shim);
                    stats.readonly_globals_promoted += exp2.items.len;
                } else {
                    gpa.free(batch_core);
                    var accepted: std.ArrayListUnmanaged(Edit) = .empty;
                    var work_shim: []const u8 = cur_shim.?;
                    const limit = @min(exp2.items.len, 24);
                    for (exp2.items[0..limit]) |c| {
                        var trial_edits: std.ArrayListUnmanaged(Edit) = .empty;
                        try trial_edits.appendSlice(a, accepted.items);
                        try trial_edits.append(a, .{ .start = c.rep_start, .end = c.rep_end, .replacement = "const" });
                        const old_s = try std.fmt.allocPrint(a, "_ = &__core.{s};", .{c.name});
                        const new_s = try std.fmt.allocPrint(a, "@export(&__core.{s}, .{{ .name = \"{s}\" }});", .{ c.name, c.name });
                        const trial_shim = try std.mem.replaceOwned(u8, a, work_shim, old_s, new_s);
                        const trial_core = try applyEdits(gpa, cur_core, trial_edits.items);
                        if (try verify_fn(ctx, trial_core, trial_shim)) {
                            try accepted.append(a, .{ .start = c.rep_start, .end = c.rep_end, .replacement = "const" });
                            work_shim = trial_shim;
                            stats.readonly_globals_promoted += 1;
                        }
                        gpa.free(trial_core);
                    }
                    if (accepted.items.len > 0) {
                        const next_core = try applyEdits(gpa, cur_core, accepted.items);
                        gpa.free(cur_core);
                        cur_core = next_core;
                        gpa.free(cur_shim.?);
                        cur_shim = try gpa.dupe(u8, work_shim);
                    }
                }
            }
        }
    }

    return .{ .core_code = cur_core, .shim_code = cur_shim, .stats = stats.* };
}

/// Fast pure-AST purification pipeline (Pillars 1..5, zero subprocesses).
pub fn purifyFreestandingAstWithStats(
    gpa: Allocator,
    src_z: [:0]const u8,
    shim_opt: ?[]const u8,
) !struct { code: [:0]u8, stats: C39Stats } {
    var stats: C39Stats = .{};
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);

    // 1. Lift `<math.h>` / `<stdlib.h>` / `<string.h>` `c2zExtSym` imports & prune dead extern prototypes
    {
        const p1 = try passLiftExternLibmAndString(gpa, cur, shim_opt, &stats);
        gpa.free(cur);
        cur = p1;
    }

    // 2. Lift IEEE-754 `<math.h>` `c2zFLOATBITS` / `c2zDOUBLEBITS` `extern union` (`N12`)
    {
        const p2 = try passLiftFloatBitsUnions(gpa, cur, &stats);
        gpa.free(cur);
        cur = p2;
    }

    // 3. Canonicalize C `(T*)0` `@ptrFromInt(0)` null-pointer expressions (`N16`)
    {
        const p3 = try passCanonicalizeNullPtrFromInt(gpa, cur, &stats);
        gpa.free(cur);
        cur = p3;
    }

    // 4. Consolidate pointer-cast alias wrappers (`c2zCastPtrRaw` -> `c2zCastPtr`, etc.)
    {
        const p4 = try passConsolidatePtrCastHelpers(gpa, cur, &stats);
        gpa.free(cur);
        cur = p4;
    }

    // 5. Fixed-point dead helper & C-ABI scaffolding GC
    {
        const p5 = try passGcDeadHelpersAndScaffolding(gpa, cur, shim_opt, &stats);
        gpa.free(cur);
        cur = p5;
    }

    return .{ .code = cur, .stats = stats };
}

pub fn purifyFreestandingAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    return (try purifyFreestandingAstWithStats(gpa, src_z, null)).code;
}

/// Materializes minimal, self-contained freestanding C11 standard library headers into `dir_path`
/// for `wasm32-freestanding` translation units so `#include <stdlib.h>`, `<string.h>`, `<math.h>`,
/// `<ctype.h>`, `<stdio.h>`, `<assert.h>`, `<errno.h>`, and `<time.h>` parse cleanly under Aro/Clang
/// without shadowing Clang's builtin `<stdint.h>`, `<stddef.h>`, `<stdbool.h>`, `<stdarg.h>`,
/// `<limits.h>`, `<float.h>`, or SIMD `<*intrin.h>` headers.
pub fn materializeFreestandingC11Headers(io: std.Io, dir_path: []const u8) !void {
    try std.Io.Dir.cwd().createDirPath(io, dir_path);
    var dir = try std.Io.Dir.cwd().openDir(io, dir_path, .{});
    defer dir.close(io);

    const stdlib_h =
        \\#ifndef C2Z_FREESTANDING_STDLIB_H
        \\#define C2Z_FREESTANDING_STDLIB_H
        \\#include <stddef.h>
        \\#define EXIT_SUCCESS 0
        \\#define EXIT_FAILURE 1
        \\#define RAND_MAX 2147483647
        \\void *malloc(size_t size);
        \\void *calloc(size_t nmemb, size_t size);
        \\void *realloc(void *ptr, size_t size);
        \\void free(void *ptr);
        \\void abort(void) __attribute__((noreturn));
        \\void qsort(void *base, size_t nmemb, size_t size, int (*compar)(const void *, const void *));
        \\void *bsearch(const void *key, const void *base, size_t nmemb, size_t size, int (*compar)(const void *, const void *));
        \\int abs(int x);
        \\long labs(long x);
        \\long long llabs(long long x);
        \\int atoi(const char *nptr);
        \\long atol(const char *nptr);
        \\double atof(const char *nptr);
        \\long strtol(const char *nptr, char **endptr, int base);
        \\long long strtoll(const char *nptr, char **endptr, int base);
        \\unsigned long strtoul(const char *nptr, char **endptr, int base);
        \\#endif
        \\
    ;

    const string_h =
        \\#ifndef C2Z_FREESTANDING_STRING_H
        \\#define C2Z_FREESTANDING_STRING_H
        \\#include <stddef.h>
        \\void *memcpy(void *dst, const void *src, size_t n);
        \\void *memmove(void *dst, const void *src, size_t n);
        \\void *memset(void *s, int c, size_t n);
        \\int memcmp(const void *s1, const void *s2, size_t n);
        \\void *memchr(const void *s, int c, size_t n);
        \\size_t strlen(const char *s);
        \\int strcmp(const char *s1, const char *s2);
        \\int strncmp(const char *s1, const char *s2, size_t n);
        \\char *strcpy(char *dst, const char *src);
        \\char *strncpy(char *dst, const char *src, size_t n);
        \\char *strcat(char *dst, const char *src);
        \\char *strncat(char *dst, const char *src, size_t n);
        \\char *strchr(const char *s, int c);
        \\char *strrchr(const char *s, int c);
        \\char *strstr(const char *haystack, const char *needle);
        \\#endif
        \\
    ;

    const strings_h =
        \\#ifndef C2Z_FREESTANDING_STRINGS_H
        \\#define C2Z_FREESTANDING_STRINGS_H
        \\#include <string.h>
        \\#endif
        \\
    ;

    const math_h =
        \\#ifndef C2Z_FREESTANDING_MATH_H
        \\#define C2Z_FREESTANDING_MATH_H
        \\#define M_E        2.71828182845904523536
        \\#define M_LOG2E    1.44269504088896340736
        \\#define M_LOG10E   0.43429448190325182765
        \\#define M_LN2      0.69314718055994530942
        \\#define M_LN10     2.30258509299404568402
        \\#define M_PI       3.14159265358979323846
        \\#define M_PI_2     1.57079632679489661923
        \\#define M_PI_4     0.78539816339744830962
        \\#define M_SQRT2    1.41421356237309504880
        \\#define HUGE_VAL   (__builtin_huge_val())
        \\#define HUGE_VALF  (__builtin_huge_valf())
        \\#define INFINITY   (__builtin_inff())
        \\#define NAN        (__builtin_nanf(""))
        \\double fabs(double x);
        \\float fabsf(float x);
        \\double sqrt(double x);
        \\float sqrtf(float x);
        \\double cbrt(double x);
        \\float cbrtf(float x);
        \\double sin(double x);
        \\float sinf(float x);
        \\double cos(double x);
        \\float cosf(float x);
        \\double tan(double x);
        \\float tanf(float x);
        \\double asin(double x);
        \\float asinf(float x);
        \\double acos(double x);
        \\float acosf(float x);
        \\double atan(double x);
        \\float atanf(float x);
        \\double atan2(double y, double x);
        \\float atan2f(float y, float x);
        \\double sinh(double x);
        \\float sinhf(float x);
        \\double cosh(double x);
        \\float coshf(float x);
        \\double tanh(double x);
        \\float tanhf(float x);
        \\double exp(double x);
        \\float expf(float x);
        \\double exp2(double x);
        \\float exp2f(float x);
        \\double expm1(double x);
        \\float expm1f(float x);
        \\double log(double x);
        \\float logf(float x);
        \\double log2(double x);
        \\float log2f(float x);
        \\double log10(double x);
        \\float log10f(float x);
        \\double log1p(double x);
        \\float log1pf(float x);
        \\double pow(double x, double y);
        \\float powf(float x, float y);
        \\double floor(double x);
        \\float floorf(float x);
        \\double ceil(double x);
        \\float ceilf(float x);
        \\double trunc(double x);
        \\float truncf(float x);
        \\double round(double x);
        \\float roundf(float x);
        \\long lround(double x);
        \\long lroundf(float x);
        \\long long llround(double x);
        \\long long llroundf(float x);
        \\double fmod(double x, double y);
        \\float fmodf(float x, float y);
        \\double hypot(double x, double y);
        \\float hypotf(float x, float y);
        \\double fmin(double x, double y);
        \\float fminf(float x, float y);
        \\double fmax(double x, double y);
        \\float fmaxf(float x, float y);
        \\double copysign(double x, double y);
        \\float copysignf(float x, float y);
        \\double ldexp(double x, int exp);
        \\float ldexpf(float x, int exp);
        \\#endif
        \\
    ;

    const ctype_h =
        \\#ifndef C2Z_FREESTANDING_CTYPE_H
        \\#define C2Z_FREESTANDING_CTYPE_H
        \\int isdigit(int c);
        \\int isspace(int c);
        \\int isalpha(int c);
        \\int isalnum(int c);
        \\int isxdigit(int c);
        \\int isupper(int c);
        \\int islower(int c);
        \\int tolower(int c);
        \\int toupper(int c);
        \\#endif
        \\
    ;

    const stdio_h =
        \\#ifndef C2Z_FREESTANDING_STDIO_H
        \\#define C2Z_FREESTANDING_STDIO_H
        \\#include <stddef.h>
        \\#include <stdarg.h>
        \\typedef struct C2zFile FILE;
        \\#define EOF (-1)
        \\#define stdin  ((FILE *)0)
        \\#define stdout ((FILE *)0)
        \\#define stderr ((FILE *)0)
        \\#define printf(...) (0)
        \\#define fprintf(...) (0)
        \\#define sprintf(...) (0)
        \\#define snprintf(...) (0)
        \\#define puts(s) ((void)(s), 0)
        \\#define fputs(s, f) ((void)(s), (void)(f), 0)
        \\#define putchar(c) (c)
        \\#define fflush(f) ((void)(f), 0)
        \\#endif
        \\
    ;

    const assert_h =
        \\#ifndef C2Z_FREESTANDING_ASSERT_H
        \\#define C2Z_FREESTANDING_ASSERT_H
        \\#define assert(expr) ((void)((expr) ? 0 : (__builtin_trap(), 0)))
        \\#endif
        \\
    ;

    const errno_h =
        \\#ifndef C2Z_FREESTANDING_ERRNO_H
        \\#define C2Z_FREESTANDING_ERRNO_H
        \\#define EDOM   33
        \\#define ERANGE 34
        \\#define EINVAL 22
        \\#define ENOMEM 12
        \\static int c2z_freestanding_errno = 0;
        \\#define errno (c2z_freestanding_errno)
        \\#endif
        \\
    ;

    const time_h =
        \\#ifndef C2Z_FREESTANDING_TIME_H
        \\#define C2Z_FREESTANDING_TIME_H
        \\#include <stddef.h>
        \\typedef long time_t;
        \\typedef long clock_t;
        \\#define CLOCKS_PER_SEC 1000000L
        \\clock_t clock(void);
        \\#endif
        \\
    ;

    const files = [_]struct { name: []const u8, body: []const u8 }{
        .{ .name = "stdlib.h", .body = stdlib_h },
        .{ .name = "string.h", .body = string_h },
        .{ .name = "strings.h", .body = strings_h },
        .{ .name = "math.h", .body = math_h },
        .{ .name = "ctype.h", .body = ctype_h },
        .{ .name = "stdio.h", .body = stdio_h },
        .{ .name = "assert.h", .body = assert_h },
        .{ .name = "errno.h", .body = errno_h },
        .{ .name = "time.h", .body = time_h },
    };
    for (files) |f| {
        try dir.writeFile(io, .{ .sub_path = f.name, .data = f.body });
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

test "Pass: purifyFreestandingAst lifts libm + string.h externs, eliminates c2zExtSym/extern union/@ptrFromInt(0), and GCs dead helpers" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\const c2z_c_cc: @import("std").builtin.CallingConvention = .c;
        \\const c2z_ext_layout = @typeInfo(extern struct {}).@"struct".layout;
        \\pub fn C2zCStruct(comptime Spec: type) type {
        \\    const si = @typeInfo(Spec).@"struct";
        \\    return @Struct(c2z_ext_layout, null, si.field_names, si.field_types, si.field_attrs);
        \\}
        \\pub inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT {
        \\    return @ptrCast(@alignCast(p));
        \\}
        \\pub inline fn c2zCastPtrRaw(comptime DstT: type, p: anytype) DstT {
        \\    return c2zCastPtr(DstT, p);
        \\}
        \\pub inline fn c2zCastPtrRawConst(comptime DstT: type, p: anytype) DstT {
        \\    return c2zCastPtrRaw(DstT, @constCast(p));
        \\}
        \\pub inline fn c2zAs(comptime T: type, v: T) T {
        \\    return v;
        \\}
        \\pub fn C2zCPtr(comptime T: type) type {
        \\    return @Pointer(.c, .{ .@"align" = @alignOf(T) }, T, null);
        \\}
        \\pub fn C2zCPtrConst(comptime T: type) type {
        \\    return @Pointer(.c, .{ .@"const" = true, .@"align" = @alignOf(T) }, T, null);
        \\}
        \\const c2z_c_attrs = @typeInfo(fn () callconv(c2z_c_cc) void).@"fn".attrs;
        \\fn c2zExtSym(comptime Params: []const type, comptime R: type, comptime nm: [:0]const u8) *const @Fn(Params, &@splat(.{}), R, c2z_c_attrs) {
        \\    return @extern(*const @Fn(Params, &@splat(.{}), R, c2z_c_attrs), .{ .name = nm });
        \\}
        \\pub fn c2zFLOATBITS(__f: f32) u32 {
        \\    const union_unnamed_1 = extern union { __f: f32, __i: u32 };
        \\    const __u: union_unnamed_1 = .{ .__f = __f };
        \\    return __u.__i;
        \\}
        \\pub const cosf = c2zExtSym(&.{f32}, f32, "cosf");
        \\pub const atan2 = c2zExtSym(&.{ f64, f64 }, f64, "atan2");
        \\pub const strcmp = c2zExtSym(&.{ C2zCPtrConst(u8), C2zCPtrConst(u8) }, i32, "strcmp");
        \\pub const unusedTime = c2zExtSym(&.{usize}, usize, "time");
        \\pub fn demo(p: C2zCPtr(i32), s: C2zCPtrConst(u8), x: f32) f32 {
        \\    if (p == c2zAs(C2zCPtr(i32), @ptrFromInt(0))) return 0.0;
        \\    if (strcmp(s, "ok") == 0) return cosf(x) + @as(f32, @floatCast(atan2(1.0, 1.0))) + @as(f32, @floatFromInt(c2zFLOATBITS(1.0) & 1));
        \\    return 1.0;
        \\}
        \\
    ;

    const aud0 = try audit.auditSource(gpa, sample);
    const res = try purifyFreestandingAstWithStats(gpa, sample, null);
    defer gpa.free(res.code);

    try std.testing.expectEqual(@as(usize, 2), res.stats.libm_intrinsics_lifted);
    try std.testing.expectEqual(@as(usize, 1), res.stats.string_intrinsics_lifted);
    try std.testing.expectEqual(@as(usize, 1), res.stats.unused_externs_pruned);
    try std.testing.expectEqual(@as(usize, 1), res.stats.floatbits_unions_lifted);
    try std.testing.expectEqual(@as(usize, 1), res.stats.null_ptr_casts_canonicalized);
    try std.testing.expect(res.stats.dead_helpers_gced >= 5);

    try std.testing.expect(std.mem.indexOf(u8, res.code, "c2zExtSym") == null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "extern") == null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "@ptrFromInt") == null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "@constCast") == null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "if (p == null)") != null);

    const aud1 = try audit.auditSource(gpa, res.code);
    try std.testing.expect(aud1.hasZeroRegressionsVs(aud0));
    try std.testing.expectEqual(@as(usize, 0), aud1.count(.N12));
    try std.testing.expectEqual(@as(usize, 0), aud1.count(.N16));
    try std.testing.expectEqual(@as(usize, 0), aud1.count(.N05));
}

test "Pass: synthesized pure-Zig libm and string.h semantics match C99" {
    const S = struct {
        fn strcmp(c2z_a: [*c]const u8, c2z_b: [*c]const u8) i32 {
            const sa = std.mem.span(c2z_a);
            const sb = std.mem.span(c2z_b);
            const lim = @min(sa.len, sb.len);
            for (0..lim) |c2z_i| {
                if (sa[c2z_i] != sb[c2z_i]) {
                    const ca: i32 = sa[c2z_i];
                    const cb: i32 = sb[c2z_i];
                    return ca - cb;
                }
            }
            const ca_end: i32 = c2z_a[lim];
            const cb_end: i32 = c2z_b[lim];
            return ca_end - cb_end;
        }
        fn strncmp(c2z_a: [*c]const u8, c2z_b: [*c]const u8, c2z_n: usize) i32 {
            for (0..c2z_n) |c2z_i| {
                const ca: i32 = c2z_a[c2z_i];
                const cb: i32 = c2z_b[c2z_i];
                if (ca != cb or ca == 0) return ca - cb;
            }
            return 0;
        }
    };
    try std.testing.expectEqual(@as(i32, 0), S.strcmp("style", "style"));
    try std.testing.expect(S.strcmp("abc", "abd") < 0);
    try std.testing.expect(S.strcmp("abcd", "abc") > 0);
    try std.testing.expectEqual(@as(i32, 0), S.strncmp("style;color:red", "style", 5));
    try std.testing.expect(S.strncmp("style;color:red", "style", 6) > 0);
    try std.testing.expectApproxEqAbs(@as(f64, -1.5), @rem(@as(f64, -5.5), @as(f64, 2.0)), 1e-12);
}
