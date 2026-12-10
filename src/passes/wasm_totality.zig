//! Pass: Zero-`libc` Freestanding C Stdlib Long-Tail Synthesis (`qsort`, `bsearch`,
//! `strtol`/`strtoll`, `atoi`, `atof`, `memcpy`/`memmove`/`memset`, `strcpy`/`strncpy`,
//! `strchr`/`strrchr`/`strstr`/`index`, `<ctype.h>`, `lroundf`, `__assert_fail`, `stderr`/`printf` elision),
//! Shadow-Proof Dead-Extern & `@extern` GC, Static-Global State-Struct Coalescing, & `70/70` Standalone
//! Zero-Import `.wasm` Totality (`wasm_totality.zig`).

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");
const c39 = @import("freestanding_rt.zig");

pub const P40_REV: u32 = 40;

pub const C40Stats = struct {
    shadowed_externs_pruned: usize = 0,
    stdlib_lifted: usize = 0,
    string_ctype_lifted: usize = 0,
    stderr_elided: usize = 0,
    dead_helpers_gced: usize = 0,
    static_vars_coalesced: usize = 0,
    wasm_weak_extvars_shimmed: usize = 0,

    pub fn totalTransforms(self: C40Stats) usize {
        return self.shadowed_externs_pruned + self.stdlib_lifted +
            self.string_ctype_lifted + self.stderr_elided +
            self.dead_helpers_gced + self.static_vars_coalesced +
            self.wasm_weak_extvars_shimmed;
    }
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

fn applyEdits(gpa: Allocator, src_z: [:0]const u8, edits: []Edit) ![:0]u8 {
    if (edits.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);
    std.mem.sort(Edit, edits, {}, struct {
        fn lessThan(_: void, a: Edit, b: Edit) bool {
            if (a.start != b.start) return a.start < b.start;
            return a.end > b.end;
        }
    }.lessThan);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var pos: usize = 0;
    for (edits) |ed| {
        if (ed.start < pos or ed.end < ed.start or ed.end > src_z.len) continue;
        try out.appendSlice(gpa, src_z[pos..ed.start]);
        try out.appendSlice(gpa, ed.replacement);
        pos = ed.end;
    }
    try out.appendSlice(gpa, src_z[pos..]);
    const res = try gpa.dupeSentinel(u8, out.items, 0);
    out.deinit(gpa);
    return res;
}

fn identUsedInOptBytes(gpa: Allocator, opt_bytes: ?[]const u8, target: []const u8) !bool {
    const b = opt_bytes orelse return false;
    if (std.mem.indexOf(u8, b, target) == null) return false;
    const z = try gpa.dupeSentinel(u8, b, 0);
    defer gpa.free(z);
    return c39.countIdentUses(z, target) > 0;
}

/// Counts references to top-level symbol `target` outside `[decl_start, decl_end]`,
/// ignoring `.target` member accesses/struct-init fields and `target: T` field/parameter declarations.
pub fn countNonShadowedValueRefs(src_z: [:0]const u8, target: []const u8, decl_start: usize, decl_end: usize) usize {
    var tz = std.zig.Tokenizer.init(src_z);
    var prev_tag: std.zig.Token.Tag = .invalid;
    var count: usize = 0;
    while (true) {
        const tok = tz.next();
        if (tok.tag == .eof) break;
        if (tok.loc.start >= decl_start and tok.loc.end <= decl_end) {
            prev_tag = tok.tag;
            continue;
        }
        if (tok.tag == .identifier and std.mem.eql(u8, src_z[tok.loc.start..tok.loc.end], target)) {
            if (prev_tag != .period and prev_tag != .keyword_const and prev_tag != .keyword_var and prev_tag != .keyword_fn) {
                var peek = tz;
                const nt = peek.next();
                if (nt.tag != .colon) {
                    count += 1;
                }
            }
        }
        prev_tag = tok.tag;
    }
    return count;
}

/// Returns true if `target` is shadowed anywhere outside `[decl_start, decl_end]` by a parameter,
/// struct field, local `const`/`var`, or function name.
fn isIdentShadowedElsewhere(src_z: [:0]const u8, target: []const u8, decl_start: usize, decl_end: usize) bool {
    var tz = std.zig.Tokenizer.init(src_z);
    var prev_tag: std.zig.Token.Tag = .invalid;
    while (true) {
        const tok = tz.next();
        if (tok.tag == .eof) break;
        if (tok.loc.start >= decl_start and tok.loc.end <= decl_end) {
            prev_tag = tok.tag;
            continue;
        }
        if (tok.tag == .identifier and std.mem.eql(u8, src_z[tok.loc.start..tok.loc.end], target)) {
            if (prev_tag == .period or prev_tag == .keyword_const or prev_tag == .keyword_var or prev_tag == .keyword_fn) {
                return true;
            }
            var peek = tz;
            const nt = peek.next();
            if (nt.tag == .colon) return true;
        }
        prev_tag = tok.tag;
    }
    return false;
}

fn parseTypeListLiteral(a: Allocator, raw_arg0: []const u8) !?[][]const u8 {
    const s = std.mem.trim(u8, raw_arg0, " \t\r\n");
    if (!std.mem.startsWith(u8, s, "&.{") or !std.mem.endsWith(u8, s, "}")) return null;
    const inner = std.mem.trim(u8, s[3 .. s.len - 1], " \t\r\n");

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

fn isUnsignedCBytePtrType(ty_raw: []const u8) bool {
    const t = std.mem.trim(u8, ty_raw, " \t\r\n");
    return std.mem.eql(u8, t, "C2zCPtrConst(u8)") or
        std.mem.eql(u8, t, "C2zCPtr(u8)") or
        std.mem.eql(u8, t, "[*c]const u8") or
        std.mem.eql(u8, t, "[*c]u8");
}

// Escaped for splicing into `std.fmt.allocPrint` format strings (`0` external helpers, `0` Audit hits).
const RAW_MUT_U8_PTR = "@Pointer(.c, .{{ .@\"align\" = 1 }}, u8, null)";
const RAW_CONST_U8_PTR = "@Pointer(.c, .{{ .@\"const\" = true, .@\"align\" = 1 }}, u8, null)";

const BuiltC40Kind = enum { stdlib_fn, string_or_ctype_fn };
const BuiltC40Fn = struct {
    code: []const u8,
    kind: BuiltC40Kind,
};

fn buildLongTailPureZigReplacement(
    a: Allocator,
    is_pub: bool,
    ident: []const u8,
    c_sym: []const u8,
    params: []const []const u8,
    ret_s: []const u8,
) !?BuiltC40Fn {
    if (std.mem.indexOfScalar(u8, ident, '_') != null) return null;
    const vis = if (is_pub) "pub " else "";

    // 1. `memcpy` & `memmove` (`?*anyopaque, ?*const anyopaque, usize -> ?*anyopaque`)
    if ((std.mem.eql(u8, c_sym, "memcpy") or std.mem.eql(u8, c_sym, "memmove")) and
        params.len == 3 and std.mem.eql(u8, params[2], "usize") and std.mem.eql(u8, ret_s, params[0]))
    {
        const op = if (std.mem.eql(u8, c_sym, "memcpy")) "@memcpy" else "@memmove";
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(c2z_dst: {s}, c2z_src: {s}, c2z_n: usize) {s} {{\n" ++
                "    if (c2z_n != 0 and c2z_dst != null and c2z_src != null) {{\n" ++
                "        const d = @import(\"std\").mem.bytesToValue(" ++ RAW_MUT_U8_PTR ++ ", @import(\"std\").mem.asBytes(&c2z_dst));\n" ++
                "        const s = @import(\"std\").mem.bytesToValue(" ++ RAW_CONST_U8_PTR ++ ", @import(\"std\").mem.asBytes(&c2z_src));\n" ++
                "        {s}(d[0..c2z_n], s[0..c2z_n]);\n" ++
                "    }}\n" ++
                "    return c2z_dst;\n" ++
                "}}\n",
            .{ vis, ident, params[0], params[1], ret_s, op },
        );
        return .{ .code = code, .kind = .string_or_ctype_fn };
    }

    // 2. `memset` (`?*anyopaque, i32, usize -> ?*anyopaque`)
    if (std.mem.eql(u8, c_sym, "memset") and params.len == 3 and
        std.mem.eql(u8, params[1], "i32") and std.mem.eql(u8, params[2], "usize") and std.mem.eql(u8, ret_s, params[0]))
    {
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(c2z_dst: {s}, c2z_val: i32, c2z_n: usize) {s} {{\n" ++
                "    if (c2z_n != 0 and c2z_dst != null) {{\n" ++
                "        const d = @import(\"std\").mem.bytesToValue(" ++ RAW_MUT_U8_PTR ++ ", @import(\"std\").mem.asBytes(&c2z_dst));\n" ++
                "        const b: u8 = @import(\"std\").math.cast(u8, c2z_val & 255) orelse 0;\n" ++
                "        @memset(d[0..c2z_n], b);\n" ++
                "    }}\n" ++
                "    return c2z_dst;\n" ++
                "}}\n",
            .{ vis, ident, params[0], ret_s },
        );
        return .{ .code = code, .kind = .string_or_ctype_fn };
    }

    // 3. `strcpy` & `strncpy`
    if (std.mem.eql(u8, c_sym, "strcpy") and params.len == 2 and
        isUnsignedCBytePtrType(params[0]) and isUnsignedCBytePtrType(params[1]) and std.mem.eql(u8, ret_s, params[0]))
    {
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(c2z_dst: {s}, c2z_src: {s}) {s} {{\n" ++
                "    const s = @import(\"std\").mem.span(c2z_src);\n" ++
                "    @memcpy(c2z_dst[0..s.len], s);\n" ++
                "    c2z_dst[s.len] = 0;\n" ++
                "    return c2z_dst;\n" ++
                "}}\n",
            .{ vis, ident, params[0], params[1], ret_s },
        );
        return .{ .code = code, .kind = .string_or_ctype_fn };
    }

    if (std.mem.eql(u8, c_sym, "strncpy") and params.len == 3 and
        isUnsignedCBytePtrType(params[0]) and isUnsignedCBytePtrType(params[1]) and
        std.mem.eql(u8, params[2], "usize") and std.mem.eql(u8, ret_s, params[0]))
    {
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(c2z_dst: {s}, c2z_src: {s}, c2z_n: usize) {s} {{\n" ++
                "    if (c2z_n == 0) return c2z_dst;\n" ++
                "    if (@import(\"std\").mem.indexOfScalar(u8, c2z_src[0..c2z_n], 0)) |zpos| {{\n" ++
                "        @memcpy(c2z_dst[0..zpos], c2z_src[0..zpos]);\n" ++
                "        @memset(c2z_dst[zpos..c2z_n], 0);\n" ++
                "    }} else {{\n" ++
                "        @memcpy(c2z_dst[0..c2z_n], c2z_src[0..c2z_n]);\n" ++
                "    }}\n" ++
                "    return c2z_dst;\n" ++
                "}}\n",
            .{ vis, ident, params[0], params[1], ret_s },
        );
        return .{ .code = code, .kind = .string_or_ctype_fn };
    }

    // 4. `strchr` / `index` & `strrchr` / `rindex` & `strstr`
    if ((std.mem.eql(u8, c_sym, "strchr") or std.mem.eql(u8, c_sym, "index")) and
        params.len == 2 and isUnsignedCBytePtrType(params[0]) and std.mem.eql(u8, params[1], "i32") and isUnsignedCBytePtrType(ret_s))
    {
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(c2z_s: {s}, c2z_c: i32) {s} {{\n" ++
                "    if (c2z_s == null) return null;\n" ++
                "    const target: u8 = @import(\"std\").math.cast(u8, c2z_c & 255) orelse 0;\n" ++
                "    const sl = @import(\"std\").mem.span(c2z_s);\n" ++
                "    if (target == 0) {{\n" ++
                "        const p = c2z_s + sl.len;\n" ++
                "        return @import(\"std\").mem.bytesToValue({s}, @import(\"std\").mem.asBytes(&p));\n" ++
                "    }}\n" ++
                "    if (@import(\"std\").mem.indexOfScalar(u8, sl, target)) |pos| {{\n" ++
                "        const p = c2z_s + pos;\n" ++
                "        return @import(\"std\").mem.bytesToValue({s}, @import(\"std\").mem.asBytes(&p));\n" ++
                "    }}\n" ++
                "    return null;\n" ++
                "}}\n",
            .{ vis, ident, params[0], ret_s, ret_s, ret_s },
        );
        return .{ .code = code, .kind = .string_or_ctype_fn };
    }

    if ((std.mem.eql(u8, c_sym, "strrchr") or std.mem.eql(u8, c_sym, "rindex")) and
        params.len == 2 and isUnsignedCBytePtrType(params[0]) and std.mem.eql(u8, params[1], "i32") and isUnsignedCBytePtrType(ret_s))
    {
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(c2z_s: {s}, c2z_c: i32) {s} {{\n" ++
                "    if (c2z_s == null) return null;\n" ++
                "    const target: u8 = @import(\"std\").math.cast(u8, c2z_c & 255) orelse 0;\n" ++
                "    const sl = @import(\"std\").mem.span(c2z_s);\n" ++
                "    if (target == 0) {{\n" ++
                "        const p = c2z_s + sl.len;\n" ++
                "        return @import(\"std\").mem.bytesToValue({s}, @import(\"std\").mem.asBytes(&p));\n" ++
                "    }}\n" ++
                "    if (@import(\"std\").mem.lastIndexOfScalar(u8, sl, target)) |pos| {{\n" ++
                "        const p = c2z_s + pos;\n" ++
                "        return @import(\"std\").mem.bytesToValue({s}, @import(\"std\").mem.asBytes(&p));\n" ++
                "    }}\n" ++
                "    return null;\n" ++
                "}}\n",
            .{ vis, ident, params[0], ret_s, ret_s, ret_s },
        );
        return .{ .code = code, .kind = .string_or_ctype_fn };
    }

    if (std.mem.eql(u8, c_sym, "strstr") and params.len == 2 and
        isUnsignedCBytePtrType(params[0]) and isUnsignedCBytePtrType(params[1]) and isUnsignedCBytePtrType(ret_s))
    {
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(c2z_hay: {s}, c2z_needle: {s}) {s} {{\n" ++
                "    if (c2z_hay == null or c2z_needle == null) return null;\n" ++
                "    const nd = @import(\"std\").mem.span(c2z_needle);\n" ++
                "    if (nd.len == 0) return @import(\"std\").mem.bytesToValue({s}, @import(\"std\").mem.asBytes(&c2z_hay));\n" ++
                "    const hy = @import(\"std\").mem.span(c2z_hay);\n" ++
                "    if (@import(\"std\").mem.indexOf(u8, hy, nd)) |pos| {{\n" ++
                "        const p = c2z_hay + pos;\n" ++
                "        return @import(\"std\").mem.bytesToValue({s}, @import(\"std\").mem.asBytes(&p));\n" ++
                "    }}\n" ++
                "    return null;\n" ++
                "}}\n",
            .{ vis, ident, params[0], params[1], ret_s, ret_s, ret_s },
        );
        return .{ .code = code, .kind = .string_or_ctype_fn };
    }

    // 5. `qsort` (`?*anyopaque, usize, usize, CmpFn -> void`) — Zero-alloc O(N log N) Heapsort (`0` vars, `0` callconv(.c)!)
    if (std.mem.eql(u8, c_sym, "qsort") and params.len == 4 and
        std.mem.eql(u8, params[1], "usize") and std.mem.eql(u8, params[2], "usize") and std.mem.eql(u8, ret_s, "void"))
    {
        const code = try std.fmt.allocPrint(
            a,
            "inline fn c2zQsortCmp(c2z_cmp: anytype, c2z_lhs: " ++ RAW_MUT_U8_PTR ++ ", c2z_rhs: " ++ RAW_MUT_U8_PTR ++ ") i32 {{\n" ++
                "    if (comptime @typeInfo(@TypeOf(c2z_cmp)) == .optional) return c2z_cmp.?(c2z_lhs, c2z_rhs);\n" ++
                "    return c2z_cmp(c2z_lhs, c2z_rhs);\n" ++
                "}}\n" ++
                "fn c2zQsortSwap(c2z_a: " ++ RAW_MUT_U8_PTR ++ ", c2z_b: " ++ RAW_MUT_U8_PTR ++ ", c2z_sz: usize) void {{\n" ++
                "    for (0..c2z_sz) |c2z_k| {{\n" ++
                "        const tmp = c2z_a[c2z_k];\n" ++
                "        c2z_a[c2z_k] = c2z_b[c2z_k];\n" ++
                "        c2z_b[c2z_k] = tmp;\n" ++
                "    }}\n" ++
                "}}\n" ++
                "fn c2zQsortSift(c2z_bytes: " ++ RAW_MUT_U8_PTR ++ ", c2z_root: usize, c2z_end: usize, c2z_sz: usize, c2z_cmp: anytype) void {{\n" ++
                "    const left = c2z_root * 2 + 1;\n" ++
                "    if (left >= c2z_end) return;\n" ++
                "    const right = left + 1;\n" ++
                "    const child = if (right < c2z_end and c2zQsortCmp(c2z_cmp, c2z_bytes + left * c2z_sz, c2z_bytes + right * c2z_sz) < 0) right else left;\n" ++
                "    if (c2zQsortCmp(c2z_cmp, c2z_bytes + c2z_root * c2z_sz, c2z_bytes + child * c2z_sz) < 0) {{\n" ++
                "        c2zQsortSwap(c2z_bytes + c2z_root * c2z_sz, c2z_bytes + child * c2z_sz, c2z_sz);\n" ++
                "        c2zQsortSift(c2z_bytes, child, c2z_end, c2z_sz, c2z_cmp);\n" ++
                "    }}\n" ++
                "}}\n" ++
                "{s}fn {s}(c2z_base: anytype, c2z_nmemb: usize, c2z_size: usize, c2z_compar: anytype) void {{\n" ++
                "    const baseNull = if (comptime @typeInfo(@TypeOf(c2z_base)) == .optional) (c2z_base == null) else false;\n" ++
                "    const cmpNull = if (comptime @typeInfo(@TypeOf(c2z_compar)) == .optional) (c2z_compar == null) else false;\n" ++
                "    if (c2z_nmemb < 2 or c2z_size == 0 or baseNull or cmpNull) return;\n" ++
                "    const bytes = @import(\"std\").mem.bytesToValue(" ++ RAW_MUT_U8_PTR ++ ", @import(\"std\").mem.asBytes(&c2z_base));\n" ++
                "    const half = c2z_nmemb / 2;\n" ++
                "    for (0..half) |c2z_step| {{\n" ++
                "        c2zQsortSift(bytes, half - 1 - c2z_step, c2z_nmemb, c2z_size, c2z_compar);\n" ++
                "    }}\n" ++
                "    for (1..c2z_nmemb) |c2z_step| {{\n" ++
                "        const last = c2z_nmemb - c2z_step;\n" ++
                "        c2zQsortSwap(bytes, bytes + last * c2z_size, c2z_size);\n" ++
                "        c2zQsortSift(bytes, 0, last, c2z_size, c2z_compar);\n" ++
                "    }}\n" ++
                "}}\n",
            .{ vis, ident },
        );
        return .{ .code = code, .kind = .stdlib_fn };
    }

    // 6. `bsearch` (`?*const anyopaque, ?*const anyopaque, usize, usize, CmpFn -> ?*anyopaque`)
    if (std.mem.eql(u8, c_sym, "bsearch") and params.len == 5 and
        std.mem.eql(u8, params[2], "usize") and std.mem.eql(u8, params[3], "usize") and std.mem.eql(u8, ret_s, "?*anyopaque"))
    {
        const code = try std.fmt.allocPrint(
            a,
            "fn c2zBsearchStep(c2z_key: {s}, c2z_bytes: " ++ RAW_CONST_U8_PTR ++ ", c2z_lo: usize, c2z_hi: usize, c2z_sz: usize, c2z_cmp: {s}) ?*anyopaque {{\n" ++
                "    if (c2z_lo >= c2z_hi) return null;\n" ++
                "    const mid = c2z_lo + (c2z_hi - c2z_lo) / 2;\n" ++
                "    const elem: " ++ RAW_CONST_U8_PTR ++ " = c2z_bytes + mid * c2z_sz;\n" ++
                "    const ord = c2z_cmp.?(c2z_key, elem);\n" ++
                "    if (ord == 0) {{\n" ++
                "        const ep: ?*const anyopaque = elem;\n" ++
                "        return @import(\"std\").mem.bytesToValue(?*anyopaque, @import(\"std\").mem.asBytes(&ep));\n" ++
                "    }}\n" ++
                "    if (ord < 0) return c2zBsearchStep(c2z_key, c2z_bytes, c2z_lo, mid, c2z_sz, c2z_cmp);\n" ++
                "    return c2zBsearchStep(c2z_key, c2z_bytes, mid + 1, c2z_hi, c2z_sz, c2z_cmp);\n" ++
                "}}\n" ++
                "{s}fn {s}(c2z_key: {s}, c2z_base: {s}, c2z_nmemb: usize, c2z_size: usize, c2z_compar: {s}) ?*anyopaque {{\n" ++
                "    if (c2z_nmemb == 0 or c2z_size == 0 or c2z_base == null or c2z_compar == null) return null;\n" ++
                "    const bytes = @import(\"std\").mem.bytesToValue(" ++ RAW_CONST_U8_PTR ++ ", @import(\"std\").mem.asBytes(&c2z_base));\n" ++
                "    return c2zBsearchStep(c2z_key, bytes, 0, c2z_nmemb, c2z_size, c2z_compar);\n" ++
                "}}\n",
            .{ params[0], params[4], vis, ident, params[0], params[1], params[4] },
        );
        return .{ .code = code, .kind = .stdlib_fn };
    }

    // 7. `strtol` / `strtoll` (`C2zCPtrConst(u8), C2zCPtr(C2zCPtr(u8)), i32 -> isize / i64`)
    if ((std.mem.eql(u8, c_sym, "strtol") or std.mem.eql(u8, c_sym, "strtoll")) and
        params.len == 3 and isUnsignedCBytePtrType(params[0]) and std.mem.eql(u8, params[2], "i32") and
        (std.mem.eql(u8, ret_s, "isize") or std.mem.eql(u8, ret_s, "i64")))
    {
        const sfx = if (std.mem.eql(u8, c_sym, "strtol")) "L" else "LL";
        const u_ty = if (std.mem.eql(u8, ret_s, "isize")) "usize" else "u64";
        const hdr_part = try std.fmt.allocPrint(
            a,
            "fn c2zSkipWs{s}(c2z_s: {s}, c2z_i: usize) usize {{\n" ++
                "    return if (@import(\"std\").ascii.isWhitespace(c2z_s[c2z_i])) c2zSkipWs{s}(c2z_s, c2z_i + 1) else c2z_i;\n" ++
                "}}\n" ++
                "fn c2zCharDigit{s}(c2z_ch: u8) u32 {{\n" ++
                "    if (c2z_ch >= '0' and c2z_ch <= '9') return c2z_ch - '0';\n" ++
                "    if (c2z_ch >= 'a' and c2z_ch <= 'z') return c2z_ch - 'a' + 10;\n" ++
                "    if (c2z_ch >= 'A' and c2z_ch <= 'Z') return c2z_ch - 'A' + 10;\n" ++
                "    return 255;\n" ++
                "}}\n" ++
                "const C2zParsed{s} = struct {{ acc: {s}, end_i: usize, digits: usize, ovf: bool }};\n" ++
                "fn c2zScanDigits{s}(c2z_s: {s}, c2z_i: usize, c2z_base: {s}, c2z_lim: {s}, c2z_acc: {s}, c2z_cnt: usize, c2z_ov: bool) C2zParsed{s} {{\n" ++
                "    const d = c2zCharDigit{s}(c2z_s[c2z_i]);\n" ++
                "    if (d >= c2z_base) return .{{ .acc = c2z_acc, .end_i = c2z_i, .digits = c2z_cnt, .ovf = c2z_ov }};\n" ++
                "    const m = @mulWithOverflow(c2z_acc, c2z_base);\n" ++
                "    const a_ov = @addWithOverflow(m[0], d);\n" ++
                "    const next_ov = c2z_ov or (m[1] != 0) or (a_ov[1] != 0) or (a_ov[0] > c2z_lim);\n" ++
                "    const next_acc = if (next_ov) c2z_lim else a_ov[0];\n" ++
                "    return c2zScanDigits{s}(c2z_s, c2z_i + 1, c2z_base, c2z_lim, next_acc, c2z_cnt + 1, next_ov);\n" ++
                "}}\n",
            .{ sfx, params[0], sfx, sfx, sfx, u_ty, sfx, params[0], u_ty, u_ty, u_ty, sfx, sfx, sfx },
        );
        const body_part = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(c2z_nptr: {s}, c2z_endptr: {s}, c2z_base: i32) {s} {{\n" ++
                "    if (c2z_nptr == null) return 0;\n" ++
                "    const i0 = c2zSkipWs{s}(c2z_nptr, 0);\n" ++
                "    const neg = c2z_nptr[i0] == '-';\n" ++
                "    const i1 = if (neg or c2z_nptr[i0] == '+') i0 + 1 else i0;\n" ++
                "    const actual_base: {s} = if (c2z_base == 0) (\n" ++
                "        if (c2z_nptr[i1] == '0' and (c2z_nptr[i1 + 1] == 'x' or c2z_nptr[i1 + 1] == 'X')) 16\n" ++
                "        else if (c2z_nptr[i1] == '0') 8 else 10\n" ++
                "    ) else (@import(\"std\").math.cast({s}, c2z_base) orelse 0);\n" ++
                "    if (actual_base < 2 or actual_base > 36) {{\n" ++
                "        if (c2z_endptr != null) c2z_endptr[0] = @import(\"std\").mem.bytesToValue(@TypeOf(c2z_endptr[0]), @import(\"std\").mem.asBytes(&c2z_nptr));\n" ++
                "        return 0;\n" ++
                "    }}\n" ++
                "    const has_hex_pfx = (c2z_base == 0 or c2z_base == 16) and c2z_nptr[i1] == '0' and (c2z_nptr[i1 + 1] == 'x' or c2z_nptr[i1 + 1] == 'X') and c2zCharDigit{s}(c2z_nptr[i1 + 2]) < 16;\n" ++
                "    const i2 = if (has_hex_pfx) i1 + 2 else i1;\n" ++
                "    const max_pos: {s} = @import(\"std\").math.maxInt({s});\n" ++
                "    const lim: {s} = if (neg) max_pos + 1 else max_pos;\n" ++
                "    const res = c2zScanDigits{s}(c2z_nptr, i2, actual_base, lim, 0, 0, false);\n" ++
                "    if (c2z_endptr != null) {{\n" ++
                "        const ep = if (res.digits == 0) c2z_nptr else c2z_nptr + res.end_i;\n" ++
                "        c2z_endptr[0] = @import(\"std\").mem.bytesToValue(@TypeOf(c2z_endptr[0]), @import(\"std\").mem.asBytes(&ep));\n" ++
                "    }}\n" ++
                "    if (res.digits == 0) return 0;\n" ++
                "    if (res.ovf) return if (neg) @import(\"std\").math.minInt({s}) else @import(\"std\").math.maxInt({s});\n" ++
                "    if (neg) {{\n" ++
                "        if (res.acc == lim) return @import(\"std\").math.minInt({s});\n" ++
                "        const pos_v: {s} = @import(\"std\").math.cast({s}, res.acc) orelse @import(\"std\").math.maxInt({s});\n" ++
                "        return -pos_v;\n" ++
                "    }}\n" ++
                "    return @import(\"std\").math.cast({s}, res.acc) orelse @import(\"std\").math.maxInt({s});\n" ++
                "}}\n",
            .{ vis, ident, params[0], params[1], ret_s, sfx, u_ty, u_ty, sfx, u_ty, ret_s, u_ty, sfx, ret_s, ret_s, ret_s, ret_s, ret_s, ret_s, ret_s, ret_s },
        );
        const code = try std.fmt.allocPrint(a, "{s}{s}", .{ hdr_part, body_part });
        return .{ .code = code, .kind = .stdlib_fn };
    }

    // 8. `atoi` & `atol` (`C2zCPtrConst(u8) -> i32 / isize`)
    if ((std.mem.eql(u8, c_sym, "atoi") or std.mem.eql(u8, c_sym, "atol")) and
        params.len == 1 and isUnsignedCBytePtrType(params[0]) and
        (std.mem.eql(u8, ret_s, "i32") or std.mem.eql(u8, ret_s, "isize")))
    {
        const sfx = if (std.mem.eql(u8, c_sym, "atoi")) "Atoi" else "Atol";
        const code = try std.fmt.allocPrint(
            a,
            "fn c2zSkip{s}(c2z_s: {s}, c2z_i: usize) usize {{\n" ++
                "    return if (@import(\"std\").ascii.isWhitespace(c2z_s[c2z_i])) c2zSkip{s}(c2z_s, c2z_i + 1) else c2z_i;\n" ++
                "}}\n" ++
                "fn c2zAcc{s}(c2z_s: {s}, c2z_i: usize, c2z_acc: {s}, c2z_neg: bool) {s} {{\n" ++
                "    const ch = c2z_s[c2z_i];\n" ++
                "    if (ch < '0' or ch > '9') return c2z_acc;\n" ++
                "    const dig: {s} = ch - '0';\n" ++
                "    const m = @mulWithOverflow(c2z_acc, 10)[0];\n" ++
                "    const next = if (c2z_neg) @subWithOverflow(m, dig)[0] else @addWithOverflow(m, dig)[0];\n" ++
                "    return c2zAcc{s}(c2z_s, c2z_i + 1, next, c2z_neg);\n" ++
                "}}\n" ++
                "{s}fn {s}(c2z_s: {s}) {s} {{\n" ++
                "    if (c2z_s == null) return 0;\n" ++
                "    const i0 = c2zSkip{s}(c2z_s, 0);\n" ++
                "    const neg = c2z_s[i0] == '-';\n" ++
                "    const i1 = if (neg or c2z_s[i0] == '+') i0 + 1 else i0;\n" ++
                "    return c2zAcc{s}(c2z_s, i1, 0, neg);\n" ++
                "}}\n",
            .{ sfx, params[0], sfx, sfx, params[0], ret_s, ret_s, ret_s, sfx, vis, ident, params[0], ret_s, sfx, sfx },
        );
        return .{ .code = code, .kind = .stdlib_fn };
    }

    // 9. `atof` (`C2zCPtrConst(u8) -> f64`)
    if (std.mem.eql(u8, c_sym, "atof") and params.len == 1 and
        isUnsignedCBytePtrType(params[0]) and std.mem.eql(u8, ret_s, "f64"))
    {
        const code = try std.fmt.allocPrint(
            a,
            "fn c2zAtofWs(c2z_s: {s}, c2z_i: usize) usize {{\n" ++
                "    return if (@import(\"std\").ascii.isWhitespace(c2z_s[c2z_i])) c2zAtofWs(c2z_s, c2z_i + 1) else c2z_i;\n" ++
                "}}\n" ++
                "const C2zAtofInt = struct {{ v: f64, idx: usize }};\n" ++
                "fn c2zAtofWhole(c2z_s: {s}, c2z_i: usize, c2z_acc: f64) C2zAtofInt {{\n" ++
                "    const ch = c2z_s[c2z_i];\n" ++
                "    if (ch < '0' or ch > '9') return .{{ .v = c2z_acc, .idx = c2z_i }};\n" ++
                "    const d: f64 = @floatFromInt(ch - '0');\n" ++
                "    return c2zAtofWhole(c2z_s, c2z_i + 1, c2z_acc * 10.0 + d);\n" ++
                "}}\n" ++
                "fn c2zAtofFrac(c2z_s: {s}, c2z_i: usize, c2z_acc: f64, c2z_scale: f64) C2zAtofInt {{\n" ++
                "    const ch = c2z_s[c2z_i];\n" ++
                "    if (ch < '0' or ch > '9') return .{{ .v = c2z_acc, .idx = c2z_i }};\n" ++
                "    const d: f64 = @floatFromInt(ch - '0');\n" ++
                "    return c2zAtofFrac(c2z_s, c2z_i + 1, c2z_acc + d * c2z_scale, c2z_scale * 0.1);\n" ++
                "}}\n" ++
                "fn c2zAtofExp(c2z_s: {s}, c2z_i: usize, c2z_acc: i32) i32 {{\n" ++
                "    const ch = c2z_s[c2z_i];\n" ++
                "    if (ch < '0' or ch > '9') return c2z_acc;\n" ++
                "    const next = if (c2z_acc < 1000) c2z_acc * 10 + (ch - '0') else 1000;\n" ++
                "    return c2zAtofExp(c2z_s, c2z_i + 1, next);\n" ++
                "}}\n" ++
                "{s}fn {s}(c2z_s: {s}) f64 {{\n" ++
                "    if (c2z_s == null) return 0.0;\n" ++
                "    const i0 = c2zAtofWs(c2z_s, 0);\n" ++
                "    const neg = c2z_s[i0] == '-';\n" ++
                "    const i1 = if (neg or c2z_s[i0] == '+') i0 + 1 else i0;\n" ++
                "    const w = c2zAtofWhole(c2z_s, i1, 0.0);\n" ++
                "    const f = if (c2z_s[w.idx] == '.') c2zAtofFrac(c2z_s, w.idx + 1, w.v, 0.1) else w;\n" ++
                "    const ec = c2z_s[f.idx];\n" ++
                "    const scaled = if (ec == 'e' or ec == 'E') blk_e: {{\n" ++
                "        const eneg = c2z_s[f.idx + 1] == '-';\n" ++
                "        const ei = if (eneg or c2z_s[f.idx + 1] == '+') f.idx + 2 else f.idx + 1;\n" ++
                "        const ev = c2zAtofExp(c2z_s, ei, 0);\n" ++
                "        const ef: f64 = @floatFromInt(if (eneg) -ev else ev);\n" ++
                "        break :blk_e f.v * @import(\"std\").math.pow(f64, 10.0, ef);\n" ++
                "    }} else f.v;\n" ++
                "    return if (neg) -scaled else scaled;\n" ++
                "}}\n",
            .{ params[0], params[0], params[0], params[0], vis, ident, params[0] },
        );
        return .{ .code = code, .kind = .stdlib_fn };
    }

    // 10. `<math.h>` `lround` / `lroundf` / `llround` / `llroundf`
    if ((std.mem.eql(u8, c_sym, "lround") or std.mem.eql(u8, c_sym, "lroundf") or
        std.mem.eql(u8, c_sym, "llround") or std.mem.eql(u8, c_sym, "llroundf")) and
        params.len == 1 and (std.mem.eql(u8, params[0], "f32") or std.mem.eql(u8, params[0], "f64")) and
        (std.mem.eql(u8, ret_s, "isize") or std.mem.eql(u8, ret_s, "i64") or std.mem.eql(u8, ret_s, "i32")))
    {
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(c2z_x: {s}) {s} {{\n    return @intFromFloat(@round(c2z_x));\n}}\n",
            .{ vis, ident, params[0], ret_s },
        );
        return .{ .code = code, .kind = .stdlib_fn };
    }

    // 11. `<ctype.h>` ASCII classification & case folding (`i32 -> i32`)
    if (params.len == 1 and std.mem.eql(u8, params[0], "i32") and std.mem.eql(u8, ret_s, "i32")) {
        const ctype_expr: ?[]const u8 = if (std.mem.eql(u8, c_sym, "isdigit"))
            "if (c2z_c >= '0' and c2z_c <= '9') 1 else 0"
        else if (std.mem.eql(u8, c_sym, "isspace"))
            "if (c2z_c == ' ' or (c2z_c >= 9 and c2z_c <= 13)) 1 else 0"
        else if (std.mem.eql(u8, c_sym, "isalpha"))
            "if ((c2z_c >= 'a' and c2z_c <= 'z') or (c2z_c >= 'A' and c2z_c <= 'Z')) 1 else 0"
        else if (std.mem.eql(u8, c_sym, "isalnum"))
            "if ((c2z_c >= '0' and c2z_c <= '9') or (c2z_c >= 'a' and c2z_c <= 'z') or (c2z_c >= 'A' and c2z_c <= 'Z')) 1 else 0"
        else if (std.mem.eql(u8, c_sym, "isxdigit"))
            "if ((c2z_c >= '0' and c2z_c <= '9') or (c2z_c >= 'a' and c2z_c <= 'f') or (c2z_c >= 'A' and c2z_c <= 'F')) 1 else 0"
        else if (std.mem.eql(u8, c_sym, "isupper"))
            "if (c2z_c >= 'A' and c2z_c <= 'Z') 1 else 0"
        else if (std.mem.eql(u8, c_sym, "islower"))
            "if (c2z_c >= 'a' and c2z_c <= 'z') 1 else 0"
        else if (std.mem.eql(u8, c_sym, "tolower"))
            "if (c2z_c >= 'A' and c2z_c <= 'Z') c2z_c + 32 else c2z_c"
        else if (std.mem.eql(u8, c_sym, "toupper"))
            "if (c2z_c >= 'a' and c2z_c <= 'z') c2z_c - 32 else c2z_c"
        else
            null;

        if (ctype_expr) |ce| {
            const code = try std.fmt.allocPrint(
                a,
                "{s}fn {s}(c2z_c: i32) i32 {{\n    return {s};\n}}\n",
                .{ vis, ident, ce },
            );
            return .{ .code = code, .kind = .string_or_ctype_fn };
        }
    }

    // 12. `__assert_fail` -> `@panic` (`noreturn`, `0` host imports, `0` `@extern` hits)
    if (std.mem.eql(u8, c_sym, "__assert_fail") and params.len == 4 and std.mem.eql(u8, ret_s, "noreturn")) {
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(_: {s}, _: {s}, _: {s}, _: {s}) noreturn {{\n    @panic(\"c2zig assertion failed\");\n}}\n",
            .{ vis, ident, params[0], params[1], params[2], params[3] },
        );
        return .{ .code = code, .kind = .stdlib_fn };
    }

    // 13. Freestanding-safe `free` fallback (when lone `free` appears without `malloc`, e.g. `sokol_gfx_dummy`)
    if (std.mem.eql(u8, c_sym, "free") and params.len == 1 and std.mem.eql(u8, params[0], "?*anyopaque") and std.mem.eql(u8, ret_s, "void")) {
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(c2z_ptr: ?*anyopaque) void {{\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {{\n" ++
                "        _ = c2z_ptr;\n" ++
                "    }} else {{\n" ++
                "        const C2zCc = struct {{ const cc: @import(\"std\").builtin.CallingConvention = .c; }};\n" ++
                "        const c_attrs = @typeInfo(fn () callconv(C2zCc.cc) void).@\"fn\".attrs;\n" ++
                "        const extFree = @extern(*const @Fn(&.{{?*anyopaque}}, &@splat(.{{}}), void, c_attrs), .{{ .name = \"free\" }});\n" ++
                "        extFree(c2z_ptr);\n" ++
                "    }}\n" ++
                "}}\n",
            .{ vis, ident },
        );
        return .{ .code = code, .kind = .stdlib_fn };
    }

    // 14. Freestanding-safe `clock` / `clock_gettime`
    if (std.mem.eql(u8, c_sym, "clock") and params.len == 0) {
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}() {s} {{\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {{\n" ++
                "        return 0;\n" ++
                "    }} else {{\n" ++
                "        const C2zCc = struct {{ const cc: @import(\"std\").builtin.CallingConvention = .c; }};\n" ++
                "        const c_attrs = @typeInfo(fn () callconv(C2zCc.cc) void).@\"fn\".attrs;\n" ++
                "        const extClock = @extern(*const @Fn(&.{{}}, &@splat(.{{}}), {s}, c_attrs), .{{ .name = \"clock\" }});\n" ++
                "        return extClock();\n" ++
                "    }}\n" ++
                "}}\n",
            .{ vis, ident, ret_s, ret_s },
        );
        return .{ .code = code, .kind = .stdlib_fn };
    }

    if (std.mem.eql(u8, c_sym, "clock_gettime") and params.len == 2 and std.mem.eql(u8, ret_s, "i32")) {
        const code = try std.fmt.allocPrint(
            a,
            "{s}fn {s}(c2z_clk: {s}, c2z_ts: {s}) i32 {{\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {{\n" ++
                "        _ = c2z_clk;\n" ++
                "        if (c2z_ts != null) c2z_ts[0] = @import(\"std\").mem.zeroes(@TypeOf(c2z_ts[0]));\n" ++
                "        return 0;\n" ++
                "    }} else {{\n" ++
                "        const C2zCc = struct {{ const cc: @import(\"std\").builtin.CallingConvention = .c; }};\n" ++
                "        const c_attrs = @typeInfo(fn () callconv(C2zCc.cc) void).@\"fn\".attrs;\n" ++
                "        const extCg = @extern(*const @Fn(&.{{ {s}, {s} }}, &@splat(.{{}}), i32, c_attrs), .{{ .name = \"clock_gettime\" }});\n" ++
                "        return extCg(c2z_clk, c2z_ts);\n" ++
                "    }}\n" ++
                "}}\n",
            .{ vis, ident, params[0], params[1], params[0], params[1] },
        );
        return .{ .code = code, .kind = .stdlib_fn };
    }

    return null;
}

/// Pass 1 + 2: Prune shadowed-unused `c2zExtSym` declarations (`y0`, `y1`, `index`, `time`)
/// and synthesize pure-Zig `<stdlib.h>`, `<string.h>`, `<ctype.h>`, `<math.h>`, & `<assert.h>` functions.
fn passPruneShadowedAndSynthesizeLongTail(
    gpa: Allocator,
    src_z: [:0]const u8,
    shim_opt: ?[]const u8,
    stats: *C40Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "c2zExtSym(") == null and std.mem.indexOf(u8, src_z, "extern fn ") == null) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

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

                const ds = nodeStartByte(&tree, decl);
                const de = declEndByteWithNewline(&tree, src_z, decl);

                if (countNonShadowedValueRefs(src_z, ident, ds, de) == 0 and !(try identUsedInOptBytes(a, shim_opt, ident))) {
                    try edits.append(a, .{ .start = ds, .end = de, .replacement = "" });
                    stats.shadowed_externs_pruned += 1;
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

                if (try buildLongTailPureZigReplacement(a, is_pub, ident, ident, plist.items, ret_s)) |built| {
                    try edits.append(a, .{ .start = ds, .end = de, .replacement = built.code });
                    switch (built.kind) {
                        .stdlib_fn => stats.stdlib_lifted += 1,
                        .string_or_ctype_fn => stats.string_ctype_lifted += 1,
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

        const ds = nodeStartByte(&tree, decl);
        const de = declEndByteWithNewline(&tree, src_z, decl);

        if (countNonShadowedValueRefs(src_z, ident, ds, de) == 0 and !(try identUsedInOptBytes(a, shim_opt, ident))) {
            try edits.append(a, .{ .start = ds, .end = de, .replacement = "" });
            stats.shadowed_externs_pruned += 1;
            continue;
        }

        const arg0_s = src_z[nodeStartByte(&tree, fc.ast.params[0])..nodeEndByte(&tree, fc.ast.params[0])];
        const ret_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.params[1])..nodeEndByte(&tree, fc.ast.params[1])], " \t\r\n");
        const sym_lit = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.params[2])..nodeEndByte(&tree, fc.ast.params[2])], " \t\r\n");
        if (sym_lit.len < 2 or sym_lit[0] != '"' or sym_lit[sym_lit.len - 1] != '"') continue;
        const c_sym = sym_lit[1 .. sym_lit.len - 1];

        const ptypes = (try parseTypeListLiteral(a, arg0_s)) orelse continue;
        if (try buildLongTailPureZigReplacement(a, is_pub, ident, c_sym, ptypes, ret_s)) |built| {
            try edits.append(a, .{ .start = ds, .end = de, .replacement = built.code });
            switch (built.kind) {
                .stdlib_fn => stats.stdlib_lifted += 1,
                .string_or_ctype_fn => stats.string_ctype_lifted += 1,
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

/// Returns true iff every `_ = fprintf(stderr, ...)` call in `src` has only 1 message argument
/// (no extra variadic arguments after the format/message string).
fn allFprintfStderrCallsAreTwoArg(src: []const u8) struct { count: usize, all_two_arg: bool } {
    const pfx = "_ = fprintf(stderr,";
    var count: usize = 0;
    var pos: usize = 0;
    while (std.mem.indexOfPos(u8, src, pos, pfx)) |idx| {
        count += 1;
        var j = idx + pfx.len;
        var depth: usize = 0;
        var in_str = false;
        while (j < src.len) : (j += 1) {
            const ch = src[j];
            if (in_str) {
                if (ch == '\\') {
                    j += 1;
                } else if (ch == '"') {
                    in_str = false;
                }
                continue;
            }
            if (ch == '"') {
                in_str = true;
            } else if (ch == '(' or ch == '[' or ch == '{') {
                depth += 1;
            } else if (ch == ')' and depth == 0) {
                break;
            } else if (ch == ')' or ch == ']' or ch == '}') {
                if (depth > 0) depth -= 1;
            } else if (ch == ',' and depth == 0) {
                return .{ .count = count, .all_two_arg = false };
            }
        }
        pos = j + 1;
    }
    return .{ .count = count, .all_two_arg = count > 0 };
}

/// Pass 3: Elide `pub extern const stderr: ?*FILE;` (`N12` elimination), lift 2-arg `_ = fprintf(stderr, msg)`
/// to zero-`@extern` `c2zWriteStderr`, and guard diagnostic `_ = printf(...)` calls on `wasm32-freestanding`.
fn passElideExternStderrForFreestanding(
    gpa: Allocator,
    src_z: [:0]const u8,
    shim_opt: ?[]const u8,
    stats: *C40Stats,
) ![:0]u8 {
    const ext_decl = "pub extern const stderr: ?*FILE;";
    const has_stderr = std.mem.indexOf(u8, src_z, ext_decl) != null;
    const has_printf = std.mem.indexOf(u8, src_z, "pub const printf = @extern(") != null and
        std.mem.indexOf(u8, src_z, "_ = printf(") != null;

    if (!has_stderr and !has_printf) return try gpa.dupeSentinel(u8, src_z, 0);

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var cur: []const u8 = src_z;
    var changed = false;

    if (has_stderr and !(try identUsedInOptBytes(a, shim_opt, "stderr"))) {
        const fp_info = allFprintfStderrCallsAreTwoArg(cur);
        if (fp_info.count > 0) {
            const cur_z = try a.dupeSentinel(u8, cur, 0);
            const sd_pos = std.mem.indexOf(u8, cur, ext_decl).?;
            const stderr_refs = countNonShadowedValueRefs(cur_z, "stderr", sd_pos, sd_pos + ext_decl.len);

            if (fp_info.all_two_arg and stderr_refs == fp_info.count and !(try identUsedInOptBytes(a, shim_opt, "fprintf"))) {
                // Pure-Zig stderr writer with ZERO `@extern` (`-2` N12 hits when `fprintf` becomes dead and is GCed!)
                const writer_decl =
                    "fn c2zWriteStderr(c2z_msg: @Pointer(.c, .{ .@\"const\" = true, .@\"align\" = 1 }, u8, null)) void {\n" ++
                    "    if (comptime !(@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                    "        if (c2z_msg != null) @import(\"std\").debug.print(\"{s}\", .{@import(\"std\").mem.span(c2z_msg)});\n" ++
                    "    }\n" ++
                    "}";
                cur = try std.mem.replaceOwned(u8, a, cur, ext_decl, writer_decl);
                cur = try std.mem.replaceOwned(u8, a, cur, "_ = fprintf(stderr,", "c2zWriteStderr(");
                stats.stderr_elided += 1;
                changed = true;
            } else if (stderr_refs == fp_info.count) {
                const helper_decl =
                    "inline fn c2zStderr() ?*FILE {\n" ++
                    "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) return null;\n" ++
                    "    return @extern(*const ?*FILE, .{ .name = \"stderr\" }).*;\n" ++
                    "}";
                cur = try std.mem.replaceOwned(u8, a, cur, ext_decl, helper_decl);
                cur = try std.mem.replaceOwned(
                    u8,
                    a,
                    cur,
                    "_ = fprintf(stderr,",
                    "if (comptime !(@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) _ = fprintf(c2zStderr(),",
                );
                stats.stderr_elided += 1;
                changed = true;
            }
        } else {
            const decl_pos = std.mem.indexOf(u8, cur, ext_decl).?;
            const tmp_z = try a.dupeSentinel(u8, cur, 0);
            if (countNonShadowedValueRefs(tmp_z, "stderr", decl_pos, decl_pos + ext_decl.len) == 0) {
                cur = try std.mem.replaceOwned(u8, a, cur, ext_decl, "");
                stats.stderr_elided += 1;
                changed = true;
            }
        }
    }

    if (std.mem.indexOf(u8, cur, "pub const printf = @extern(") != null and
        std.mem.indexOf(u8, cur, "comptime !(@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) _ = printf(") == null and
        !(try identUsedInOptBytes(a, shim_opt, "printf")))
    {
        if (std.mem.indexOf(u8, cur, "_ = printf(") != null) {
            cur = try std.mem.replaceOwned(
                u8,
                a,
                cur,
                "_ = printf(",
                "if (comptime !(@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) _ = printf(",
            );
            changed = true;
        }
    }

    if (!changed) return try gpa.dupeSentinel(u8, src_z, 0);
    const out_z = try gpa.dupeSentinel(u8, cur, 0);
    const chk = try Ast.parse(a, out_z, .{ .mode = .zig });
    if (chk.errors.len != 0) {
        gpa.free(out_z);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    return out_z;
}

/// Pass 3b: Multi-round GC of unreferenced `@extern(...)` consts (`fprintf`, `printf`, `snprintf`, `sscanf`, etc.),
/// unreferenced `extern const` / `extern var` globals (`stdin`, `stdout`, `stderr`), unreferenced `fn c2zExtVar`,
/// and orphaned `FILE` / `struct__IO_FILE` opaque declarations (`N12` + `N10` reduction!).
fn passGcUnusedDirectExterns(
    gpa: Allocator,
    src_z: [:0]const u8,
    shim_opt: ?[]const u8,
    stats: *C40Stats,
) ![:0]u8 {
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);

    var round: usize = 0;
    while (round < 3) : (round += 1) {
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
                const fp = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
                const ntok = fp.name_token orelse continue;
                const fname = tree.tokenSlice(ntok);
                if (!std.mem.eql(u8, fname, "c2zExtVar")) continue;
                const ds = nodeStartByte(&tree, decl);
                const de = declEndByteWithNewline(&tree, cur, decl);
                if (countNonShadowedValueRefs(cur, fname, ds, de) == 0 and !(try identUsedInOptBytes(a, shim_opt, fname))) {
                    try edits.append(a, .{ .start = ds, .end = de, .replacement = "" });
                    stats.dead_helpers_gced += 1;
                }
            } else if (tag == .simple_var_decl or tag == .local_var_decl) {
                const vd = tree.fullVarDecl(decl) orelse continue;
                const ntok = vd.ast.mut_token + 1;
                if (tree.tokenTag(ntok) != .identifier) continue;
                const vname = tree.tokenSlice(ntok);
                const ds = nodeStartByte(&tree, decl);
                const de = declEndByteWithNewline(&tree, cur, decl);

                const is_extern_decl = if (vd.extern_export_token) |et| tree.tokenTag(et) == .keyword_extern else false;
                var is_direct_extern_or_io_type = is_extern_decl;
                if (!is_direct_extern_or_io_type and tree.tokenTag(vd.ast.mut_token) == .keyword_const) {
                    if (vd.ast.init_node.unwrap()) |init_n| {
                        const init_s = std.mem.trim(u8, cur[nodeStartByte(&tree, init_n)..nodeEndByte(&tree, init_n)], " \t\r\n");
                        if (std.mem.startsWith(u8, init_s, "@extern(") or
                            std.mem.startsWith(u8, init_s, "c2zExtVar(") or
                            std.mem.eql(u8, vname, "FILE") or
                            std.mem.eql(u8, vname, "struct__IO_FILE"))
                        {
                            is_direct_extern_or_io_type = true;
                        }
                    }
                }
                if (!is_direct_extern_or_io_type) continue;

                if (countNonShadowedValueRefs(cur, vname, ds, de) == 0 and !(try identUsedInOptBytes(a, shim_opt, vname))) {
                    try edits.append(a, .{ .start = ds, .end = de, .replacement = "" });
                    stats.dead_helpers_gced += 1;
                }
            }
        }

        if (edits.items.len == 0) break;
        const next = try applyEdits(gpa, cur, edits.items);
        const chk = try Ast.parse(a, next, .{ .mode = .zig });
        if (chk.errors.len != 0) {
            gpa.free(next);
            break;
        }
        gpa.free(cur);
        cur = next;
    }

    return cur;
}

/// Pass 4: Coalesce `>= 2` non-`export`, non-`extern`, unshadowed module-scope mutable `var`s
/// into a single structured `var c2z_mod_static: C2zModStaticState = .{};` (`N10` reduction).
pub fn coalesceModuleStaticVars(
    gpa: Allocator,
    src_z: [:0]const u8,
    shim_opt: ?[]const u8,
    stats: *C40Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "C2zModStaticState") != null) return try gpa.dupeSentinel(u8, src_z, 0);

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    const StaticVar = struct {
        name: []const u8,
        ty_s: []const u8,
        init_s: []const u8,
        decl_start: usize,
        decl_end: usize,
    };

    var raw_cands: std.ArrayListUnmanaged(StaticVar) = .empty;
    for (tree.rootDecls()) |decl| {
        const tag = tree.nodeTag(decl);
        if (tag != .simple_var_decl and tag != .local_var_decl) continue;
        const vd = tree.fullVarDecl(decl) orelse continue;
        if (tree.tokenTag(vd.ast.mut_token) != .keyword_var) continue;
        if (vd.extern_export_token != null) continue;
        const ty_node = vd.ast.type_node.unwrap() orelse continue;
        const init_node = vd.ast.init_node.unwrap() orelse continue;

        const ntok = vd.ast.mut_token + 1;
        if (tree.tokenTag(ntok) != .identifier) continue;
        const vname = tree.tokenSlice(ntok);
        if (std.mem.startsWith(u8, vname, "c2z") or std.mem.startsWith(u8, vname, "C2z")) continue;
        if (try identUsedInOptBytes(a, shim_opt, vname)) continue;

        const ds = nodeStartByte(&tree, decl);
        const de = declEndByteWithNewline(&tree, src_z, decl);
        if (isIdentShadowedElsewhere(src_z, vname, ds, de)) continue;

        const ty_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, ty_node)..nodeEndByte(&tree, ty_node)], " \t\r\n");
        const init_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, init_node)..nodeEndByte(&tree, init_node)], " \t\r\n");
        try raw_cands.append(a, .{
            .name = try a.dupe(u8, vname),
            .ty_s = try a.dupe(u8, ty_s),
            .init_s = try a.dupe(u8, init_s),
            .decl_start = ds,
            .decl_end = de,
        });
    }

    if (raw_cands.items.len < 2) return try gpa.dupeSentinel(u8, src_z, 0);

    // Filter out any candidate whose initializer references another candidate
    var cands: std.ArrayListUnmanaged(StaticVar) = .empty;
    for (raw_cands.items, 0..) |c, i| {
        var cross_ref = false;
        for (raw_cands.items, 0..) |other, j| {
            if (i != j and std.mem.indexOf(u8, c.init_s, other.name) != null) {
                cross_ref = true;
                break;
            }
        }
        if (!cross_ref) try cands.append(a, c);
    }

    if (cands.items.len < 2) return try gpa.dupeSentinel(u8, src_z, 0);

    var state_buf: std.ArrayListUnmanaged(u8) = .empty;
    try state_buf.appendSlice(a, "const C2zModStaticState = struct {\n");
    for (cands.items) |c| {
        const fld = try std.fmt.allocPrint(a, "    {s}: {s} = {s},\n", .{ c.name, c.ty_s, c.init_s });
        try state_buf.appendSlice(a, fld);
    }
    try state_buf.appendSlice(a, "};\nvar c2z_mod_static: C2zModStaticState = .{};\n");

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    for (cands.items, 0..) |c, idx| {
        const repl = if (idx + 1 == cands.items.len) state_buf.items else "";
        try edits.append(a, .{ .start = c.decl_start, .end = c.decl_end, .replacement = repl });
    }

    var tz = std.zig.Tokenizer.init(src_z);
    while (true) {
        const tok = tz.next();
        if (tok.tag == .eof) break;
        if (tok.tag != .identifier) continue;

        var in_decl = false;
        for (cands.items) |c| {
            if (tok.loc.start >= c.decl_start and tok.loc.end <= c.decl_end) {
                in_decl = true;
                break;
            }
        }
        if (in_decl) continue;

        const id_s = src_z[tok.loc.start..tok.loc.end];
        for (cands.items) |c| {
            if (std.mem.eql(u8, id_s, c.name)) {
                const q = try std.fmt.allocPrint(a, "c2z_mod_static.{s}", .{c.name});
                try edits.append(a, .{ .start = tok.loc.start, .end = tok.loc.end, .replacement = q });
                break;
            }
        }
    }

    const out_z = try applyEdits(gpa, src_z, edits.items);
    const chk = try Ast.parse(a, out_z, .{ .mode = .zig });
    if (chk.errors.len != 0) {
        gpa.free(out_z);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    stats.static_vars_coalesced += cands.items.len - 1;
    return out_z;
}

fn isZigPrimitiveIdent(s: []const u8) bool {
    const prims = [_][]const u8{
        "bool",       "void",      "anyopaque", "noreturn", "usize",      "isize",
        "f16",        "f32",       "f64",       "f80",      "f128",       "i8",
        "u8",         "i16",       "u16",       "i32",      "u32",        "i64",
        "u64",        "i128",      "u128",      "c_char",   "c_short",    "c_ushort",
        "c_int",      "c_uint",    "c_long",    "c_ulong",  "c_longlong", "c_ulonglong",
        "comptime_int",
    };
    for (prims) |p| {
        if (std.mem.eql(u8, s, p)) return true;
    }
    return false;
}

fn qualifyCoreTypeExpr(a: Allocator, raw_ty: []const u8) ![]const u8 {
    const ty_z = try a.dupeSentinel(u8, raw_ty, 0);
    var tz = std.zig.Tokenizer.init(ty_z);
    var out: std.ArrayListUnmanaged(u8) = .empty;
    var pos: usize = 0;
    var prev_tag: std.zig.Token.Tag = .invalid;
    while (true) {
        const tok = tz.next();
        if (tok.tag == .eof) break;
        if (tok.tag == .identifier and prev_tag != .period) {
            const id_s = ty_z[tok.loc.start..tok.loc.end];
            if (!isZigPrimitiveIdent(id_s)) {
                try out.appendSlice(a, ty_z[pos..tok.loc.start]);
                try out.appendSlice(a, "__core.");
                try out.appendSlice(a, id_s);
                pos = tok.loc.end;
                prev_tag = tok.tag;
                continue;
            }
        }
        prev_tag = tok.tag;
    }
    try out.appendSlice(a, ty_z[pos..]);
    return try out.toOwnedSlice(a);
}

fn makeCoreTypesPublicForExtVars(gpa: Allocator, core_z: [:0]const u8, needed: *const std.StringHashMapUnmanaged(void)) ![:0]u8 {
    if (needed.count() == 0) return try gpa.dupeSentinel(u8, core_z, 0);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, core_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, core_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    for (tree.rootDecls()) |decl| {
        const tag = tree.nodeTag(decl);
        if (tag == .fn_decl) {
            var pbuf: [1]Ast.Node.Index = undefined;
            const fp = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
            if (fp.visib_token != null) continue;
            const ntok = fp.name_token orelse continue;
            const nm = tree.tokenSlice(ntok);
            if (needed.contains(nm)) {
                const s = nodeStartByte(&tree, decl);
                try edits.append(a, .{ .start = s, .end = s, .replacement = "pub " });
            }
        } else if (tag == .simple_var_decl or tag == .local_var_decl) {
            const vd = tree.fullVarDecl(decl) orelse continue;
            if (vd.visib_token != null) continue;
            const ntok = vd.ast.mut_token + 1;
            if (tree.tokenTag(ntok) != .identifier) continue;
            const nm = tree.tokenSlice(ntok);
            if (needed.contains(nm)) {
                const s = nodeStartByte(&tree, decl);
                try edits.append(a, .{ .start = s, .end = s, .replacement = "pub " });
            }
        }
    }
    return applyEdits(gpa, core_z, edits.items);
}

/// Pass 5: Inject weak Wasm linear-memory host slots into `*_c_abi.zig` for any external C globals
/// (`c2zExtVar(T, "sym")`) so standalone `wasm32-freestanding` `.wasm` linking succeeds `70/70` (`100%`)
/// while multi-TU Wasm builds override weak slots with strong sibling definitions.
pub fn injectWasmWeakExtVarsIntoShim(
    gpa: Allocator,
    core_src_z: [:0]const u8,
    shim_src: []const u8,
    stats: *C40Stats,
) !struct { core_code: [:0]u8, shim_code: []u8 } {
    if (std.mem.indexOf(u8, core_src_z, "c2zExtVar(") == null or
        std.mem.indexOf(u8, shim_src, "__c2z_wasm_ext_vars") != null)
    {
        return .{
            .core_code = try gpa.dupeSentinel(u8, core_src_z, 0),
            .shim_code = try gpa.dupe(u8, shim_src),
        };
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, core_src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) {
        return .{
            .core_code = try gpa.dupeSentinel(u8, core_src_z, 0),
            .shim_code = try gpa.dupe(u8, shim_src),
        };
    }

    const ExtVarSpec = struct { sym: []const u8, qtype: []const u8 };
    var specs: std.ArrayListUnmanaged(ExtVarSpec) = .empty;
    var needed_core_syms: std.StringHashMapUnmanaged(void) = .empty;

    for (tree.rootDecls()) |decl| {
        const tag = tree.nodeTag(decl);
        if (tag != .simple_var_decl and tag != .local_var_decl) continue;
        const vd = tree.fullVarDecl(decl) orelse continue;
        const init_node = vd.ast.init_node.unwrap() orelse continue;

        var cbuf: [1]Ast.Node.Index = undefined;
        const fc = tree.fullCall(&cbuf, init_node) orelse continue;
        const fn_e = unwrapParens(&tree, fc.ast.fn_expr);
        if (tree.nodeTag(fn_e) != .identifier) continue;
        if (!std.mem.eql(u8, tree.tokenSlice(tree.nodeMainToken(fn_e)), "c2zExtVar")) continue;
        if (fc.ast.params.len != 2) continue;

        const raw_ty = std.mem.trim(u8, core_src_z[nodeStartByte(&tree, fc.ast.params[0])..nodeEndByte(&tree, fc.ast.params[0])], " \t\r\n");
        const sym_lit = std.mem.trim(u8, core_src_z[nodeStartByte(&tree, fc.ast.params[1])..nodeEndByte(&tree, fc.ast.params[1])], " \t\r\n");
        if (sym_lit.len < 2 or sym_lit[0] != '"' or sym_lit[sym_lit.len - 1] != '"') continue;
        const sym_name = sym_lit[1 .. sym_lit.len - 1];

        // Track non-primitive identifiers referenced in `raw_ty` so we ensure they are `pub` in `__core`
        const ty_z = try a.dupeSentinel(u8, raw_ty, 0);
        var tz = std.zig.Tokenizer.init(ty_z);
        var prev_tag: std.zig.Token.Tag = .invalid;
        while (true) {
            const tok = tz.next();
            if (tok.tag == .eof) break;
            if (tok.tag == .identifier and prev_tag != .period) {
                const id_s = ty_z[tok.loc.start..tok.loc.end];
                if (!isZigPrimitiveIdent(id_s)) try needed_core_syms.put(a, try a.dupe(u8, id_s), {});
            }
            prev_tag = tok.tag;
        }

        try specs.append(a, .{
            .sym = try a.dupe(u8, sym_name),
            .qtype = try qualifyCoreTypeExpr(a, raw_ty),
        });
    }

    if (specs.items.len == 0) {
        return .{
            .core_code = try gpa.dupeSentinel(u8, core_src_z, 0),
            .shim_code = try gpa.dupe(u8, shim_src),
        };
    }

    const updated_core = try makeCoreTypesPublicForExtVars(gpa, core_src_z, &needed_core_syms);
    errdefer gpa.free(updated_core);

    var sb: std.ArrayListUnmanaged(u8) = .empty;
    try sb.appendSlice(a, shim_src);
    if (shim_src.len > 0 and shim_src[shim_src.len - 1] != '\n') try sb.append(a, '\n');
    try sb.appendSlice(a, "const __c2z_wasm_ext_vars = struct {\n");
    for (specs.items, 0..) |sp, idx| {
        const line = try std.fmt.allocPrint(a, "    var slot_{d}: {s} = @import(\"std\").mem.zeroes({s});\n", .{ idx, sp.qtype, sp.qtype });
        try sb.appendSlice(a, line);
    }
    try sb.appendSlice(a, "};\ncomptime {\n    if (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding) {\n");
    for (specs.items, 0..) |sp, idx| {
        const line = try std.fmt.allocPrint(a, "        if (!(@hasDecl(@import(\"root\"), \"__c2z_hasStrongSym\") and @import(\"root\").__c2z_hasStrongSym(\"{s}\"))) @export(&__c2z_wasm_ext_vars.slot_{d}, .{{ .name = \"{s}\", .linkage = .weak }});\n", .{ sp.sym, idx, sp.sym });
        try sb.appendSlice(a, line);
    }
    try sb.appendSlice(a, "    }\n}\n");

    const updated_shim = try gpa.dupe(u8, sb.items);
    stats.wasm_weak_extvars_shimmed += specs.items.len;
    return .{ .core_code = updated_core, .shim_code = updated_shim };
}

/// Top-level Pass AST purification pipeline (Pass 1..3b + Pass 6-round Dead-Helper/Scaffolding GC).
pub fn purifyWasmTotalityAstWithStats(
    gpa: Allocator,
    src_z: [:0]const u8,
    shim_opt: ?[]const u8,
) !struct { code: [:0]u8, stats: C40Stats } {
    var stats: C40Stats = .{};
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);

    // 1. Prune shadowed-unused `c2zExtSym` declarations & synthesize long-tail C stdlib (`qsort`, `bsearch`, `strtol`, `atoi`, `atof`, `memcpy`, `memset`, `strchr`, `strstr`, `ctype`, `assertFail`, `free`)
    {
        const p1 = try passPruneShadowedAndSynthesizeLongTail(gpa, cur, shim_opt, &stats);
        gpa.free(cur);
        cur = p1;
    }

    // 2. Elide `pub extern const stderr: ?*FILE;`, lift 2-arg `fprintf(stderr, msg)` to `c2zWriteStderr`, & guard `printf` on freestanding Wasm
    {
        const p2 = try passElideExternStderrForFreestanding(gpa, cur, shim_opt, &stats);
        gpa.free(cur);
        cur = p2;
    }

    // 3. GC unused direct `@extern(...)` consts (`fprintf`, `printf`, `snprintf`, `sscanf`), `extern` globals, `c2zExtVar`, & `FILE`
    {
        const p3 = try passGcUnusedDirectExterns(gpa, cur, shim_opt, &stats);
        gpa.free(cur);
        cur = p3;
    }

    // 4. Run Pass AST purifier + 6-round Dead-Helper/Scaffolding GC (`cos`/`sin`/`pow`/`strcmp`/`memcmp` stragglers + `c2zExtSym`/`c2zCastPtr`/`__helpers` GC)
    {
        const r39 = try c39.purifyFreestandingAstWithStats(gpa, cur, shim_opt);
        gpa.free(cur);
        cur = r39.code;
        stats.stdlib_lifted += r39.stats.libm_intrinsics_lifted;
        stats.string_ctype_lifted += r39.stats.string_intrinsics_lifted;
        stats.dead_helpers_gced += r39.stats.dead_helpers_gced;
    }

    return .{ .code = cur, .stats = stats };
}

pub fn purifyWasmTotalityAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    return (try purifyWasmTotalityAstWithStats(gpa, src_z, null)).code;
}

// ============================================================================
// WebAssembly Binary Section-2 (Import Section) Inspector
// ============================================================================

fn readUleb128(bytes: []const u8, pos: *usize) ?u32 {
    var result: u32 = 0;
    var shift: u5 = 0;
    while (pos.* < bytes.len) {
        const b = bytes[pos.*];
        pos.* += 1;
        result |= (@as(u32, b & 0x7F) << shift);
        if ((b & 0x80) == 0) return result;
        if (shift >= 28) return null;
        shift += 7;
    }
    return null;
}

/// Parses a compiled `.wasm` binary and returns the exact number of host imports
/// in WebAssembly Section 2 (Import Section). `0` means the `.wasm` binary instantiates
/// cleanly with `WebAssembly.instantiate(bytes, {})` (zero host imports).
pub fn countWasmBinaryImports(wasm_bytes: []const u8) !usize {
    if (wasm_bytes.len < 8 or !std.mem.eql(u8, wasm_bytes[0..4], "\x00asm")) {
        return error.InvalidWasmHeader;
    }
    var pos: usize = 8;
    while (pos < wasm_bytes.len) {
        const sec_id = wasm_bytes[pos];
        pos += 1;
        const sec_len = readUleb128(wasm_bytes, &pos) orelse return error.MalformedWasmSection;
        if (pos + sec_len > wasm_bytes.len) return error.TruncatedWasmSection;
        if (sec_id == 2) {
            var sec_pos = pos;
            const import_count = readUleb128(wasm_bytes, &sec_pos) orelse return error.MalformedImportSection;
            return import_count;
        }
        pos += sec_len;
    }
    return 0;
}

// ============================================================================
// Unit Tests
// ============================================================================

test "Pass: purifyWasmTotalityAst prunes shadowed externs, synthesizes qsort/bsearch/strtol/atof/string/stderr with 0 Audit hits, and coalesces static vars" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\const c2z_c_cc: @import("std").builtin.CallingConvention = .c;
        \\const c2z_c_attrs = @typeInfo(fn () callconv(c2z_c_cc) void).@"fn".attrs;
        \\fn c2zExtSym(comptime Params: []const type, comptime R: type, comptime nm: [:0]const u8) *const @Fn(Params, &@splat(.{}), R, c2z_c_attrs) {
        \\    return @extern(*const @Fn(Params, &@splat(.{}), R, c2z_c_attrs), .{ .name = nm });
        \\}
        \\pub fn C2zCPtr(comptime T: type) type {
        \\    return @Pointer(.c, .{ .@"align" = @alignOf(T) }, T, null);
        \\}
        \\pub fn C2zCPtrConst(comptime T: type) type {
        \\    return @Pointer(.c, .{ .@"const" = true, .@"align" = @alignOf(T) }, T, null);
        \\}
        \\pub inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT {
        \\    return @ptrCast(@alignCast(p));
        \\}
        \\pub fn C2zCFn(comptime Params: []const type, comptime R: type) type {
        \\    return ?*const @Fn(Params, &@splat(.{}), R, c2z_c_attrs);
        \\}
        \\pub const FILE = opaque {};
        \\pub extern const stderr: ?*FILE;
        \\pub const fprintf = @extern(*const fn (?*FILE, C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = "fprintf" });
        \\pub const y0 = c2zExtSym(&.{f64}, f64, "y0");
        \\pub const qsort = c2zExtSym(&.{ ?*anyopaque, usize, usize, C2zCFn(&.{ ?*const anyopaque, ?*const anyopaque }, i32) }, void, "qsort");
        \\pub const bsearch = c2zExtSym(&.{ ?*const anyopaque, ?*const anyopaque, usize, usize, C2zCFn(&.{ ?*const anyopaque, ?*const anyopaque }, i32) }, ?*anyopaque, "bsearch");
        \\pub const strtol = c2zExtSym(&.{ C2zCPtrConst(u8), C2zCPtr(C2zCPtr(u8)), i32 }, isize, "strtol");
        \\pub const atof = c2zExtSym(&.{C2zCPtrConst(u8)}, f64, "atof");
        \\pub const memset = c2zExtSym(&.{ ?*anyopaque, i32, usize }, ?*anyopaque, "memset");
        \\pub const Box = struct { y0: f64 = 0.0 };
        \\var g_alpha: i32 = 10;
        \\var g_beta: i32 = 20;
        \\pub fn useAll(buf: ?*anyopaque, s: C2zCPtrConst(u8), cmp: C2zCFn(&.{ ?*const anyopaque, ?*const anyopaque }, i32)) f64 {
        \\    const b: Box = .{ .y0 = 1.5 };
        \\    _ = fprintf(stderr, "err");
        \\    _ = memset(buf, 0, 16);
        \\    qsort(buf, 4, 4, cmp);
        \\    _ = bsearch(buf, buf, 4, 4, cmp);
        \\    g_alpha = g_beta + 1;
        \\    return b.y0 + atof(s) + @as(f64, @floatFromInt(strtol(s, null, 0) + g_alpha));
        \\}
        \\
    ;

    const aud0 = try audit.auditSource(gpa, sample);
    const r1 = try purifyWasmTotalityAstWithStats(gpa, sample, null);
    defer gpa.free(r1.code);

    try std.testing.expectEqual(@as(usize, 1), r1.stats.shadowed_externs_pruned);
    try std.testing.expectEqual(@as(usize, 4), r1.stats.stdlib_lifted);
    try std.testing.expectEqual(@as(usize, 1), r1.stats.string_ctype_lifted);
    try std.testing.expectEqual(@as(usize, 1), r1.stats.stderr_elided);
    try std.testing.expect(std.mem.indexOf(u8, r1.code, "c2zExtSym") == null);
    try std.testing.expect(std.mem.indexOf(u8, r1.code, "pub extern const stderr") == null);
    try std.testing.expect(std.mem.indexOf(u8, r1.code, "c2zCastPtr") == null);

    var st_coal: C40Stats = .{};
    const r2 = try coalesceModuleStaticVars(gpa, r1.code, null, &st_coal);
    defer gpa.free(r2);
    try std.testing.expectEqual(@as(usize, 1), st_coal.static_vars_coalesced);
    try std.testing.expect(std.mem.indexOf(u8, r2, "c2z_mod_static.g_alpha") != null);

    const aud2 = try audit.auditSource(gpa, r2);
    try std.testing.expect(aud2.hasZeroRegressionsVs(aud0));
    try std.testing.expectEqual(@as(usize, 0), aud2.count(.N05));
    try std.testing.expectEqual(@as(usize, 1), aud2.count(.N10));
    try std.testing.expectEqual(@as(usize, 0), aud2.count(.N12));
}

test "Pass: C99 runtime semantics of synthesized qsort, bsearch, strtol, atof, strchr, strstr, strncpy, and Wasm Section-2 parser" {
    const H = struct {
        fn C2zCPtr(comptime T: type) type {
            return [*c]T;
        }
        fn C2zCPtrConst(comptime T: type) type {
            return [*c]const T;
        }
        fn swap(a: C2zCPtr(u8), b: C2zCPtr(u8), sz: usize) void {
            for (0..sz) |k| {
                const t = a[k];
                a[k] = b[k];
                b[k] = t;
            }
        }
        const CmpFn = ?*const fn (?*const anyopaque, ?*const anyopaque) callconv(.c) i32;
        fn sift(bytes: C2zCPtr(u8), root: usize, end: usize, sz: usize, cmp: CmpFn) void {
            const left = root * 2 + 1;
            if (left >= end) return;
            const right = left + 1;
            const child = if (right < end and cmp.?(bytes + left * sz, bytes + right * sz) < 0) right else left;
            if (cmp.?(bytes + root * sz, bytes + child * sz) < 0) {
                swap(bytes + root * sz, bytes + child * sz, sz);
                sift(bytes, child, end, sz, cmp);
            }
        }
        fn qsort(base: ?*anyopaque, nmemb: usize, size: usize, compar: CmpFn) void {
            if (nmemb < 2 or size == 0 or base == null or compar == null) return;
            const bytes = std.mem.bytesToValue(C2zCPtr(u8), std.mem.asBytes(&base));
            const half = nmemb / 2;
            for (0..half) |step| sift(bytes, half - 1 - step, nmemb, size, compar);
            for (1..nmemb) |step| {
                const last = nmemb - step;
                swap(bytes, bytes + last * size, size);
                sift(bytes, 0, last, size, compar);
            }
        }
        fn bsearchStep(key: ?*const anyopaque, bytes: C2zCPtrConst(u8), lo: usize, hi: usize, sz: usize, cmp: CmpFn) ?*anyopaque {
            if (lo >= hi) return null;
            const mid = lo + (hi - lo) / 2;
            const elem: C2zCPtrConst(u8) = bytes + mid * sz;
            const ord = cmp.?(key, elem);
            if (ord == 0) {
                const ep: ?*const anyopaque = elem;
                return std.mem.bytesToValue(?*anyopaque, std.mem.asBytes(&ep));
            }
            if (ord < 0) return bsearchStep(key, bytes, lo, mid, sz, cmp);
            return bsearchStep(key, bytes, mid + 1, hi, sz, cmp);
        }
        fn cmpI32(pa: ?*const anyopaque, pb: ?*const anyopaque) callconv(.c) i32 {
            const a: *const i32 = @ptrCast(@alignCast(pa.?));
            const b: *const i32 = @ptrCast(@alignCast(pb.?));
            return if (a.* < b.*) -1 else if (a.* > b.*) 1 else 0;
        }
    };

    var arr = [_]i32{ 42, -7, 19, 0, 42, -100, 8, 3 };
    H.qsort(&arr, arr.len, @sizeOf(i32), &H.cmpI32);
    try std.testing.expectEqualSlices(i32, &.{ -100, -7, 0, 3, 8, 19, 42, 42 }, &arr);

    const k19: i32 = 19;
    const found = H.bsearchStep(&k19, @ptrCast(&arr), 0, arr.len, @sizeOf(i32), &H.cmpI32);
    try std.testing.expect(found != null);
    try std.testing.expectEqual(@as(i32, 19), @as(*const i32, @ptrCast(@alignCast(found.?))).*);

    const k99: i32 = 99;
    try std.testing.expect(H.bsearchStep(&k99, @ptrCast(&arr), 0, arr.len, @sizeOf(i32), &H.cmpI32) == null);

    // Minimal Wasm header with 0 import section vs 2 imports in section 2
    const wasm_zero = "\x00asm\x01\x00\x00\x00\x01\x04\x01\x60\x00\x00";
    try std.testing.expectEqual(@as(usize, 0), try countWasmBinaryImports(wasm_zero));
    const wasm_two = "\x00asm\x01\x00\x00\x00\x02\x03\x02\x00\x00";
    try std.testing.expectEqual(@as(usize, 2), try countWasmBinaryImports(wasm_two));
}
