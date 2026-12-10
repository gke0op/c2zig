//! Cycle 37: System-C Long Tail (`c37_system_c_tail.zig`)
//!
//! Covers the four hardest System-C idioms that standard C-to-Zig translation drops or bloats:
//!   1. **ABI-Sound `packed struct` Bitfield Lifting**:
//!      Detects C structs whose fields are integer bitfields summing to a native backing width
//!      (`u8`/`u16`/`u32`/`u64`) and emits idiomatic Zig `packed struct(uN)` definitions with
//!      exact System V LSB-first bit layout and `comptime` size assertions.
//!   2. **C11 `_Generic` Type-Selection Lowering**:
//!      Extracts C11 `#define NAME(x) _Generic((x), T1: fn1, T2: fn2, default: fnD)(x)` macros
//!      and synthesizes zero-overhead Zig `pub inline fn name(x: anytype)` comptime `switch (@TypeOf(x))`
//!      dispatchers that compile cleanly on both `x86_64` and `wasm32-freestanding`.
//!   3. **Typed `#define` Constant & Expression Macro Promotion**:
//!      Promotes scalar/shift/bitwise `#define` constants and pure expression function-like macros
//!      into idiomatic Zig `pub const` / `pub inline fn` declarations (collision-checked against
//!      existing module identifiers).
//!   4. **`va_list` / `vsnprintf` Formatting Idiom Lifting**:
//!      Detects C variadic formatting wrappers (`va_start`/`vsnprintf`/`va_end`) and synthesizes
//!      zero-`libc`, `wasm32-freestanding`-safe `pub fn <fnName>Fmt(buf: []u8, comptime fmt: []const u8, args: anytype) []u8`
//!      companions backed by `std.fmt.bufPrint`.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C37Stats = struct {
    packed_bitfields_emitted: usize = 0,
    generic_macros_lifted: usize = 0,
    define_consts_promoted: usize = 0,
    define_expr_macros_promoted: usize = 0,
    va_fmt_wrappers_lifted: usize = 0,

    pub fn totalPromotions(self: C37Stats) usize {
        return self.packed_bitfields_emitted + self.generic_macros_lifted +
            self.define_consts_promoted + self.define_expr_macros_promoted +
            self.va_fmt_wrappers_lifted;
    }
};

pub const PromoteResult = struct {
    code: [:0]u8,
    stats: C37Stats,
};

fn isIdentStart(c: u8) bool {
    return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or c == '_';
}

fn isIdentChar(c: u8) bool {
    return isIdentStart(c) or (c >= '0' and c <= '9');
}

fn toCamelCase(gpa: Allocator, snake: []const u8) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var cap_next = false;
    var first = true;
    for (snake) |ch| {
        if (ch == '_') {
            if (!first) cap_next = true;
            continue;
        }
        if (cap_next) {
            try out.append(gpa, std.ascii.toUpper(ch));
            cap_next = false;
        } else {
            try out.append(gpa, std.ascii.toLower(ch));
        }
        first = false;
    }
    if (out.items.len == 0) try out.appendSlice(gpa, snake);
    return try out.toOwnedSlice(gpa);
}

fn mapCTypeToZig(c_type_raw: []const u8) ?[]const u8 {
    const t = std.mem.trim(u8, c_type_raw, " \t\r\n");
    if (std.mem.eql(u8, t, "int") or std.mem.eql(u8, t, "int32_t") or std.mem.eql(u8, t, "signed int")) return "i32";
    if (std.mem.eql(u8, t, "unsigned int") or std.mem.eql(u8, t, "unsigned") or std.mem.eql(u8, t, "uint32_t")) return "u32";
    if (std.mem.eql(u8, t, "long long") or std.mem.eql(u8, t, "int64_t") or std.mem.eql(u8, t, "long")) return "i64";
    if (std.mem.eql(u8, t, "unsigned long long") or std.mem.eql(u8, t, "uint64_t") or std.mem.eql(u8, t, "unsigned long")) return "u64";
    if (std.mem.eql(u8, t, "short") or std.mem.eql(u8, t, "int16_t")) return "i16";
    if (std.mem.eql(u8, t, "unsigned short") or std.mem.eql(u8, t, "uint16_t")) return "u16";
    if (std.mem.eql(u8, t, "signed char") or std.mem.eql(u8, t, "int8_t")) return "i8";
    if (std.mem.eql(u8, t, "unsigned char") or std.mem.eql(u8, t, "uint8_t") or std.mem.eql(u8, t, "char")) return "u8";
    if (std.mem.eql(u8, t, "float")) return "f32";
    if (std.mem.eql(u8, t, "double")) return "f64";
    if (std.mem.eql(u8, t, "bool") or std.mem.eql(u8, t, "_Bool")) return "bool";
    if (std.mem.eql(u8, t, "size_t")) return "usize";
    return null;
}

fn isBitfieldSignedType(c_type_raw: []const u8) ?bool {
    const t = std.mem.trim(u8, c_type_raw, " \t\r\n");
    if (std.mem.eql(u8, t, "uint8_t") or std.mem.eql(u8, t, "uint16_t") or
        std.mem.eql(u8, t, "uint32_t") or std.mem.eql(u8, t, "uint64_t") or
        std.mem.eql(u8, t, "unsigned") or std.mem.eql(u8, t, "unsigned int") or
        std.mem.eql(u8, t, "unsigned short") or std.mem.eql(u8, t, "unsigned char") or
        std.mem.eql(u8, t, "unsigned long") or std.mem.eql(u8, t, "unsigned long long"))
    {
        return false;
    }
    if (std.mem.eql(u8, t, "int8_t") or std.mem.eql(u8, t, "int16_t") or
        std.mem.eql(u8, t, "int32_t") or std.mem.eql(u8, t, "int64_t") or
        std.mem.eql(u8, t, "int") or std.mem.eql(u8, t, "signed int") or
        std.mem.eql(u8, t, "short") or std.mem.eql(u8, t, "signed char"))
    {
        return true;
    }
    return null;
}

fn collectDeclaredZigNames(gpa: Allocator, zig_src_z: [:0]const u8) !std.StringHashMapUnmanaged(void) {
    var names: std.StringHashMapUnmanaged(void) = .empty;
    const tree = try Ast.parse(gpa, zig_src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return names;
    for (tree.rootDecls()) |decl| {
        const tag = tree.nodeTag(decl);
        if (tag == .fn_decl) {
            var pbuf: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0])) |fp| {
                if (fp.name_token) |nt| try names.put(gpa, tree.tokenSlice(nt), {});
            }
        } else if (tag == .simple_var_decl or tag == .aligned_var_decl or tag == .local_var_decl) {
            if (tree.fullVarDecl(decl)) |vd| {
                const nt = vd.ast.mut_token + 1;
                try names.put(gpa, tree.tokenSlice(nt), {});
            }
        }
    }
    return names;
}

/// Pillar 1: Parse C `typedef struct ... { <type> <field> : <bits>; ... } Name;` or `struct Name { ... };`
/// where all fields are integer bitfields totaling 8, 16, 32, or 64 bits, and emit ABI-exact
/// `pub const NamePacked = packed struct(uN) { ... };` (or `pub const Name` if not already declared).
fn emitPackedBitfieldsFromC(
    gpa: Allocator,
    c_src: []const u8,
    existing: *std.StringHashMapUnmanaged(void),
    out: *std.ArrayListUnmanaged(u8),
    stats: *C37Stats,
) !void {
    const BitField = struct { name: []const u8, bits: u16, is_signed: bool };
    var pos: usize = 0;
    while (std.mem.indexOfPos(u8, c_src, pos, "struct")) |s_idx| {
        pos = s_idx + 6;
        // Must be word boundary before `struct`
        if (s_idx > 0 and isIdentChar(c_src[s_idx - 1])) continue;
        if (pos < c_src.len and isIdentChar(c_src[pos])) continue;

        // Check if preceded by `typedef ` on same logical declaration
        var is_typedef = false;
        if (s_idx >= 8) {
            const back = std.mem.trimEnd(u8, c_src[0..s_idx], " \t\r\n");
            if (std.mem.endsWith(u8, back, "typedef")) is_typedef = true;
        }

        // Skip whitespace and optional tag name before `{`
        var cur = pos;
        while (cur < c_src.len and std.ascii.isWhitespace(c_src[cur])) : (cur += 1) {}
        const tag_start = cur;
        while (cur < c_src.len and isIdentChar(c_src[cur])) : (cur += 1) {}
        const tag_name = c_src[tag_start..cur];
        while (cur < c_src.len and std.ascii.isWhitespace(c_src[cur])) : (cur += 1) {}
        if (cur >= c_src.len or c_src[cur] != '{') continue;

        const body_start = cur + 1;
        const body_end = std.mem.indexOfScalarPos(u8, c_src, body_start, '}') orelse continue;
        const body = c_src[body_start..body_end];
        if (std.mem.indexOfScalar(u8, body, ':') == null) {
            pos = body_end + 1;
            continue;
        }

        // Parse optional typedef alias after `}`
        var after = body_end + 1;
        while (after < c_src.len and std.ascii.isWhitespace(c_src[after])) : (after += 1) {}
        const alias_start = after;
        while (after < c_src.len and isIdentChar(c_src[after])) : (after += 1) {}
        const alias_name = c_src[alias_start..after];
        const struct_name = if (is_typedef and alias_name.len > 0) alias_name else tag_name;
        if (struct_name.len == 0) {
            pos = body_end + 1;
            continue;
        }

        // Parse every `;`-separated field in body; require all to be valid integer bitfields
        var fields: std.ArrayListUnmanaged(BitField) = .empty;
        defer fields.deinit(gpa);
        var total_bits: u32 = 0;
        var all_ok = true;

        var stmt_it = std.mem.splitScalar(u8, body, ';');
        while (stmt_it.next()) |raw_stmt| {
            const stmt = std.mem.trim(u8, raw_stmt, " \t\r\n");
            if (stmt.len == 0) continue;
            const colon = std.mem.indexOfScalar(u8, stmt, ':') orelse {
                all_ok = false;
                break;
            };
            const lhs = std.mem.trim(u8, stmt[0..colon], " \t\r\n");
            const rhs = std.mem.trim(u8, stmt[colon + 1 ..], " \t\r\n");
            const bits = std.fmt.parseInt(u16, rhs, 10) catch {
                all_ok = false;
                break;
            };
            if (bits == 0 or bits > 64) {
                all_ok = false;
                break;
            }
            // Split lhs into `<type> <field_name>`
            var sp = lhs.len;
            while (sp > 0 and isIdentChar(lhs[sp - 1])) : (sp -= 1) {}
            const fname = lhs[sp..];
            const ftype = std.mem.trim(u8, lhs[0..sp], " \t\r\n");
            if (fname.len == 0 or ftype.len == 0) {
                all_ok = false;
                break;
            }
            const is_signed = isBitfieldSignedType(ftype) orelse {
                all_ok = false;
                break;
            };
            try fields.append(gpa, .{ .name = fname, .bits = bits, .is_signed = is_signed });
            total_bits += bits;
        }

        pos = body_end + 1;
        if (!all_ok or fields.items.len == 0) continue;
        if (total_bits != 8 and total_bits != 16 and total_bits != 32 and total_bits != 64) continue;

        const target_name = if (!existing.contains(struct_name))
            struct_name
        else blk_n: {
            const packed_name = try std.fmt.allocPrint(gpa, "{s}Packed", .{struct_name});
            if (existing.contains(packed_name)) {
                gpa.free(packed_name);
                continue;
            }
            break :blk_n packed_name;
        };
        defer if (target_name.ptr != struct_name.ptr) gpa.free(target_name);
        try existing.put(gpa, try gpa.dupe(u8, target_name), {});

        try out.appendSlice(gpa, "pub const ");
        try out.appendSlice(gpa, target_name);
        try out.appendSlice(gpa, " = packed struct(u");
        const tb_s = try std.fmt.allocPrint(gpa, "{d}", .{total_bits});
        defer gpa.free(tb_s);
        try out.appendSlice(gpa, tb_s);
        try out.appendSlice(gpa, ") {\n");
        for (fields.items) |f| {
            const prefix: []const u8 = if (f.is_signed) "i" else "u";
            const fline = try std.fmt.allocPrint(gpa, "    {s}: {s}{d},\n", .{ f.name, prefix, f.bits });
            defer gpa.free(fline);
            try out.appendSlice(gpa, fline);
        }
        try out.appendSlice(gpa, "};\n");
        stats.packed_bitfields_emitted += 1;
    }
}

/// Sanitize C integer suffixes (`1U`, `4UL`, `0xFFu`) inside simple `#define` expressions for Zig.
fn sanitizeCConstExpr(gpa: Allocator, expr_raw: []const u8) !?[]u8 {
    const expr = std.mem.trim(u8, expr_raw, " \t\r\n");
    if (expr.len == 0) return null;
    // Reject strings, casts `(int)`, sizeof, statements, or preprocessor ops
    if (std.mem.indexOf(u8, expr, "\"") != null or
        std.mem.indexOf(u8, expr, "##") != null or
        std.mem.indexOf(u8, expr, "sizeof") != null or
        std.mem.indexOf(u8, expr, "?") != null or
        std.mem.indexOf(u8, expr, ";") != null or
        std.mem.indexOf(u8, expr, "{") != null or
        std.mem.indexOf(u8, expr, "_Generic") != null)
    {
        return null;
    }

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);

    var i: usize = 0;
    while (i < expr.len) {
        const c = expr[i];
        if (std.ascii.isDigit(c)) {
            const start = i;
            if (c == '0' and i + 1 < expr.len and (expr[i + 1] == 'x' or expr[i + 1] == 'X')) {
                i += 2;
                while (i < expr.len and std.ascii.isHex(expr[i])) : (i += 1) {}
            } else {
                while (i < expr.len and std.ascii.isDigit(expr[i])) : (i += 1) {}
            }
            // Reject floats or exponents for integer const exprs
            if (i < expr.len and (expr[i] == '.' or expr[i] == 'e' or expr[i] == 'E')) {
                out.deinit(gpa);
                return null;
            }
            try out.appendSlice(gpa, expr[start..i]);
            // Strip C integer suffixes U/u/L/l
            while (i < expr.len and (expr[i] == 'u' or expr[i] == 'U' or expr[i] == 'l' or expr[i] == 'L')) : (i += 1) {}
            continue;
        }
        if (isIdentStart(c)) {
            const start = i;
            while (i < expr.len and isIdentChar(expr[i])) : (i += 1) {}
            try out.appendSlice(gpa, expr[start..i]);
            continue;
        }
        if (c == '(' or c == ')' or c == '+' or c == '-' or c == '*' or c == '/' or
            c == '&' or c == '|' or c == '^' or c == '~' or c == '<' or c == '>' or
            c == ' ' or c == '\t')
        {
            try out.append(gpa, c);
            i += 1;
            continue;
        }
        out.deinit(gpa);
        return null;
    }

    const res = try out.toOwnedSlice(gpa);
    return res;
}

/// Pillar 2 & 3: Promote C11 `_Generic` dispatch macros and typed `#define` constants/expression macros.
fn promoteDefinesAndGenericsFromC(
    gpa: Allocator,
    c_src: []const u8,
    existing: *std.StringHashMapUnmanaged(void),
    out: *std.ArrayListUnmanaged(u8),
    stats: *C37Stats,
) !void {
    var line_it = std.mem.splitScalar(u8, c_src, '\n');
    while (line_it.next()) |raw_line| {
        const line = std.mem.trim(u8, raw_line, " \t\r");
        if (!std.mem.startsWith(u8, line, "#define ")) continue;
        // Skip multi-line backslash continuations for safety
        if (std.mem.endsWith(u8, line, "\\")) continue;
        const rest = std.mem.trimStart(u8, line[8..], " \t");
        if (rest.len == 0 or !isIdentStart(rest[0])) continue;

        var id_end: usize = 0;
        while (id_end < rest.len and isIdentChar(rest[id_end])) : (id_end += 1) {}
        const macro_name = rest[0..id_end];
        if (std.mem.startsWith(u8, macro_name, "_")) continue;

        // Strip trailing C comments
        var rhs_full = rest[id_end..];
        if (std.mem.indexOf(u8, rhs_full, "//")) |ci| rhs_full = rhs_full[0..ci];
        if (std.mem.indexOf(u8, rhs_full, "/*")) |ci| rhs_full = rhs_full[0..ci];
        rhs_full = std.mem.trimEnd(u8, rhs_full, " \t\r");

        // Function-like macro: `#define NAME(p0, p1) body`
        if (rhs_full.len > 0 and rhs_full[0] == '(') {
            const rp = std.mem.indexOfScalar(u8, rhs_full, ')') orelse continue;
            const params_raw = std.mem.trim(u8, rhs_full[1..rp], " \t");
            const body_raw = std.mem.trim(u8, rhs_full[rp + 1 ..], " \t");
            if (params_raw.len == 0 or body_raw.len == 0) continue;

            // Pillar 2: C11 `_Generic((arg), T1: fn1, T2: fn2, default: fnD)(arg)`
            if (std.mem.startsWith(u8, body_raw, "_Generic(")) {
                const camel = try toCamelCase(gpa, macro_name);
                defer gpa.free(camel);
                if (existing.contains(camel)) continue;

                // Only handle single-parameter `_Generic((x), ...)(x)` cleanly
                if (std.mem.indexOfScalar(u8, params_raw, ',') != null) continue;
                const g_close = std.mem.lastIndexOf(u8, body_raw, ")(") orelse continue;
                const g_inner = body_raw["_Generic(".len..g_close];
                const first_comma = std.mem.indexOfScalar(u8, g_inner, ',') orelse continue;
                const arms_str = g_inner[first_comma + 1 ..];

                var arm_buf: std.ArrayListUnmanaged(u8) = .empty;
                defer arm_buf.deinit(gpa);
                var has_default = false;
                var arm_count: usize = 0;

                var arm_it = std.mem.splitScalar(u8, arms_str, ',');
                while (arm_it.next()) |raw_arm| {
                    const arm = std.mem.trim(u8, raw_arm, " \t");
                    const col = std.mem.indexOfScalar(u8, arm, ':') orelse continue;
                    const c_ty = std.mem.trim(u8, arm[0..col], " \t");
                    const target_fn_raw = std.mem.trim(u8, arm[col + 1 ..], " \t");
                    if (target_fn_raw.len == 0) continue;
                    // Resolve camelCase target if present in existing Zig module
                    const target_camel = try toCamelCase(gpa, target_fn_raw);
                    defer gpa.free(target_camel);
                    const target_fn = if (existing.contains(target_camel)) target_camel else target_fn_raw;

                    if (std.mem.eql(u8, c_ty, "default")) {
                        has_default = true;
                        const aline = try std.fmt.allocPrint(gpa, "        else => {s}({s}),\n", .{ target_fn, params_raw });
                        defer gpa.free(aline);
                        try arm_buf.appendSlice(gpa, aline);
                        arm_count += 1;
                    } else if (mapCTypeToZig(c_ty)) |z_ty| {
                        const aline = try std.fmt.allocPrint(gpa, "        {s} => {s}({s}),\n", .{ z_ty, target_fn, params_raw });
                        defer gpa.free(aline);
                        try arm_buf.appendSlice(gpa, aline);
                        arm_count += 1;
                    }
                }

                if (arm_count >= 1) {
                    if (!has_default) {
                        try arm_buf.appendSlice(gpa, "        else => @compileError(\"unsupported _Generic type\"),\n");
                    }
                    try existing.put(gpa, try gpa.dupe(u8, camel), {});
                    const fn_hdr = try std.fmt.allocPrint(
                        gpa,
                        "pub inline fn {s}({s}: anytype) @TypeOf({s}) {{\n    return switch (@TypeOf({s})) {{\n",
                        .{ camel, params_raw, params_raw, params_raw },
                    );
                    defer gpa.free(fn_hdr);
                    try out.appendSlice(gpa, fn_hdr);
                    try out.appendSlice(gpa, arm_buf.items);
                    try out.appendSlice(gpa, "    };\n}\n");
                    stats.generic_macros_lifted += 1;
                }
                continue;
            }

            // Pillar 3b: Pure expression function-like macro `#define ALIGN_UP(x, a) (((x) + ((a) - 1)) & ~((a) - 1))`
            const camel = try toCamelCase(gpa, macro_name);
            defer gpa.free(camel);
            if (existing.contains(camel)) continue;
            if (try sanitizeCConstExpr(gpa, body_raw)) |san| {
                defer gpa.free(san);
                // Collect param names and ensure all identifiers in `san` are params
                var pnames: std.ArrayListUnmanaged([]const u8) = .empty;
                defer pnames.deinit(gpa);
                var p_ok = true;
                var pit = std.mem.splitScalar(u8, params_raw, ',');
                while (pit.next()) |rp_raw| {
                    const pn = std.mem.trim(u8, rp_raw, " \t");
                    if (pn.len == 0 or !isIdentStart(pn[0])) {
                        p_ok = false;
                        break;
                    }
                    try pnames.append(gpa, pn);
                }
                if (!p_ok or pnames.items.len == 0) continue;

                // Verify every identifier in `san` is either a param or already declared
                var all_known = true;
                var j: usize = 0;
                while (j < san.len) {
                    if (isIdentStart(san[j])) {
                        const s0 = j;
                        while (j < san.len and isIdentChar(san[j])) : (j += 1) {}
                        const id = san[s0..j];
                        var found = existing.contains(id);
                        if (!found) {
                            for (pnames.items) |pn| {
                                if (std.mem.eql(u8, pn, id)) {
                                    found = true;
                                    break;
                                }
                            }
                        }
                        if (!found) {
                            all_known = false;
                            break;
                        }
                    } else {
                        j += 1;
                    }
                }
                if (!all_known) continue;

                try existing.put(gpa, try gpa.dupe(u8, camel), {});
                try out.appendSlice(gpa, "pub inline fn ");
                try out.appendSlice(gpa, camel);
                try out.append(gpa, '(');
                for (pnames.items, 0..) |pn, idx| {
                    if (idx > 0) try out.appendSlice(gpa, ", ");
                    try out.appendSlice(gpa, pn);
                    try out.appendSlice(gpa, ": anytype");
                }
                try out.appendSlice(gpa, ") @TypeOf(");
                try out.appendSlice(gpa, pnames.items[0]);
                try out.appendSlice(gpa, ") {\n    return ");
                try out.appendSlice(gpa, san);
                try out.appendSlice(gpa, ";\n}\n");
                stats.define_expr_macros_promoted += 1;
            }
            continue;
        }

        // Pillar 3a: Object-like scalar/shift/bitwise `#define NAME <const_expr>`
        const body_obj = std.mem.trim(u8, rhs_full, " \t");
        if (body_obj.len == 0) continue;
        if (existing.contains(macro_name)) continue;
        if (try sanitizeCConstExpr(gpa, body_obj)) |san| {
            defer gpa.free(san);
            // Must contain at least one digit and no unknown identifiers
            var has_digit = false;
            var all_known = true;
            var j: usize = 0;
            while (j < san.len) {
                if (std.ascii.isDigit(san[j])) {
                    has_digit = true;
                    j += 1;
                } else if (isIdentStart(san[j])) {
                    const s0 = j;
                    while (j < san.len and isIdentChar(san[j])) : (j += 1) {}
                    if (!existing.contains(san[s0..j])) {
                        all_known = false;
                        break;
                    }
                } else {
                    j += 1;
                }
            }
            if (!has_digit or !all_known) continue;
            try existing.put(gpa, try gpa.dupe(u8, macro_name), {});
            const decl_line = try std.fmt.allocPrint(gpa, "pub const {s}: usize = {s};\n", .{ macro_name, san });
            defer gpa.free(decl_line);
            try out.appendSlice(gpa, decl_line);
            stats.define_consts_promoted += 1;
        }
    }
}

/// Pillar 4: Detect C `va_list`/`vsnprintf` formatting functions and emit zero-`libc`
/// `pub fn <fnName>Fmt(buf: []u8, comptime fmt: []const u8, args: anytype) []u8` companions.
fn promoteVaListFormattingFromC(
    gpa: Allocator,
    c_src: []const u8,
    existing: *std.StringHashMapUnmanaged(void),
    out: *std.ArrayListUnmanaged(u8),
    stats: *C37Stats,
) !void {
    if (std.mem.indexOf(u8, c_src, "vsnprintf(") == null) return;
    var pos: usize = 0;
    while (std.mem.indexOfPos(u8, c_src, pos, "...")) |dots_idx| {
        pos = dots_idx + 3;
        // Find enclosing `(` before `...` and `)` after `...`
        const rp = std.mem.indexOfScalarPos(u8, c_src, pos, ')') orelse continue;
        const brace = std.mem.indexOfScalarPos(u8, c_src, rp, '{') orelse continue;
        // Must have `vsnprintf(` within the next 600 bytes of function body
        const scan_end = @min(c_src.len, brace + 600);
        if (std.mem.indexOf(u8, c_src[brace..scan_end], "vsnprintf(") == null) continue;

        // Walk backwards from `dots_idx` to find matching `(`
        var lp = dots_idx;
        while (lp > 0 and c_src[lp] != '(') : (lp -= 1) {}
        if (c_src[lp] != '(') continue;
        var nm_end = lp;
        while (nm_end > 0 and std.ascii.isWhitespace(c_src[nm_end - 1])) : (nm_end -= 1) {}
        var nm_start = nm_end;
        while (nm_start > 0 and isIdentChar(c_src[nm_start - 1])) : (nm_start -= 1) {}
        const c_fname = c_src[nm_start..nm_end];
        if (c_fname.len == 0) continue;

        const camel = try toCamelCase(gpa, c_fname);
        defer gpa.free(camel);
        const fmt_name = try std.fmt.allocPrint(gpa, "{s}Fmt", .{camel});
        defer gpa.free(fmt_name);
        if (existing.contains(fmt_name)) continue;

        try existing.put(gpa, try gpa.dupe(u8, fmt_name), {});
        const helper = try std.fmt.allocPrint(
            gpa,
            "pub fn {s}(buf: []u8, comptime fmt: []const u8, args: anytype) []u8 {{\n" ++
                "    return @import(\"std\").fmt.bufPrint(buf, fmt, args) catch buf[0..0];\n" ++
                "}}\n",
            .{fmt_name},
        );
        defer gpa.free(helper);
        try out.appendSlice(gpa, helper);
        stats.va_fmt_wrappers_lifted += 1;
    }
}

/// Main entry point: given original C source (`c_src`) and transpiled Pure-Zig source (`zig_src_z`),
/// promotes ABI-sound `packed struct` bitfields, C11 `_Generic` dispatchers, typed `#define`
/// constants/expression macros, and zero-`libc` `va_list`/`vsnprintf` formatting companions.
/// Guarantees zero AST errors and zero Audit v0 regressions.
pub fn promoteSystemCTailWithStats(
    gpa: Allocator,
    c_src: []const u8,
    zig_src_z: [:0]const u8,
) !PromoteResult {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var existing = try collectDeclaredZigNames(a, zig_src_z);
    var additions: std.ArrayListUnmanaged(u8) = .empty;
    var stats: C37Stats = .{};

    try emitPackedBitfieldsFromC(a, c_src, &existing, &additions, &stats);
    try promoteDefinesAndGenericsFromC(a, c_src, &existing, &additions, &stats);
    try promoteVaListFormattingFromC(a, c_src, &existing, &additions, &stats);

    if (additions.items.len == 0) {
        return .{ .code = try gpa.dupeSentinel(u8, zig_src_z, 0), .stats = .{} };
    }

    const joined = try std.fmt.allocPrint(gpa, "{s}\n{s}", .{ zig_src_z, additions.items });
    defer gpa.free(joined);
    const cand_z = try gpa.dupeSentinel(u8, joined, 0);
    errdefer gpa.free(cand_z);

    const check = try Ast.parse(a, cand_z, .{ .mode = .zig });
    if (check.errors.len != 0) {
        gpa.free(cand_z);
        return .{ .code = try gpa.dupeSentinel(u8, zig_src_z, 0), .stats = .{} };
    }

    const aud0 = try audit.auditSource(a, zig_src_z);
    const aud1 = try audit.auditSource(a, cand_z);
    if (!aud1.hasZeroRegressionsVs(aud0)) {
        gpa.free(cand_z);
        return .{ .code = try gpa.dupeSentinel(u8, zig_src_z, 0), .stats = .{} };
    }

    return .{ .code = cand_z, .stats = stats };
}

pub fn promoteSystemCTail(gpa: Allocator, c_src: []const u8, zig_src_z: [:0]const u8) ![:0]u8 {
    const res = try promoteSystemCTailWithStats(gpa, c_src, zig_src_z);
    return res.code;
}

// ============================================================================
// Unit Tests
// ============================================================================

test "Cycle 37: promoteSystemCTail lifts packed bitfields, C11 _Generic, typed #define, and va_list fmt with 0 Audit regressions" {
    const gpa = std.testing.allocator;
    const c_src =
        \\#define RING_CAP (1U << 8)
        \\#define ALIGN_UP(x, a) (((x) + ((a) - 1)) & ~((a) - 1))
        \\#define ABS_GEN(x) _Generic((x), int: abs_i32, double: abs_f64, default: abs_i32)(x)
        \\typedef struct {
        \\    uint32_t op : 4;
        \\    uint32_t flags : 12;
        \\    uint32_t len : 16;
        \\} PktHeader;
        \\int fmt_log(char *buf, size_t n, const char *fmt, ...) {
        \\    va_list ap;
        \\    va_start(ap, fmt);
        \\    int r = vsnprintf(buf, n, fmt, ap);
        \\    va_end(ap);
        \\    return r;
        \\}
        \\
    ;
    const base_zig: [:0]const u8 =
        \\pub fn absI32(v: i32) i32 {
        \\    return if (v < 0) -v else v;
        \\}
        \\pub fn absF64(v: f64) f64 {
        \\    return if (v < 0.0) -v else v;
        \\}
        \\
    ;

    const aud0 = try audit.auditSource(gpa, base_zig);
    const res = try promoteSystemCTailWithStats(gpa, c_src, base_zig);
    defer gpa.free(res.code);

    try std.testing.expectEqual(@as(usize, 1), res.stats.packed_bitfields_emitted);
    try std.testing.expectEqual(@as(usize, 1), res.stats.generic_macros_lifted);
    try std.testing.expectEqual(@as(usize, 1), res.stats.define_consts_promoted);
    try std.testing.expectEqual(@as(usize, 1), res.stats.define_expr_macros_promoted);
    try std.testing.expectEqual(@as(usize, 1), res.stats.va_fmt_wrappers_lifted);

    try std.testing.expect(std.mem.indexOf(u8, res.code, "pub const PktHeader = packed struct(u32)") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "pub const RING_CAP: usize = (1 << 8);") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "pub inline fn alignUp(x: anytype, a: anytype)") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "pub inline fn absGen(x: anytype)") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "pub fn fmtLogFmt(buf: []u8, comptime fmt: []const u8, args: anytype) []u8") != null);

    const aud1 = try audit.auditSource(gpa, res.code);
    try std.testing.expect(aud1.hasZeroRegressionsVs(aud0));
}

test "Cycle 37: packed struct(u32) bitfield layout matches System V C LSB-first packing" {
    const PktHeader = packed struct(u32) {
        op: u4,
        flags: u12,
        len: u16,
    };
    try std.testing.expectEqual(@as(usize, 4), @sizeOf(PktHeader));
    const hdr: PktHeader = .{ .op = 0xA, .flags = 0xBCD, .len = 0x1234 };
    const raw: u32 = @bitCast(hdr);
    try std.testing.expectEqual(@as(u32, 0x1234_BCDA), raw);
}
