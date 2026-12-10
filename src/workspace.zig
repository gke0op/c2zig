//! Pass: Whole-Workspace `compile_commands.json` Linker & Structural Type Canonicalizer (`workspace.zig`)
//!
//! Capabilities:
//!   1. Parses CMake/Bear/Ninja `compile_commands.json` (`arguments` array or shell-quoted `command` string),
//!      resolving relative `.c`, `-I`, and `-isystem` paths against `directory` and extracting `-D` / `-U` flags.
//!   2. Orchestrates per-TU `c2zig` transpilation (`--pure-zig-abi` + `*_c_abi.zig` shims or Track-1 C-ABI).
//!   3. Deduplicates shared C header types (`struct`, `union`, `enum`, `opaque`, `error`, `C2zCStruct`, `C2zCUnion`,
//!      and typedef aliases) across 2+ translation units via whitespace-invariant AST token SHA-256 hashing into
//!      `shared_types.zig`, while keeping conflicting file-private structs/types strictly TU-local.
//!   4. Resolves cross-TU `c2zExtSym`, `extern fn`, `c2zExtVar`, and `extern var` symbols defined in sibling TUs
//!      into zero-`extern`, zero-`callconv(.c)` `@import("<owner>.zig")` bindings via comptime-reflective `c2zWsCall`
//!      (automatically bridging shared types, pointer promotions, `(ptr, len) -> []T` slice upgrades, and `CError!void`
//!      returns while preserving file-private `static` functions and genuine external `libc` symbols).
//!   5. Emits `shared_types.zig`, linked `<tu>.zig` modules, `root.zig`, `c_abi_bundle.zig`, `build.zig`, and
//!      `WORKSPACE_MANIFEST.json`.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("audit.zig");
const sota = @import("passes/sota_engine.zig");
const p30_passes = @import("passes/pointer_lift.zig");

pub const P33_REV: u32 = 33;

pub const SingleTuTranspileFn = *const fn (
    gpa: Allocator,
    io: std.Io,
    ctx: ?*anyopaque,
    args: []const []const u8,
) anyerror!void;

fn noteBestEffortErr(res: anytype) void {
    if (res) |_| {} else |err| {
        std.debug.assert(@errorName(err).len > 0);
    }
}

fn sha256Hex(bytes: []const u8) [64]u8 {
    var digest: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
    return std.fmt.bytesToHex(digest, .lower);
}

fn astNodeByteStart(tree: *const Ast, node: Ast.Node.Index) usize {
    return tree.tokenStart(tree.firstToken(node));
}

fn astNodeByteEnd(tree: *const Ast, node: Ast.Node.Index) usize {
    const lt = tree.lastToken(node);
    return tree.tokenStart(lt) + tree.tokenSlice(lt).len;
}

fn stmtEndWithSemicolon(tree: *const Ast, node: Ast.Node.Index) usize {
    const lt = tree.lastToken(node);
    const tags = tree.tokens.items(.tag);
    if (lt + 1 < tree.tokens.len and tags[lt + 1] == .semicolon) {
        return tree.tokenStart(lt + 1) + 1;
    }
    return tree.tokenStart(lt) + tree.tokenSlice(lt).len;
}

fn unwrapAstParens(tree: *const Ast, start_n: Ast.Node.Index) Ast.Node.Index {
    var cur = start_n;
    while (tree.nodeTag(cur) == .grouped_expression) {
        cur = tree.nodeData(cur).node_and_token[0];
    }
    return cur;
}

fn renderEdits(gpa: Allocator, a: Allocator, src_z: [:0]const u8, edits: []const sota.SpanEdit) !?[:0]u8 {
    if (edits.len == 0) return null;
    const sorted = try a.dupe(sota.SpanEdit, edits);
    std.mem.sort(sota.SpanEdit, sorted, {}, struct {
        fn less(_: void, lhs: sota.SpanEdit, rhs: sota.SpanEdit) bool {
            if (lhs.start != rhs.start) return lhs.start < rhs.start;
            return lhs.end < rhs.end;
        }
    }.less);
    var out: std.ArrayListUnmanaged(u8) = .empty;
    var cursor: usize = 0;
    for (sorted) |ed| {
        if (ed.start < cursor or ed.end < ed.start or ed.end > src_z.len) continue;
        try out.appendSlice(a, src_z[cursor..ed.start]);
        try out.appendSlice(a, ed.replacement);
        cursor = ed.end;
    }
    try out.appendSlice(a, src_z[cursor..]);
    const cand = try gpa.dupeSentinel(u8, out.items, 0);
    var chk = try Ast.parse(a, cand, .{ .mode = .zig });
    defer chk.deinit(a);
    if (chk.errors.len != 0) {
        gpa.free(cand);
        return null;
    }
    return cand;
}

pub const CompileCommandUnit = struct {
    directory: []u8,
    c_file: []u8,
    module_stem: []u8,
    include_dirs: [][]u8,
    isystem_dirs: [][]u8,
    defines: [][]u8,
    undefs: [][]u8,

    pub fn deinit(self: *CompileCommandUnit, gpa: Allocator) void {
        gpa.free(self.directory);
        gpa.free(self.c_file);
        gpa.free(self.module_stem);
        for (self.include_dirs) |s| gpa.free(s);
        gpa.free(self.include_dirs);
        for (self.isystem_dirs) |s| gpa.free(s);
        gpa.free(self.isystem_dirs);
        for (self.defines) |s| gpa.free(s);
        gpa.free(self.defines);
        for (self.undefs) |s| gpa.free(s);
        gpa.free(self.undefs);
    }
};

pub fn freeCompileCommandUnits(gpa: Allocator, units: []CompileCommandUnit) void {
    for (units) |*u| u.deinit(gpa);
    gpa.free(units);
}

pub fn tokenizeShellCommand(gpa: Allocator, cmd: []const u8) ![][]u8 {
    var tokens: std.ArrayListUnmanaged([]u8) = .empty;
    errdefer {
        for (tokens.items) |t| gpa.free(t);
        tokens.deinit(gpa);
    }
    var cur: std.ArrayListUnmanaged(u8) = .empty;
    defer cur.deinit(gpa);

    var i: usize = 0;
    var in_single = false;
    var in_double = false;
    var has_tok = false;

    while (i < cmd.len) : (i += 1) {
        const ch = cmd[i];
        if (in_single) {
            if (ch == '\'') {
                in_single = false;
            } else {
                try cur.append(gpa, ch);
            }
            continue;
        }
        if (in_double) {
            if (ch == '"') {
                in_double = false;
            } else if (ch == '\\' and i + 1 < cmd.len) {
                i += 1;
                try cur.append(gpa, cmd[i]);
            } else {
                try cur.append(gpa, ch);
            }
            continue;
        }
        switch (ch) {
            ' ', '\t', '\r', '\n' => {
                if (has_tok) {
                    try tokens.append(gpa, try gpa.dupe(u8, cur.items));
                    cur.clearRetainingCapacity();
                    has_tok = false;
                }
            },
            '\'' => {
                in_single = true;
                has_tok = true;
            },
            '"' => {
                in_double = true;
                has_tok = true;
            },
            '\\' => {
                has_tok = true;
                if (i + 1 < cmd.len) {
                    i += 1;
                    try cur.append(gpa, cmd[i]);
                }
            },
            else => {
                has_tok = true;
                try cur.append(gpa, ch);
            },
        }
    }
    if (has_tok) {
        try tokens.append(gpa, try gpa.dupe(u8, cur.items));
    }
    return tokens.toOwnedSlice(gpa);
}

fn resolvePathAgainstDir(gpa: Allocator, base_dir: []const u8, rel_or_abs: []const u8) ![]u8 {
    if (rel_or_abs.len == 0) return gpa.dupe(u8, base_dir);
    if (rel_or_abs[0] == '/') {
        return std.fs.path.resolve(gpa, &.{rel_or_abs});
    }
    if (base_dir.len == 0) {
        return std.fs.path.resolve(gpa, &.{rel_or_abs});
    }
    return std.fs.path.resolve(gpa, &.{ base_dir, rel_or_abs });
}

fn sanitizeIdentStem(gpa: Allocator, raw: []const u8) ![]u8 {
    var buf: std.ArrayListUnmanaged(u8) = .empty;
    defer buf.deinit(gpa);
    for (raw) |ch| {
        if (std.ascii.isAlphanumeric(ch) or ch == '_') {
            try buf.append(gpa, ch);
        } else {
            try buf.append(gpa, '_');
        }
    }
    if (buf.items.len == 0 or std.ascii.isDigit(buf.items[0])) {
        try buf.insertSlice(gpa, 0, "tu_");
    }
    const reserved = [_][]const u8{
        "root",
        "shared_types",
        "c_abi_bundle",
        "build",
        "std",
        "builtin",
        "test",
        "type",
        "struct",
        "union",
        "enum",
    };
    for (reserved) |r| {
        if (std.mem.eql(u8, buf.items, r)) {
            try buf.appendSlice(gpa, "_tu");
            break;
        }
    }
    return gpa.dupe(u8, buf.items);
}

fn appendUniqueStr(gpa: Allocator, list: *std.ArrayListUnmanaged([]u8), candidate: []u8) !void {
    for (list.items) |ex| {
        if (std.mem.eql(u8, ex, candidate)) {
            gpa.free(candidate);
            return;
        }
    }
    try list.append(gpa, candidate);
}

pub fn parseCompileCommands(gpa: Allocator, json_bytes: []const u8) ![]CompileCommandUnit {
    var parsed = try std.json.parseFromSlice(std.json.Value, gpa, json_bytes, .{});
    defer parsed.deinit();

    if (parsed.value != .array) return error.InvalidCompileCommandsRoot;

    var units: std.ArrayListUnmanaged(CompileCommandUnit) = .empty;
    errdefer {
        for (units.items) |*u| u.deinit(gpa);
        units.deinit(gpa);
    }

    var seen_files: std.StringHashMapUnmanaged(void) = .empty;
    defer seen_files.deinit(gpa);

    for (parsed.value.array.items) |entry_val| {
        if (entry_val != .object) continue;
        const obj = entry_val.object;
        const dir_v = obj.get("directory") orelse continue;
        const file_v = obj.get("file") orelse continue;
        if (dir_v != .string or file_v != .string) continue;

        const dir_s = dir_v.string;
        const file_s = file_v.string;
        if (!std.mem.endsWith(u8, file_s, ".c")) continue;

        const resolved_c = try resolvePathAgainstDir(gpa, dir_s, file_s);
        if (seen_files.contains(resolved_c)) {
            gpa.free(resolved_c);
            continue;
        }

        var owned_argv: ?[][]u8 = null;
        defer if (owned_argv) |oa| {
            for (oa) |tok| gpa.free(tok);
            gpa.free(oa);
        };

        var raw_args: std.ArrayListUnmanaged([]const u8) = .empty;
        defer raw_args.deinit(gpa);

        if (obj.get("arguments")) |args_v| {
            if (args_v == .array) {
                for (args_v.array.items) |av| {
                    if (av == .string) try raw_args.append(gpa, av.string);
                }
            }
        } else if (obj.get("command")) |cmd_v| {
            if (cmd_v == .string) {
                const toks = try tokenizeShellCommand(gpa, cmd_v.string);
                owned_argv = toks;
                for (toks) |tk| try raw_args.append(gpa, tk);
            }
        }

        var is_preproc_only = false;
        for (raw_args.items) |a_tok| {
            if (std.mem.eql(u8, a_tok, "-E") or std.mem.eql(u8, a_tok, "-M") or std.mem.eql(u8, a_tok, "-MM")) {
                is_preproc_only = true;
                break;
            }
        }
        if (is_preproc_only) {
            gpa.free(resolved_c);
            continue;
        }

        var inc_dirs: std.ArrayListUnmanaged([]u8) = .empty;
        errdefer {
            for (inc_dirs.items) |s| gpa.free(s);
            inc_dirs.deinit(gpa);
        }
        var isys_dirs: std.ArrayListUnmanaged([]u8) = .empty;
        errdefer {
            for (isys_dirs.items) |s| gpa.free(s);
            isys_dirs.deinit(gpa);
        }
        var defs: std.ArrayListUnmanaged([]u8) = .empty;
        errdefer {
            for (defs.items) |s| gpa.free(s);
            defs.deinit(gpa);
        }
        var undefs: std.ArrayListUnmanaged([]u8) = .empty;
        errdefer {
            for (undefs.items) |s| gpa.free(s);
            undefs.deinit(gpa);
        }

        var ai: usize = 0;
        while (ai < raw_args.items.len) : (ai += 1) {
            const arg = raw_args.items[ai];
            const nxt = if (ai + 1 < raw_args.items.len) raw_args.items[ai + 1] else "";
            if (std.mem.eql(u8, arg, "-I") or std.mem.eql(u8, arg, "--include-directory")) {
                if (nxt.len > 0) {
                    try appendUniqueStr(gpa, &inc_dirs, try resolvePathAgainstDir(gpa, dir_s, nxt));
                    ai += 1;
                }
            } else if (arg.len > 2 and std.mem.startsWith(u8, arg, "-I")) {
                try appendUniqueStr(gpa, &inc_dirs, try resolvePathAgainstDir(gpa, dir_s, arg[2..]));
            } else if (std.mem.startsWith(u8, arg, "--include-directory=")) {
                const sub = arg["--include-directory=".len..];
                if (sub.len > 0) try appendUniqueStr(gpa, &inc_dirs, try resolvePathAgainstDir(gpa, dir_s, sub));
            } else if (std.mem.eql(u8, arg, "-isystem")) {
                if (nxt.len > 0) {
                    try appendUniqueStr(gpa, &isys_dirs, try resolvePathAgainstDir(gpa, dir_s, nxt));
                    ai += 1;
                }
            } else if (arg.len > 8 and std.mem.startsWith(u8, arg, "-isystem")) {
                try appendUniqueStr(gpa, &isys_dirs, try resolvePathAgainstDir(gpa, dir_s, arg[8..]));
            } else if (std.mem.eql(u8, arg, "-D")) {
                if (nxt.len > 0) {
                    try appendUniqueStr(gpa, &defs, try gpa.dupe(u8, nxt));
                    ai += 1;
                }
            } else if (arg.len > 2 and std.mem.startsWith(u8, arg, "-D")) {
                try appendUniqueStr(gpa, &defs, try gpa.dupe(u8, arg[2..]));
            } else if (std.mem.eql(u8, arg, "-U")) {
                if (nxt.len > 0) {
                    try appendUniqueStr(gpa, &undefs, try gpa.dupe(u8, nxt));
                    ai += 1;
                }
            } else if (arg.len > 2 and std.mem.startsWith(u8, arg, "-U")) {
                try appendUniqueStr(gpa, &undefs, try gpa.dupe(u8, arg[2..]));
            }
        }

        const base_stem = try sanitizeIdentStem(gpa, std.fs.path.stem(resolved_c));
        const dup_dir = try resolvePathAgainstDir(gpa, ".", dir_s);

        try units.append(gpa, .{
            .directory = dup_dir,
            .c_file = resolved_c,
            .module_stem = base_stem,
            .include_dirs = try inc_dirs.toOwnedSlice(gpa),
            .isystem_dirs = try isys_dirs.toOwnedSlice(gpa),
            .defines = try defs.toOwnedSlice(gpa),
            .undefs = try undefs.toOwnedSlice(gpa),
        });
        try seen_files.put(gpa, resolved_c, {});
    }

    // Disambiguate colliding module stems (`enc/util.c` + `dec/util.c` -> `enc__util` + `dec__util`)
    var stem_counts: std.StringHashMapUnmanaged(usize) = .empty;
    defer stem_counts.deinit(gpa);
    for (units.items) |u| {
        try stem_counts.put(gpa, u.module_stem, (stem_counts.get(u.module_stem) orelse 0) + 1);
    }
    const has_dup_stem = try gpa.alloc(bool, units.items.len);
    defer gpa.free(has_dup_stem);
    for (units.items, 0..) |u, idx| {
        has_dup_stem[idx] = (stem_counts.get(u.module_stem) orelse 1) > 1;
    }

    var used_stems: std.StringHashMapUnmanaged(void) = .empty;
    defer used_stems.deinit(gpa);

    for (units.items, 0..) |*u, idx| {
        if (has_dup_stem[idx]) {
            const pdir = if (std.fs.path.dirname(u.c_file)) |dn| std.fs.path.basename(dn) else "dir";
            const pstem = try sanitizeIdentStem(gpa, pdir);
            defer gpa.free(pstem);
            var cand = try std.fmt.allocPrint(gpa, "{s}__{s}", .{ pstem, u.module_stem });
            if (used_stems.contains(cand)) {
                const alt = try std.fmt.allocPrint(gpa, "{s}_{d}", .{ cand, idx });
                gpa.free(cand);
                cand = alt;
            }
            gpa.free(u.module_stem);
            u.module_stem = cand;
        }
        try used_stems.put(gpa, u.module_stem, {});
    }

    return units.toOwnedSlice(gpa);
}

fn isZigPrimOrBuiltinIdent(s: []const u8) bool {
    const prims = [_][]const u8{
        "u1",          "u2",         "u3",          "u4",        "u5",           "u6",         "u7",        "u8",
        "u16",         "u24",        "u32",         "u48",       "u64",          "u128",       "usize",     "i1",
        "i2",          "i3",         "i4",          "i5",        "i6",           "i7",         "i8",        "i16",
        "i24",         "i32",        "i48",         "i64",       "i128",         "isize",      "f16",       "f32",
        "f64",         "f80",        "f128",        "bool",      "void",         "anyopaque",  "noreturn",  "type",
        "anyerror",    "c_char",     "c_short",     "c_ushort",  "c_int",        "c_uint",     "c_long",    "c_ulong",
        "c_longlong",  "c_ulonglong","c_longdouble","null",      "undefined",    "true",       "false",     "comptime_int",
        "comptime_float",
    };
    for (prims) |p| {
        if (std.mem.eql(u8, s, p)) return true;
    }
    return false;
}

fn isAllowedSharedHelperIdent(s: []const u8) bool {
    const helpers = [_][]const u8{
        "C2zCStruct",
        "C2zCUnion",
        "C2zCPtr",
        "C2zCPtrConst",
        "C2zCFn",
        "C2zCFnPtr",
        "C2zCFnBody",
        "c2z_c_cc",
        "c2z_ext_layout",
        "c2z_c_attrs",
        "c2zAs",
        "c2zZeroes",
    };
    for (helpers) |h| {
        if (std.mem.eql(u8, s, h)) return true;
    }
    return false;
}

fn isInternalCompilerDeclName(name: []const u8) bool {
    if (std.mem.startsWith(u8, name, "c2z") or std.mem.startsWith(u8, name, "C2z") or std.mem.startsWith(u8, name, "CAbi_")) {
        return true;
    }
    if (std.mem.startsWith(u8, name, "__c2z")) return true;
    return false;
}

fn containerHasNoStatefulDecls(tree: *const Ast, cont_node: Ast.Node.Index) bool {
    var cdb: [2]Ast.Node.Index = undefined;
    const cd = tree.fullContainerDecl(&cdb, cont_node) orelse return false;
    for (cd.ast.members) |m| {
        if (tree.nodeTag(m) == .fn_decl) return false;
        if (tree.fullVarDecl(m)) |_| return false;
        if (tree.fullContainerField(m)) |cf| {
            if (cf.ast.type_expr.unwrap()) |fte| {
                const ufte = unwrapAstParens(tree, fte);
                var sub_b: [2]Ast.Node.Index = undefined;
                if (tree.fullContainerDecl(&sub_b, ufte) != null) {
                    if (!containerHasNoStatefulDecls(tree, ufte)) return false;
                }
            }
        }
    }
    return true;
}

fn isCanonicalizableTypeRhs(
    tree: *const Ast,
    raw_init: Ast.Node.Index,
    known_tu_types: *const std.StringHashMapUnmanaged(void),
) bool {
    const n = unwrapAstParens(tree, raw_init);
    switch (tree.nodeTag(n)) {
        .container_decl,
        .container_decl_trailing,
        .container_decl_two,
        .container_decl_two_trailing,
        .container_decl_arg,
        .container_decl_arg_trailing,
        => return containerHasNoStatefulDecls(tree, n),
        .error_set_decl => return true,
        .ptr_type_aligned,
        .ptr_type_sentinel,
        .ptr_type,
        .ptr_type_bit_range,
        .array_type,
        .array_type_sentinel,
        .optional_type,
        .error_union,
        .fn_proto_simple,
        .fn_proto_multi,
        .fn_proto_one,
        .fn_proto,
        => return true,
        .call, .call_comma, .call_one, .call_one_comma => {
            var cb: [1]Ast.Node.Index = undefined;
            const fc = tree.fullCall(&cb, n) orelse return false;
            const fn_n = unwrapAstParens(tree, fc.ast.fn_expr);
            if (tree.nodeTag(fn_n) != .identifier) return false;
            const fn_s = tree.getNodeSource(fn_n);
            if (std.mem.eql(u8, fn_s, "C2zCStruct") or std.mem.eql(u8, fn_s, "C2zCUnion")) {
                if (fc.ast.params.len != 1) return false;
                return containerHasNoStatefulDecls(tree, unwrapAstParens(tree, fc.ast.params[0]));
            }
            return std.mem.eql(u8, fn_s, "C2zCPtr") or
                std.mem.eql(u8, fn_s, "C2zCPtrConst") or
                std.mem.eql(u8, fn_s, "C2zCFn") or
                std.mem.eql(u8, fn_s, "C2zCFnPtr") or
                std.mem.eql(u8, fn_s, "C2zCFnBody");
        },
        .identifier => {
            const id_s = tree.getNodeSource(n);
            return isZigPrimOrBuiltinIdent(id_s) or known_tu_types.contains(id_s);
        },
        else => return false,
    }
}

fn extractTypeHashAndCLayout(tree: *const Ast, raw_node: Ast.Node.Index) struct { digest: [32]u8, is_c_layout: bool } {
    const n = unwrapAstParens(tree, raw_node);
    var inner_n = n;
    var is_c = false;
    switch (tree.nodeTag(n)) {
        .call, .call_comma, .call_one, .call_one_comma => {
            var cb: [1]Ast.Node.Index = undefined;
            if (tree.fullCall(&cb, n)) |fc| {
                const fn_n = unwrapAstParens(tree, fc.ast.fn_expr);
                if (tree.nodeTag(fn_n) == .identifier) {
                    const fn_s = tree.getNodeSource(fn_n);
                    if ((std.mem.eql(u8, fn_s, "C2zCStruct") or std.mem.eql(u8, fn_s, "C2zCUnion")) and fc.ast.params.len == 1) {
                        inner_n = unwrapAstParens(tree, fc.ast.params[0]);
                        is_c = true;
                    }
                }
            }
        },
        else => {},
    }
    var ft = tree.firstToken(inner_n);
    const lt = tree.lastToken(inner_n);
    var cdb: [2]Ast.Node.Index = undefined;
    if (tree.fullContainerDecl(&cdb, inner_n)) |cd| {
        const mtk = cd.ast.main_token;
        const tags = tree.tokens.items(.tag);
        if (mtk > 0 and tags[mtk - 1] == .keyword_extern) {
            is_c = true;
            ft = mtk;
        }
    }
    var hasher = std.crypto.hash.sha2.Sha256.init(.{});
    var tk = ft;
    while (tk <= lt) : (tk += 1) {
        hasher.update(tree.tokenSlice(tk));
        hasher.update(" ");
    }
    var out: [32]u8 = undefined;
    hasher.final(&out);
    return .{ .digest = out, .is_c_layout = is_c };
}

pub const SHARED_TYPES_LINKER_PREAMBLE =
    \\inline fn c2zWsRawPtrCast(comptime DstPtrT: type, p: anytype) DstPtrT {
    \\    const SrcP = @TypeOf(p);
    \\    if (DstPtrT == SrcP) return p;
    \\    const dpi = @typeInfo(DstPtrT).pointer;
    \\    const spi = @typeInfo(SrcP).pointer;
    \\    const unconst_p = if (spi.attrs.@"const" and !dpi.attrs.@"const") @constCast(p) else p;
    \\    const dst_al = comptime @import("std").meta.alignment(DstPtrT);
    \\    const src_al = comptime @import("std").meta.alignment(SrcP);
    \\    if (comptime dst_al > src_al) {
    \\        return @ptrCast(@alignCast(unconst_p));
    \\    }
    \\    return @ptrCast(unconst_p);
    \\}
    \\pub fn c2zWsConv(comptime DstT: type, src: anytype) DstT {
    \\    @setEvalBranchQuota(1000000);
    \\    const SrcT = @TypeOf(src);
    \\    if (DstT == SrcT) return src;
    \\    switch (@typeInfo(DstT)) {
    \\        .int => {
    \\            if (comptime SrcT == bool) return @intFromBool(src);
    \\            if (comptime @typeInfo(SrcT) == .@"enum") return @intCast(@intFromEnum(src));
    \\            return @intCast(src);
    \\        },
    \\        .@"enum" => {
    \\            if (comptime @typeInfo(SrcT) == .@"enum") return @enumFromInt(@intFromEnum(src));
    \\            return @enumFromInt(src);
    \\        },
    \\        .bool => {
    \\            if (comptime @typeInfo(SrcT) == .int) return src != 0;
    \\            return src;
    \\        },
    \\        .float => return @floatCast(src),
    \\        .@"struct" => |si| {
    \\            var out: DstT = undefined;
    \\            inline for (si.field_names, si.field_types) |fname, ftype| {
    \\                @field(out, fname) = c2zWsConv(ftype, @field(src, fname));
    \\            }
    \\            return out;
    \\        },
    \\        .array => |ai| {
    \\            var out: DstT = undefined;
    \\            for (0..ai.len) |idx| {
    \\                out[idx] = c2zWsConv(ai.child, src[idx]);
    \\            }
    \\            return out;
    \\        },
    \\        .optional => |oi| {
    \\            if (comptime @typeInfo(SrcT) == .optional) {
    \\                return if (src) |nn| c2zWsRawPtrCast(oi.child, nn) else null;
    \\            }
    \\            if (comptime @typeInfo(SrcT) == .pointer and @typeInfo(SrcT).pointer.size == .c) {
    \\                return if (src == null) null else c2zWsRawPtrCast(oi.child, src);
    \\            }
    \\            return c2zWsRawPtrCast(oi.child, src);
    \\        },
    \\        .pointer => |pi| {
    \\            if (comptime pi.size == .slice and @typeInfo(SrcT) == .pointer and @typeInfo(SrcT).pointer.size == .slice) {
    \\                const ManyP = @Pointer(.many, pi.attrs, pi.child, null);
    \\                const empty_m: ManyP = @ptrFromInt(@max(@import("std").meta.alignment(DstT), 1));
    \\                return if (src.len == 0) empty_m[0..0] else c2zWsRawPtrCast(ManyP, src.ptr)[0..src.len];
    \\            }
    \\            if (comptime @typeInfo(SrcT) == .optional) {
    \\                if (comptime pi.size == .c) {
    \\                    return if (src) |nn| c2zWsRawPtrCast(DstT, nn) else null;
    \\                }
    \\                return c2zWsRawPtrCast(DstT, src.?);
    \\            }
    \\            if (comptime pi.size == .c and @typeInfo(SrcT).pointer.size == .c) {
    \\                return if (src == null) null else c2zWsRawPtrCast(DstT, src);
    \\            }
    \\            return c2zWsRawPtrCast(DstT, src);
    \\        },
    \\        else => return src,
    \\    }
    \\}
    \\pub inline fn c2zWsConvRet(comptime DstT: type, src: anytype) DstT {
    \\    const SrcT = @TypeOf(src);
    \\    if (comptime DstT == void) return;
    \\    if (comptime DstT == SrcT) return src;
    \\    if (comptime @typeInfo(SrcT) == .error_union) {
    \\        if (comptime @typeInfo(DstT) == .error_union) {
    \\            return if (src) |v| c2zWsConv(@typeInfo(DstT).error_union.payload, v) else |_| error.Failure;
    \\        }
    \\        if (comptime @typeInfo(DstT) == .int) {
    \\            return if (src) |_| 0 else |_| -1;
    \\        }
    \\    }
    \\    if (comptime SrcT == bool and @typeInfo(DstT) == .int) {
    \\        return @intFromBool(src);
    \\    }
    \\    return c2zWsConv(DstT, src);
    \\}
    \\pub const c2z_c_cc: @import("std").builtin.CallingConvention = .c;
    \\pub inline fn c2zWsCall(comptime RetT: type, comptime callee_fn: anytype, args: anytype) RetT {
    \\    @setEvalBranchQuota(1000000);
    \\    const CalleeT = @TypeOf(callee_fn);
    \\    const fn_info = @typeInfo(CalleeT).@"fn";
    \\    const ArgsT = @TypeOf(args);
    \\    const src_ft = @typeInfo(ArgsT).@"struct".field_types;
    \\    var dst_args: @import("std").meta.ArgsTuple(CalleeT) = undefined;
    \\    comptime var si: usize = 0;
    \\    inline for (fn_info.param_types, 0..) |opt_pt, di| {
    \\        const DstP = opt_pt.?;
    \\        const rem_dst = fn_info.param_types.len - di;
    \\        const rem_src = src_ft.len - si;
    \\        const is_slice_pair = comptime blk_sp: {
    \\            if (@typeInfo(DstP) != .pointer or @typeInfo(DstP).pointer.size != .slice) break :blk_sp false;
    \\            if (rem_src <= rem_dst or si + 1 >= src_ft.len) break :blk_sp false;
    \\            const s0_ti = @typeInfo(src_ft[si]);
    \\            const s1_ti = @typeInfo(src_ft[si + 1]);
    \\            const s0_ptr = (s0_ti == .pointer) or (s0_ti == .optional and @typeInfo(s0_ti.optional.child) == .pointer);
    \\            break :blk_sp s0_ptr and (s1_ti == .int or s1_ti == .comptime_int);
    \\        };
    \\        if (comptime is_slice_pair) {
    \\            const n_len: usize = @intCast(args[si + 1]);
    \\            const sl_pi = @typeInfo(DstP).pointer;
    \\            const ManyP = @Pointer(.many, sl_pi.attrs, sl_pi.child, null);
    \\            const empty_many: ManyP = @ptrFromInt(@max(@import("std").meta.alignment(DstP), 1));
    \\            dst_args[di] = if (n_len == 0) empty_many[0..0] else c2zWsConv(ManyP, args[si])[0..n_len];
    \\            si += 2;
    \\        } else {
    \\            dst_args[di] = c2zWsConv(DstP, args[si]);
    \\            si += 1;
    \\        }
    \\    }
    \\    return c2zWsConvRet(RetT, @call(.auto, callee_fn, dst_args));
    \\}
    \\pub inline fn c2zWsGlobalPtr(comptime DstPtrT: type, src_ptr: anytype) DstPtrT {
    \\    if (comptime @TypeOf(src_ptr) == DstPtrT) return src_ptr;
    \\    return @ptrCast(@alignCast(@constCast(src_ptr)));
    \\}
    \\
;

pub const WorkspaceModuleMem = struct {
    stem: []const u8,
    core_code: [:0]u8,
    shim_code: [:0]u8,
};

pub const CanonicalizeAndLinkSummary = struct {
    shared_types_code: [:0]u8,
    shared_type_names: [][]u8,
    shared_types_hoisted_instances: usize,
    extern_fns_linked: usize,
    extern_vars_linked: usize,
    unresolved_libc_externs: [][]u8,

    pub fn deinit(self: *CanonicalizeAndLinkSummary, gpa: Allocator) void {
        gpa.free(self.shared_types_code);
        for (self.shared_type_names) |s| gpa.free(s);
        gpa.free(self.shared_type_names);
        for (self.unresolved_libc_externs) |s| gpa.free(s);
        gpa.free(self.unresolved_libc_externs);
    }
};

fn stripQuotes(lit: []const u8) []const u8 {
    if (lit.len >= 2 and lit[0] == '"' and lit[lit.len - 1] == '"') {
        return lit[1 .. lit.len - 1];
    }
    return lit;
}

fn collectFieldNameTokens(a: Allocator, tree: *const Ast, out: *std.AutoHashMapUnmanaged(Ast.TokenIndex, void)) !void {
    var cni: u32 = 1;
    while (cni < tree.nodes.len) : (cni += 1) {
        var cdb: [2]Ast.Node.Index = undefined;
        if (tree.fullContainerDecl(&cdb, @enumFromInt(cni))) |cd| {
            for (cd.ast.members) |m| {
                if (tree.fullContainerField(m)) |cf| {
                    if (!cf.ast.tuple_like) try out.put(a, cf.ast.main_token, {});
                }
            }
        }
    }
}

fn pruneDeadExternHelpers(gpa: Allocator, a: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);

    var ext_sym_decl: ?Ast.Node.Index = null;
    var ext_var_decl: ?Ast.Node.Index = null;
    for (tree.rootDecls()) |rd| {
        if (tree.nodeTag(rd) != .fn_decl) continue;
        const pn, _ = tree.nodeData(rd).node_and_node;
        var fb: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fb, pn) orelse continue;
        const nt = fp.name_token orelse continue;
        const fnm = tree.tokenSlice(nt);
        if (std.mem.eql(u8, fnm, "c2zExtSym")) ext_sym_decl = rd;
        if (std.mem.eql(u8, fnm, "c2zExtVar")) ext_var_decl = rd;
    }

    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    if (ext_sym_decl) |esd| {
        const d_st = astNodeByteStart(&tree, esd);
        const d_en = astNodeByteEnd(&tree, esd);
        const before = src_z[0..d_st];
        const after = src_z[d_en..];
        if (std.mem.indexOf(u8, before, "c2zExtSym") == null and std.mem.indexOf(u8, after, "c2zExtSym") == null) {
            try eds.append(a, .{ .start = d_st, .end = d_en, .replacement = "" });
        }
    }
    if (ext_var_decl) |evd| {
        const d_st = astNodeByteStart(&tree, evd);
        const d_en = astNodeByteEnd(&tree, evd);
        const before = src_z[0..d_st];
        const after = src_z[d_en..];
        if (std.mem.indexOf(u8, before, "c2zExtVar") == null and std.mem.indexOf(u8, after, "c2zExtVar") == null) {
            try eds.append(a, .{ .start = d_st, .end = d_en, .replacement = "" });
        }
    }
    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    return (try renderEdits(gpa, a, src_z, eds.items)) orelse try gpa.dupeSentinel(u8, src_z, 0);
}

pub fn canonicalizeAndLinkInMemory(
    gpa: Allocator,
    modules: []WorkspaceModuleMem,
) !CanonicalizeAndLinkSummary {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    // =========================================================================
    // Phase A: Structural Type Canonicalization into `shared_types.zig`
    // =========================================================================
    const TuTypeCand = struct {
        u_idx: usize,
        decl_node: Ast.Node.Index,
        init_node: Ast.Node.Index,
        name: []const u8,
        rhs_src: []const u8,
        digest: [32]u8,
        is_c_layout: bool,
        deps: []const []const u8,
        order_idx: usize,
    };

    var all_type_cands: std.ArrayListUnmanaged(TuTypeCand) = .empty;
    var name_first_digest: std.StringHashMapUnmanaged([32]u8) = .empty;
    var name_tu_count: std.StringHashMapUnmanaged(usize) = .empty;
    var name_has_conflict: std.StringHashMapUnmanaged(void) = .empty;
    var global_order_counter: usize = 0;

    for (modules, 0..) |m, u_idx| {
        var tree = try Ast.parse(a, m.core_code, .{ .mode = .zig });
        if (tree.errors.len != 0) continue;
        const tags = tree.tokens.items(.tag);

        var root_decl_names: std.StringHashMapUnmanaged(void) = .empty;
        var prelim_types: std.StringHashMapUnmanaged(void) = .empty;

        for (tree.rootDecls()) |rd| {
            if (tree.fullVarDecl(rd)) |vd| {
                const ntk = vd.ast.mut_token + 1;
                if (tags[ntk] == .identifier) {
                    const nm = tree.tokenSlice(ntk);
                    try root_decl_names.put(a, nm, {});
                    if (std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const") and vd.ast.type_node == .none and !isInternalCompilerDeclName(nm)) {
                        try prelim_types.put(a, nm, {});
                    }
                }
            } else if (tree.nodeTag(rd) == .fn_decl) {
                const pn, _ = tree.nodeData(rd).node_and_node;
                var fb: [1]Ast.Node.Index = undefined;
                if (tree.fullFnProto(&fb, pn)) |fp| {
                    if (fp.name_token) |nt| try root_decl_names.put(a, tree.tokenSlice(nt), {});
                }
            } else {
                var fb2: [1]Ast.Node.Index = undefined;
                if (tree.fullFnProto(&fb2, rd)) |fp2| {
                    if (fp2.name_token) |nt2| try root_decl_names.put(a, tree.tokenSlice(nt2), {});
                }
            }
        }

        // Fixed-point refine `prelim_types` within this TU
        var refined_types: std.StringHashMapUnmanaged(void) = .empty;
        for (tree.rootDecls()) |rd| {
            const vd = tree.fullVarDecl(rd) orelse continue;
            if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const") or vd.ast.type_node != .none) continue;
            const ntk = vd.ast.mut_token + 1;
            if (tags[ntk] != .identifier) continue;
            const nm = tree.tokenSlice(ntk);
            if (isInternalCompilerDeclName(nm)) continue;
            const in_n = vd.ast.init_node.unwrap() orelse continue;
            if (isCanonicalizableTypeRhs(&tree, in_n, &prelim_types)) {
                try refined_types.put(a, nm, {});
            }
        }

        var field_toks: std.AutoHashMapUnmanaged(Ast.TokenIndex, void) = .empty;
        try collectFieldNameTokens(a, &tree, &field_toks);

        var seen_in_tu: std.StringHashMapUnmanaged(void) = .empty;
        for (tree.rootDecls()) |rd| {
            const vd = tree.fullVarDecl(rd) orelse continue;
            if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const") or vd.ast.type_node != .none) continue;
            const ntk = vd.ast.mut_token + 1;
            if (tags[ntk] != .identifier) continue;
            const nm = tree.tokenSlice(ntk);
            if (!refined_types.contains(nm) or seen_in_tu.contains(nm)) continue;
            const in_n = vd.ast.init_node.unwrap() orelse continue;
            if (!isCanonicalizableTypeRhs(&tree, in_n, &refined_types)) continue;
            try seen_in_tu.put(a, nm, {});

            const hc = extractTypeHashAndCLayout(&tree, in_n);
            const dig = hc.digest;
            const ft = tree.firstToken(in_n);
            const lt = tree.lastToken(in_n);
            var deps: std.ArrayListUnmanaged([]const u8) = .empty;
            var tk = ft;
            while (tk <= lt) : (tk += 1) {
                if (tags[tk] != .identifier) continue;
                if (field_toks.contains(tk)) continue;
                if (tk > 0 and tags[tk - 1] == .period) continue;
                const id_s = tree.tokenSlice(tk);
                if (std.mem.eql(u8, id_s, nm)) continue;
                if (isZigPrimOrBuiltinIdent(id_s)) continue;
                if (root_decl_names.contains(id_s)) {
                    try deps.append(a, try a.dupe(u8, id_s));
                }
            }

            const rhs_s = try a.dupe(u8, std.mem.trim(u8, tree.getNodeSource(in_n), " \t\r\n"));
            const nm_dup = try a.dupe(u8, nm);

            if (name_first_digest.get(nm_dup)) |prev_d| {
                if (!std.mem.eql(u8, &prev_d, &dig)) {
                    try name_has_conflict.put(a, nm_dup, {});
                }
            } else {
                try name_first_digest.put(a, nm_dup, dig);
            }
            try name_tu_count.put(a, nm_dup, (name_tu_count.get(nm_dup) orelse 0) + 1);

            global_order_counter += 1;
            try all_type_cands.append(a, .{
                .u_idx = u_idx,
                .decl_node = rd,
                .init_node = in_n,
                .name = nm_dup,
                .rhs_src = rhs_s,
                .digest = dig,
                .is_c_layout = hc.is_c_layout,
                .deps = try deps.toOwnedSlice(a),
                .order_idx = global_order_counter,
            });
        }
    }

    // Eligible shared types: appear in >= 2 TUs with identical normalized AST SHA-256 and zero conflicting TUs
    var shared_set: std.StringHashMapUnmanaged(TuTypeCand) = .empty;
    for (all_type_cands.items) |tc| {
        if ((name_tu_count.get(tc.name) orelse 0) < 2) continue;
        if (name_has_conflict.contains(tc.name)) continue;
        if (shared_set.getPtr(tc.name)) |ex_tc| {
            if (!ex_tc.is_c_layout and tc.is_c_layout) {
                const keep_order = ex_tc.order_idx;
                ex_tc.* = tc;
                ex_tc.order_idx = keep_order;
            }
        } else {
            try shared_set.put(a, tc.name, tc);
        }
    }

    // Fixed-point dependency closure so `shared_types.zig` is 100% self-contained
    var changed_dep = true;
    while (changed_dep) {
        changed_dep = false;
        var drop_names: std.ArrayListUnmanaged([]const u8) = .empty;
        var sit = shared_set.iterator();
        while (sit.next()) |entry| {
            const tc = entry.value_ptr.*;
            for (tc.deps) |dep_nm| {
                if (!isAllowedSharedHelperIdent(dep_nm) and !shared_set.contains(dep_nm)) {
                    try drop_names.append(a, entry.key_ptr.*);
                    break;
                }
            }
        }
        for (drop_names.items) |dn| {
            _ = shared_set.remove(dn);
            changed_dep = true;
        }
    }

    // Collect ordered canonical shared types & emit `shared_types.zig`
    var ordered_shared: std.ArrayListUnmanaged(TuTypeCand) = .empty;
    {
        var sit2 = shared_set.valueIterator();
        while (sit2.next()) |v_ptr| try ordered_shared.append(a, v_ptr.*);
        std.mem.sort(TuTypeCand, ordered_shared.items, {}, struct {
            fn less(_: void, lhs: TuTypeCand, rhs: TuTypeCand) bool {
                return lhs.order_idx < rhs.order_idx;
            }
        }.less);
    }

    var shared_buf: std.ArrayListUnmanaged(u8) = .empty;
    {
        var need_cstruct = false;
        var need_cunion = false;
        var need_cptr = false;
        var need_cptr_ro = false;
        var need_cfn = false;
        var need_cfn_ptr = false;
        var need_cfn_body = false;
        var need_cc = false;
        var need_as = false;
        var need_zeroes = false;

        for (ordered_shared.items) |tc| {
            for (tc.deps) |d| {
                if (std.mem.eql(u8, d, "C2zCStruct")) need_cstruct = true;
                if (std.mem.eql(u8, d, "C2zCUnion")) need_cunion = true;
                if (std.mem.eql(u8, d, "C2zCPtr")) need_cptr = true;
                if (std.mem.eql(u8, d, "C2zCPtrConst")) need_cptr_ro = true;
                if (std.mem.eql(u8, d, "C2zCFn")) need_cfn = true;
                if (std.mem.eql(u8, d, "C2zCFnPtr")) need_cfn_ptr = true;
                if (std.mem.eql(u8, d, "C2zCFnBody")) need_cfn_body = true;
                if (std.mem.eql(u8, d, "c2z_c_cc")) need_cc = true;
                if (std.mem.eql(u8, d, "c2zAs")) need_as = true;
                if (std.mem.eql(u8, d, "c2zZeroes")) need_zeroes = true;
            }
        }

        if (need_cc or need_cfn or need_cfn_ptr or need_cfn_body) {
            try shared_buf.appendSlice(a, "pub const c2z_c_cc: @import(\"std\").builtin.CallingConvention = .c;\n");
        }
        if (need_cfn or need_cfn_ptr or need_cfn_body) {
            try shared_buf.appendSlice(a, "pub const c2z_c_attrs = @typeInfo(fn () callconv(c2z_c_cc) void).@\"fn\".attrs;\n");
        }
        if (need_cstruct or need_cunion) {
            try shared_buf.appendSlice(a, "pub const c2z_ext_layout = @typeInfo(extern struct {}).@\"struct\".layout;\n");
        }
        if (need_cstruct) {
            try shared_buf.appendSlice(
                a,
                "pub fn C2zCStruct(comptime Spec: type) type {\n" ++
                    "    @setEvalBranchQuota(1000000);\n" ++
                    "    const si = @typeInfo(Spec).@\"struct\";\n" ++
                    "    return @Struct(c2z_ext_layout, null, si.field_names, si.field_types, si.field_attrs);\n" ++
                    "}\n",
            );
        }
        if (need_cunion) {
            try shared_buf.appendSlice(
                a,
                "pub fn C2zCUnion(comptime Spec: type) type {\n" ++
                    "    @setEvalBranchQuota(1000000);\n" ++
                    "    const ui = @typeInfo(Spec).@\"union\";\n" ++
                    "    return @Union(c2z_ext_layout, null, ui.field_names, ui.field_types, ui.field_attrs);\n" ++
                    "}\n",
            );
        }
        if (need_cptr) {
            try shared_buf.appendSlice(
                a,
                "pub fn C2zCPtr(comptime T: type) type {\n" ++
                    "    @setEvalBranchQuota(1000000);\n" ++
                    "    return @Pointer(.c, .{ .@\"align\" = @alignOf(T) }, T, null);\n" ++
                    "}\n",
            );
        }
        if (need_cptr_ro) {
            try shared_buf.appendSlice(
                a,
                "pub fn C2zCPtrConst(comptime T: type) type {\n" ++
                    "    @setEvalBranchQuota(1000000);\n" ++
                    "    return @Pointer(.c, .{ .@\"const\" = true, .@\"align\" = @alignOf(T) }, T, null);\n" ++
                    "}\n",
            );
        }
        if (need_cfn) {
            try shared_buf.appendSlice(
                a,
                "pub fn C2zCFn(comptime Params: []const type, comptime R: type) type {\n" ++
                    "    return ?*const @Fn(Params, &@splat(.{}), R, c2z_c_attrs);\n" ++
                    "}\n",
            );
        }
        if (need_cfn_ptr) {
            try shared_buf.appendSlice(
                a,
                "pub fn C2zCFnPtr(comptime Params: []const type, comptime R: type) type {\n" ++
                    "    return *const @Fn(Params, &@splat(.{}), R, c2z_c_attrs);\n" ++
                    "}\n",
            );
        }
        if (need_cfn_body) {
            try shared_buf.appendSlice(
                a,
                "pub fn C2zCFnBody(comptime Params: []const type, comptime R: type) type {\n" ++
                    "    return @Fn(Params, &@splat(.{}), R, c2z_c_attrs);\n" ++
                    "}\n",
            );
        }
        if (need_as) {
            try shared_buf.appendSlice(a, "pub inline fn c2zAs(comptime T: type, v: T) T {\n    return v;\n}\n");
        }
        if (need_zeroes) {
            try shared_buf.appendSlice(a, "pub inline fn c2zZeroes(comptime T: type) T {\n    return @import(\"std\").mem.zeroes(T);\n}\n");
        }

        try shared_buf.appendSlice(a, SHARED_TYPES_LINKER_PREAMBLE);

        for (ordered_shared.items) |tc| {
            try shared_buf.appendSlice(
                a,
                try std.fmt.allocPrint(a, "pub const {s} = {s};\n", .{ tc.name, tc.rhs_src }),
            );
        }
    }

    var hoisted_instances: usize = 0;
    if (shared_set.count() > 0) {
        for (modules) |*m| {
            var tree = try Ast.parse(a, m.core_code, .{ .mode = .zig });
            if (tree.errors.len != 0) continue;
            const tags = tree.tokens.items(.tag);
            var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
            for (tree.rootDecls()) |rd| {
                const vd = tree.fullVarDecl(rd) orelse continue;
                if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const") or vd.ast.type_node != .none) continue;
                const ntk = vd.ast.mut_token + 1;
                if (tags[ntk] != .identifier) continue;
                const nm = tree.tokenSlice(ntk);
                if (!shared_set.contains(nm)) continue;
                try eds.append(a, .{
                    .start = astNodeByteStart(&tree, rd),
                    .end = stmtEndWithSemicolon(&tree, rd),
                    .replacement = try std.fmt.allocPrint(a, "pub const {s} = @import(\"shared_types.zig\").{s};", .{ nm, nm }),
                });
            }
            if (eds.items.len > 0) {
                if (try renderEdits(gpa, a, m.core_code, eds.items)) |rewritten| {
                    hoisted_instances += eds.items.len;
                    gpa.free(m.core_code);
                    m.core_code = rewritten;
                }
            }
        }
    }

    // =========================================================================
    // Phase B: Build Workspace Export Symbol Table & Link Cross-TU Externs
    // =========================================================================
    const ExportedSym = struct {
        owner_idx: usize,
        zig_name: []const u8,
        is_var: bool,
        ambiguous: bool = false,
    };
    var sym_map: std.StringHashMapUnmanaged(ExportedSym) = .empty;

    const putSym = struct {
        fn add(
            alloc_s: Allocator,
            map: *std.StringHashMapUnmanaged(ExportedSym),
            c_sym: []const u8,
            owner_idx: usize,
            zig_name: []const u8,
            is_var: bool,
        ) !void {
            if (map.getPtr(c_sym)) |ex| {
                if (ex.owner_idx != owner_idx) ex.ambiguous = true;
                return;
            }
            try map.put(alloc_s, try alloc_s.dupe(u8, c_sym), .{
                .owner_idx = owner_idx,
                .zig_name = try alloc_s.dupe(u8, zig_name),
                .is_var = is_var,
            });
        }
    }.add;

    for (modules, 0..) |m, u_idx| {
        var core_pub_fns: std.StringHashMapUnmanaged(void) = .empty;
        var core_pub_vars: std.StringHashMapUnmanaged(void) = .empty;

        var ctree = try Ast.parse(a, m.core_code, .{ .mode = .zig });
        if (ctree.errors.len == 0) {
            const ctags = ctree.tokens.items(.tag);
            for (ctree.rootDecls()) |rd| {
                if (ctree.nodeTag(rd) == .fn_decl) {
                    const pn, _ = ctree.nodeData(rd).node_and_node;
                    var fb: [1]Ast.Node.Index = undefined;
                    const fp = ctree.fullFnProto(&fb, pn) orelse continue;
                    const nt = fp.name_token orelse continue;
                    const fnm = ctree.tokenSlice(nt);
                    if (p30_passes.isC2zRuntimeHelperFn(fnm)) continue;
                    var is_pub = false;
                    var is_exp = false;
                    var tk = ctree.firstToken(rd);
                    while (tk < fp.ast.fn_token) : (tk += 1) {
                        if (ctags[tk] == .keyword_pub) is_pub = true;
                        if (ctags[tk] == .keyword_export) is_exp = true;
                    }
                    if (is_pub) try core_pub_fns.put(a, fnm, {});
                    if (is_exp) try putSym(a, &sym_map, fnm, u_idx, fnm, false);
                } else if (ctree.fullVarDecl(rd)) |vd| {
                    if (!std.mem.eql(u8, ctree.tokenSlice(vd.ast.mut_token), "var")) continue;
                    const ntk = vd.ast.mut_token + 1;
                    if (ctags[ntk] != .identifier) continue;
                    const vnm = ctree.tokenSlice(ntk);
                    if (isInternalCompilerDeclName(vnm)) continue;
                    var is_pub = false;
                    var is_exp = false;
                    var is_ext = false;
                    var tk = ctree.firstToken(rd);
                    while (tk < vd.ast.mut_token) : (tk += 1) {
                        if (ctags[tk] == .keyword_pub) is_pub = true;
                        if (ctags[tk] == .keyword_export) is_exp = true;
                        if (ctags[tk] == .keyword_extern) is_ext = true;
                    }
                    if (is_ext) continue;
                    if (is_pub) {
                        try core_pub_vars.put(a, vnm, {});
                        try putSym(a, &sym_map, vnm, u_idx, vnm, true);
                    } else if (is_exp) {
                        try putSym(a, &sym_map, vnm, u_idx, vnm, true);
                    }
                }
            }
        }

        if (m.shim_code.len > 0) {
            var stree = try Ast.parse(a, m.shim_code, .{ .mode = .zig });
            if (stree.errors.len == 0) {
                const stags = stree.tokens.items(.tag);
                for (stree.rootDecls()) |rd| {
                    if (stree.nodeTag(rd) != .fn_decl) continue;
                    const pn, const bn = stree.nodeData(rd).node_and_node;
                    if (bn == .root) continue;
                    var fb: [1]Ast.Node.Index = undefined;
                    const fp = stree.fullFnProto(&fb, pn) orelse continue;
                    const nt = fp.name_token orelse continue;
                    const c_nm = stree.tokenSlice(nt);
                    var is_exp = false;
                    var tk = stree.firstToken(rd);
                    while (tk < fp.ast.fn_token) : (tk += 1) {
                        if (stags[tk] == .keyword_export) is_exp = true;
                    }
                    if (!is_exp) continue;

                    // Locate `__core . <zig_fn_name> (` inside the shim function body
                    const bf = stree.firstToken(bn);
                    const bl = stree.lastToken(bn);
                    var btk = bf;
                    while (btk + 3 <= bl) : (btk += 1) {
                        if (stags[btk] == .identifier and
                            std.mem.eql(u8, stree.tokenSlice(btk), "__core") and
                            stags[btk + 1] == .period and
                            stags[btk + 2] == .identifier and
                            stags[btk + 3] == .l_paren)
                        {
                            const core_fn = stree.tokenSlice(btk + 2);
                            if (core_pub_fns.contains(core_fn)) {
                                try putSym(a, &sym_map, c_nm, u_idx, core_fn, false);
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    var extern_fns_linked: usize = 0;
    var extern_vars_linked: usize = 0;
    var unresolved_externs: std.ArrayListUnmanaged([]u8) = .empty;
    errdefer {
        for (unresolved_externs.items) |s| gpa.free(s);
        unresolved_externs.deinit(gpa);
    }

    for (modules, 0..) |*m, u_idx| {
        var tree = try Ast.parse(a, m.core_code, .{ .mode = .zig });
        if (tree.errors.len != 0) continue;
        const tags = tree.tokens.items(.tag);
        const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);

        // Count total identifier occurrences vs direct call sites for function-pointer value detection
        var id_total: std.StringHashMapUnmanaged(usize) = .empty;
        var id_direct_calls: std.StringHashMapUnmanaged(usize) = .empty;
        {
            var tk: Ast.TokenIndex = 0;
            while (tk < ntoks) : (tk += 1) {
                if (tags[tk] == .identifier) {
                    if (tk > 0 and (tags[tk - 1] == .period or tags[tk - 1] == .colon)) continue;
                    const sl = tree.tokenSlice(tk);
                    try id_total.put(a, sl, (id_total.get(sl) orelse 0) + 1);
                }
            }
            var ni: u32 = 1;
            while (ni < tree.nodes.len) : (ni += 1) {
                const nd: Ast.Node.Index = @enumFromInt(ni);
                switch (tree.nodeTag(nd)) {
                    .call, .call_comma, .call_one, .call_one_comma => {
                        var cb: [1]Ast.Node.Index = undefined;
                        if (tree.fullCall(&cb, nd)) |fc| {
                            const uf = unwrapAstParens(&tree, fc.ast.fn_expr);
                            if (tree.nodeTag(uf) == .identifier) {
                                const fnm = tree.getNodeSource(uf);
                                try id_direct_calls.put(a, fnm, (id_direct_calls.get(fnm) orelse 0) + 1);
                            }
                        }
                    },
                    else => {},
                }
            }
        }

        var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
        var fns_in_tu: usize = 0;
        var vars_in_tu: usize = 0;

        // Track Track-1 raw `extern var` rewrites (`g_x -> c2z_ws_gv_g_x.*`)
        var raw_ext_var_map: std.StringHashMapUnmanaged([]const u8) = .empty;
        var raw_ext_var_spans: std.ArrayListUnmanaged([2]usize) = .empty;

        for (tree.rootDecls()) |rd| {
            // Form 1 & Form 3: `const <z_nm> = c2zExtSym(&.{...}, RetT, "<c_sym>");` or `const <ev_nm> = c2zExtVar(Ty, "<c_sym>");`
            if (tree.fullVarDecl(rd)) |vd| {
                const mut_s = tree.tokenSlice(vd.ast.mut_token);
                const ntk = vd.ast.mut_token + 1;
                if (tags[ntk] != .identifier) continue;
                const bind_nm = tree.tokenSlice(ntk);

                if (std.mem.eql(u8, mut_s, "const")) {
                    const in_n = vd.ast.init_node.unwrap() orelse continue;
                    const uin = unwrapAstParens(&tree, in_n);
                    switch (tree.nodeTag(uin)) {
                        .call, .call_comma, .call_one, .call_one_comma => {
                            var cb: [1]Ast.Node.Index = undefined;
                            const fc = tree.fullCall(&cb, uin) orelse continue;
                            const fn_ex = unwrapAstParens(&tree, fc.ast.fn_expr);
                            if (tree.nodeTag(fn_ex) != .identifier) continue;
                            const helper_nm = tree.getNodeSource(fn_ex);

                            if (std.mem.eql(u8, helper_nm, "c2zExtSym") and fc.ast.params.len == 3) {
                                const c_sym = stripQuotes(std.mem.trim(u8, tree.getNodeSource(fc.ast.params[2]), " \t\r\n"));
                                if (sym_map.get(c_sym)) |target_sym| {
                                    if (!target_sym.ambiguous and !target_sym.is_var and target_sym.owner_idx != u_idx) {
                                        const owner_stem = modules[target_sym.owner_idx].stem;
                                        const ret_s = std.mem.trim(u8, tree.getNodeSource(fc.ast.params[1]), " \t\r\n");

                                        // Extract parameter types from `&.{ P0, P1, ... }`
                                        var param_tys: std.ArrayListUnmanaged([]const u8) = .empty;
                                        const p0_un = unwrapAstParens(&tree, fc.ast.params[0]);
                                        if (tree.nodeTag(p0_un) == .address_of) {
                                            const sub_n = unwrapAstParens(&tree, tree.nodeData(p0_un).node);
                                            var sib: [2]Ast.Node.Index = undefined;
                                            if (tree.fullStructInit(&sib, sub_n)) |si| {
                                                for (si.ast.fields) |fld| {
                                                    try param_tys.append(a, std.mem.trim(u8, tree.getNodeSource(fld), " \t\r\n"));
                                                }
                                            } else if (tree.fullArrayInit(&sib, sub_n)) |ai| {
                                                for (ai.ast.elements) |el| {
                                                    try param_tys.append(a, std.mem.trim(u8, tree.getNodeSource(el), " \t\r\n"));
                                                }
                                            }
                                        }

                                        var sig_params: std.ArrayListUnmanaged([]const u8) = .empty;
                                        var call_args: std.ArrayListUnmanaged([]const u8) = .empty;
                                        for (param_tys.items, 0..) |pty, pi| {
                                            const pnm = try std.fmt.allocPrint(a, "c2z_p{d}", .{pi});
                                            try sig_params.append(a, try std.fmt.allocPrint(a, "{s}: {s}", .{ pnm, pty }));
                                            try call_args.append(a, pnm);
                                        }
                                        const sig_s = try std.mem.join(a, ", ", sig_params.items);
                                        const args_s = try std.mem.join(a, ", ", call_args.items);

                                        const tot_refs = id_total.get(bind_nm) orelse 1;
                                        const call_refs = id_direct_calls.get(bind_nm) orelse 0;
                                        const only_direct = (tot_refs <= call_refs + 1);

                                        const rep_fn = if (only_direct)
                                            try std.fmt.allocPrint(
                                                a,
                                                "pub inline fn {s}({s}) {s} {{\n    return @import(\"shared_types.zig\").c2zWsCall({s}, @import(\"{s}.zig\").{s}, .{{{s}}});\n}}",
                                                .{ bind_nm, sig_s, ret_s, ret_s, owner_stem, target_sym.zig_name, args_s },
                                            )
                                        else
                                            try std.fmt.allocPrint(
                                                a,
                                                "pub const {s} = &struct {{\n    fn f({s}) callconv(@import(\"shared_types.zig\").c2z_c_cc) {s} {{\n        return @import(\"shared_types.zig\").c2zWsCall({s}, @import(\"{s}.zig\").{s}, .{{{s}}});\n    }}\n}}.f;",
                                                .{ bind_nm, sig_s, ret_s, ret_s, owner_stem, target_sym.zig_name, args_s },
                                            );

                                        try eds.append(a, .{
                                            .start = astNodeByteStart(&tree, rd),
                                            .end = stmtEndWithSemicolon(&tree, rd),
                                            .replacement = rep_fn,
                                        });
                                        fns_in_tu += 1;
                                    }
                                } else {
                                    try appendUniqueStr(gpa, &unresolved_externs, try gpa.dupe(u8, c_sym));
                                }
                            } else if (std.mem.eql(u8, helper_nm, "c2zExtVar") and fc.ast.params.len == 2) {
                                const c_sym = stripQuotes(std.mem.trim(u8, tree.getNodeSource(fc.ast.params[1]), " \t\r\n"));
                                if (sym_map.get(c_sym)) |target_sym| {
                                    if (!target_sym.ambiguous and target_sym.is_var and target_sym.owner_idx != u_idx) {
                                        const owner_stem = modules[target_sym.owner_idx].stem;
                                        const ty_s = std.mem.trim(u8, tree.getNodeSource(fc.ast.params[0]), " \t\r\n");
                                        const rep_v = try std.fmt.allocPrint(
                                            a,
                                            "const {s} = @import(\"shared_types.zig\").c2zWsGlobalPtr(*({s}), &@import(\"{s}.zig\").{s});",
                                            .{ bind_nm, ty_s, owner_stem, target_sym.zig_name },
                                        );
                                        try eds.append(a, .{
                                            .start = astNodeByteStart(&tree, rd),
                                            .end = stmtEndWithSemicolon(&tree, rd),
                                            .replacement = rep_v,
                                        });
                                        vars_in_tu += 1;
                                    }
                                } else {
                                    try appendUniqueStr(gpa, &unresolved_externs, try gpa.dupe(u8, c_sym));
                                }
                            }
                        },
                        else => {},
                    }
                } else if (std.mem.eql(u8, mut_s, "var") and vd.ast.init_node == .none) {
                    // Form 4: `[pub] extern var <c_sym>: <Ty>;`
                    var is_ext = false;
                    var ptk = tree.firstToken(rd);
                    while (ptk < vd.ast.mut_token) : (ptk += 1) {
                        if (tags[ptk] == .keyword_extern) is_ext = true;
                    }
                    if (!is_ext) continue;
                    const tn = vd.ast.type_node.unwrap() orelse continue;
                    if (sym_map.get(bind_nm)) |target_sym| {
                        if (!target_sym.ambiguous and target_sym.is_var and target_sym.owner_idx != u_idx) {
                            const owner_stem = modules[target_sym.owner_idx].stem;
                            const ty_s = std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n");
                            const ptr_alias = try std.fmt.allocPrint(a, "c2z_ws_gv_{s}", .{bind_nm});
                            const d_st = astNodeByteStart(&tree, rd);
                            const d_en = stmtEndWithSemicolon(&tree, rd);
                            try raw_ext_var_map.put(a, bind_nm, ptr_alias);
                            try raw_ext_var_spans.append(a, .{ d_st, d_en });
                            try eds.append(a, .{
                                .start = d_st,
                                .end = d_en,
                                .replacement = try std.fmt.allocPrint(
                                    a,
                                    "const {s} = @import(\"shared_types.zig\").c2zWsGlobalPtr(*({s}), &@import(\"{s}.zig\").{s});",
                                    .{ ptr_alias, ty_s, owner_stem, target_sym.zig_name },
                                ),
                            });
                            vars_in_tu += 1;
                        }
                    } else {
                        try appendUniqueStr(gpa, &unresolved_externs, try gpa.dupe(u8, bind_nm));
                    }
                }
                continue;
            }

            // Form 2: `[pub] extern fn <c_sym>(...) <RetT>;`
            switch (tree.nodeTag(rd)) {
                .fn_proto, .fn_proto_simple, .fn_proto_one, .fn_proto_multi => {
                    const ds = tree.getNodeSource(rd);
                    if (std.mem.indexOf(u8, ds, "extern ") == null) continue;
                    var fb: [1]Ast.Node.Index = undefined;
                    const fp = tree.fullFnProto(&fb, rd) orelse continue;
                    const nt = fp.name_token orelse continue;
                    if (tags[nt] != .identifier) continue;
                    const c_sym = tree.tokenSlice(nt);
                    if (std.mem.indexOf(u8, ds, "...") != null) {
                        try appendUniqueStr(gpa, &unresolved_externs, try gpa.dupe(u8, c_sym));
                        continue;
                    }
                    const ret_n = fp.ast.return_type.unwrap() orelse continue;
                    const ret_s = std.mem.trim(u8, tree.getNodeSource(ret_n), " \t\r\n");

                    if (sym_map.get(c_sym)) |target_sym| {
                        if (!target_sym.ambiguous and !target_sym.is_var and target_sym.owner_idx != u_idx) {
                            const owner_stem = modules[target_sym.owner_idx].stem;
                            var sig_params: std.ArrayListUnmanaged([]const u8) = .empty;
                            var call_args: std.ArrayListUnmanaged([]const u8) = .empty;
                            var p_ok = true;
                            var pi: usize = 0;
                            var pit = fp.iterate(&tree);
                            while (pit.next()) |pm| : (pi += 1) {
                                const pte = pm.type_expr orelse {
                                    p_ok = false;
                                    break;
                                };
                                const pty = std.mem.trim(u8, tree.getNodeSource(pte), " \t\r\n");
                                const pnm = try std.fmt.allocPrint(a, "c2z_p{d}", .{pi});
                                try sig_params.append(a, try std.fmt.allocPrint(a, "{s}: {s}", .{ pnm, pty }));
                                try call_args.append(a, pnm);
                            }
                            if (!p_ok) continue;
                            const sig_s = try std.mem.join(a, ", ", sig_params.items);
                            const args_s = try std.mem.join(a, ", ", call_args.items);
                            const rep_fn = try std.fmt.allocPrint(
                                a,
                                "pub inline fn {s}({s}) {s} {{\n    return @import(\"shared_types.zig\").c2zWsCall({s}, @import(\"{s}.zig\").{s}, .{{{s}}});\n}}",
                                .{ c_sym, sig_s, ret_s, ret_s, owner_stem, target_sym.zig_name, args_s },
                            );
                            try eds.append(a, .{
                                .start = astNodeByteStart(&tree, rd),
                                .end = stmtEndWithSemicolon(&tree, rd),
                                .replacement = rep_fn,
                            });
                            fns_in_tu += 1;
                        }
                    } else {
                        try appendUniqueStr(gpa, &unresolved_externs, try gpa.dupe(u8, c_sym));
                    }
                },
                else => {},
            }
        }

        if (raw_ext_var_map.count() > 0) {
            var field_toks: std.AutoHashMapUnmanaged(Ast.TokenIndex, void) = .empty;
            try collectFieldNameTokens(a, &tree, &field_toks);

            var tkr: Ast.TokenIndex = 0;
            while (tkr < ntoks) : (tkr += 1) {
                if (tags[tkr] != .identifier) continue;
                const st = tree.tokenStart(tkr);
                var in_decl = false;
                for (raw_ext_var_spans.items) |sp| {
                    if (st >= sp[0] and st < sp[1]) {
                        in_decl = true;
                        break;
                    }
                }
                if (in_decl or field_toks.contains(tkr)) continue;
                if (tkr > 0 and (tags[tkr - 1] == .period or tags[tkr - 1] == .colon or tags[tkr - 1] == .keyword_var or tags[tkr - 1] == .keyword_const or tags[tkr - 1] == .pipe)) continue;
                if (tkr + 1 < ntoks and tags[tkr + 1] == .colon) continue;
                const id_s = tree.tokenSlice(tkr);
                if (raw_ext_var_map.get(id_s)) |ptr_alias| {
                    try eds.append(a, .{
                        .start = st,
                        .end = st + id_s.len,
                        .replacement = try std.fmt.allocPrint(a, "{s}.*", .{ptr_alias}),
                    });
                }
            }
        }

        if (eds.items.len > 0) {
            if (try renderEdits(gpa, a, m.core_code, eds.items)) |linked_raw| {
                const pruned = try pruneDeadExternHelpers(gpa, a, linked_raw);
                gpa.free(linked_raw);
                gpa.free(m.core_code);
                m.core_code = pruned;
                extern_fns_linked += fns_in_tu;
                extern_vars_linked += vars_in_tu;
            }
        }
    }

    var shared_names_out = try gpa.alloc([]u8, ordered_shared.items.len);
    for (ordered_shared.items, 0..) |tc, idx| {
        shared_names_out[idx] = try gpa.dupe(u8, tc.name);
    }

    return .{
        .shared_types_code = try gpa.dupeSentinel(u8, shared_buf.items, 0),
        .shared_type_names = shared_names_out,
        .shared_types_hoisted_instances = hoisted_instances,
        .extern_fns_linked = extern_fns_linked,
        .extern_vars_linked = extern_vars_linked,
        .unresolved_libc_externs = try unresolved_externs.toOwnedSlice(gpa),
    };
}

pub fn generateWorkspaceRootZig(gpa: Allocator, stems: []const []const u8) ![]u8 {
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    const w = &out.writer;
    try w.writeAll("//! Auto-generated by `c2zig project` (Pass Whole-Workspace Canonicalizer & Linker)\n");
    try w.writeAll("pub const shared_types = @import(\"shared_types.zig\");\n");
    for (stems) |stem| {
        try w.print("pub const {s} = @import(\"{s}.zig\");\n", .{ stem, stem });
    }
    try w.writeAll(
        \\
        \\test "workspace declarations sema" {
        \\    @setEvalBranchQuota(1_000_000);
        \\    _ = shared_types;
        \\
    );
    try w.writeAll("    comptime {\n");
    for (stems) |stem| {
        try w.print("        for (@import(\"std\").meta.declarations({s})) |decl_name| {{\n            _ = &@field({s}, decl_name);\n        }}\n", .{ stem, stem });
    }
    try w.writeAll("    }\n");
    try w.writeAll("}\n");
    return gpa.dupe(u8, out.written());
}

pub fn generateCAbiBundleZig(gpa: Allocator, stems: []const []const u8, pure_zig_abi: bool) ![]u8 {
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    const w = &out.writer;
    try w.writeAll("//! Auto-generated unified C-ABI export bundle (`c2zig project` Pass)\n");
    try w.writeAll("comptime {\n    @setEvalBranchQuota(1_000_000);\n");
    for (stems) |stem| {
        if (pure_zig_abi) {
            try w.print("    const c_abi_{s} = @import(\"{s}_c_abi.zig\");\n    for (@import(\"std\").meta.declarations(c_abi_{s})) |decl_name| {{\n        _ = &@field(c_abi_{s}, decl_name);\n    }}\n", .{ stem, stem, stem, stem });
        }
        try w.print("    const core_{s} = @import(\"{s}.zig\");\n    for (@import(\"std\").meta.declarations(core_{s})) |decl_name| {{\n        _ = &@field(core_{s}, decl_name);\n    }}\n", .{ stem, stem, stem, stem });
    }
    try w.writeAll("}\n");
    return gpa.dupe(u8, out.written());
}

pub fn generateWorkspaceBuildZig(gpa: Allocator, lib_name: []const u8, link_libc: bool) ![]u8 {
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    const w = &out.writer;
    try w.print(
        \\const std = @import("std");
        \\
        \\pub fn build(b: *std.Build) void {{
        \\    const target = b.standardTargetOptions(.{{}});
        \\    const optimize = b.standardOptimizeOption(.{{}});
        \\
        \\    _ = b.addModule("{s}", .{{
        \\        .root_source_file = b.path("root.zig"),
        \\        .target = target,
        \\        .optimize = optimize,
        \\        .link_libc = {},
        \\    }});
        \\
        \\    const c_abi_mod = b.createModule(.{{
        \\        .root_source_file = b.path("c_abi_bundle.zig"),
        \\        .target = target,
        \\        .optimize = optimize,
        \\        .link_libc = true,
        \\    }});
        \\    const static_lib = b.addLibrary(.{{
        \\        .linkage = .static,
        \\        .name = "{s}",
        \\        .root_module = c_abi_mod,
        \\    }});
        \\    b.installArtifact(static_lib);
        \\
        \\    const ws_tests = b.addTest(.{{
        \\        .root_module = b.createModule(.{{
        \\            .root_source_file = b.path("root.zig"),
        \\            .target = target,
        \\            .optimize = optimize,
        \\            .link_libc = true,
        \\        }}),
        \\    }});
        \\    const test_step = b.step("test", "Verify transpiled multi-TU Zig workspace");
        \\    test_step.dependOn(&b.addRunArtifact(ws_tests).step);
        \\}}
        \\
    , .{ lib_name, link_libc, lib_name });
    return gpa.dupe(u8, out.written());
}

fn defaultWorkspaceTargetTriple() []const u8 {
    const builtin = @import("builtin");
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

pub fn runProjectCmd(
    gpa: Allocator,
    io: std.Io,
    args: []const []const u8,
    transpile_ctx: ?*anyopaque,
    transpile_fn: SingleTuTranspileFn,
) !void {
    var cc_json_path: []const u8 = "";
    var out_dir: []const u8 = "";
    var lib_name: []const u8 = "c2z_workspace";
    var report_path: []const u8 = "";
    var zig_bin: []const u8 = "";
    var target_triple: []const u8 = defaultWorkspaceTargetTriple();
    var global_cache_dir: []const u8 = "";
    var local_cache_dir: []const u8 = "";
    var max_sema_checks: []const u8 = "";
    var explicit_work_root: ?[]const u8 = null;
    var pure_zig_abi = false;
    var idiomatic_slices = true;
    var keep_wrappers = false;
    var quiet = false;

    var i: usize = 1;
    while (i < args.len) : (i += 1) {
        const f = args[i];
        const nxt = if (i + 1 < args.len) args[i + 1] else "";
        if (std.mem.eql(u8, f, "--compile-commands") or std.mem.eql(u8, f, "--input")) {
            cc_json_path = nxt;
            i += 1;
        } else if (std.mem.eql(u8, f, "--out-dir") or
            std.mem.eql(u8, f, "--output-dir") or
            std.mem.eql(u8, f, "--output") or
            std.mem.eql(u8, f, "-o"))
        {
            out_dir = nxt;
            i += 1;
        } else if (std.mem.eql(u8, f, "--lib-name")) {
            lib_name = nxt;
            i += 1;
        } else if (std.mem.eql(u8, f, "--report")) {
            report_path = nxt;
            i += 1;
        } else if (std.mem.eql(u8, f, "--zig-bin") or std.mem.eql(u8, f, "--zig")) {
            zig_bin = nxt;
            i += 1;
        } else if (std.mem.eql(u8, f, "--target")) {
            target_triple = nxt;
            i += 1;
        } else if (std.mem.eql(u8, f, "--wasm")) {
            target_triple = "wasm32-freestanding";
        } else if (std.mem.eql(u8, f, "--global-cache-dir")) {
            global_cache_dir = nxt;
            i += 1;
        } else if (std.mem.eql(u8, f, "--local-cache-dir")) {
            local_cache_dir = nxt;
            i += 1;
        } else if (std.mem.eql(u8, f, "--max-sema-checks")) {
            max_sema_checks = nxt;
            i += 1;
        } else if (std.mem.eql(u8, f, "--quiet")) {
            quiet = true;
        } else if (std.mem.eql(u8, f, "--work-dir")) {
            explicit_work_root = nxt;
            i += 1;
        } else if (std.mem.eql(u8, f, "--pure-zig-abi")) {
            pure_zig_abi = true;
        } else if (std.mem.eql(u8, f, "--no-idiomatic-slices")) {
            idiomatic_slices = false;
        } else if (std.mem.eql(u8, f, "--keep-wrappers")) {
            keep_wrappers = true;
        } else if (std.mem.eql(u8, f, "--natural-zig") or std.mem.eql(u8, f, "--no-wrappers")) {
            keep_wrappers = false;
        }
    }

    if (cc_json_path.len == 0 or out_dir.len == 0) return error.MissingCompileCommandsOrOutDir;

    const t0 = std.Io.Clock.awake.now(io);
    const owned_work_root: ?[]u8 = if (explicit_work_root == null)
        try std.fmt.allocPrint(gpa, "/tmp/c2zig_ws_work_{d}", .{@as(u64, @intCast(@max(@as(i96, 1), t0.nanoseconds)))})
    else
        null;
    defer if (owned_work_root) |ow| gpa.free(ow);
    const work_root: []const u8 = explicit_work_root orelse owned_work_root.?;

    try std.Io.Dir.cwd().createDirPath(io, out_dir);
    try std.Io.Dir.cwd().createDirPath(io, work_root);
    defer noteBestEffortErr(std.Io.Dir.cwd().deleteTree(io, work_root));

    var wasm_hdr_dir_opt: ?[]u8 = null;
    defer if (wasm_hdr_dir_opt) |wh| gpa.free(wh);
    if (std.mem.startsWith(u8, target_triple, "wasm32-freestanding")) {
        const wh = try std.fmt.allocPrint(gpa, "{s}/wasm_c_headers", .{work_root});
        wasm_hdr_dir_opt = wh;
        try @import("passes/freestanding_rt.zig").materializeFreestandingC11Headers(io, wh);
    }

    const cc_bytes = try std.Io.Dir.cwd().readFileAlloc(io, cc_json_path, gpa, .limited(32 << 20));
    defer gpa.free(cc_bytes);

    const units = try parseCompileCommands(gpa, cc_bytes);
    defer freeCompileCommandUnits(gpa, units);
    if (units.len == 0) return error.EmptyCompileCommands;

    var mem_mods = try gpa.alloc(WorkspaceModuleMem, units.len);
    var initialized_mods: usize = 0;
    defer {
        for (mem_mods[0..initialized_mods]) |mm| {
            gpa.free(mm.core_code);
            gpa.free(mm.shim_code);
        }
        gpa.free(mem_mods);
    }

    // Step 1: Transpile each `.c` translation unit
    for (units, 0..) |u, idx| {
        const core_out_p = try std.fmt.allocPrint(gpa, "{s}/{s}.zig", .{ out_dir, u.module_stem });
        defer gpa.free(core_out_p);
        const shim_out_p = try std.fmt.allocPrint(gpa, "{s}/{s}_c_abi.zig", .{ out_dir, u.module_stem });
        defer gpa.free(shim_out_p);
        const tu_work_p = try std.fmt.allocPrint(gpa, "{s}/tu_{d}_{s}", .{ work_root, idx, u.module_stem });
        defer gpa.free(tu_work_p);

        var t_args: std.ArrayListUnmanaged([]const u8) = .empty;
        defer t_args.deinit(gpa);
        try t_args.appendSlice(gpa, &.{ "transpile", "--input", u.c_file, "--output", core_out_p, "--work-dir", tu_work_p, "--target", target_triple });
        if (!keep_wrappers) try t_args.append(gpa, "--natural-zig");
        if (zig_bin.len > 0) try t_args.appendSlice(gpa, &.{ "--zig-bin", zig_bin });
        if (global_cache_dir.len > 0) try t_args.appendSlice(gpa, &.{ "--global-cache-dir", global_cache_dir });
        if (local_cache_dir.len > 0) try t_args.appendSlice(gpa, &.{ "--local-cache-dir", local_cache_dir });
        if (max_sema_checks.len > 0) try t_args.appendSlice(gpa, &.{ "--max-sema-checks", max_sema_checks });
        if (idiomatic_slices and !pure_zig_abi) try t_args.append(gpa, "--idiomatic-slices");
        if (pure_zig_abi) {
            try t_args.appendSlice(gpa, &.{ "--pure-zig-abi", "--c-abi-shim-out", shim_out_p });
        }
        for (u.include_dirs) |inc_d| try t_args.appendSlice(gpa, &.{ "-I", inc_d });
        for (u.isystem_dirs) |isys_d| try t_args.appendSlice(gpa, &.{ "-isystem", isys_d });
        if (wasm_hdr_dir_opt) |wh| try t_args.appendSlice(gpa, &.{ "-isystem", wh });
        for (u.defines) |def_s| try t_args.appendSlice(gpa, &.{ "-D", def_s });
        for (u.undefs) |und_s| try t_args.appendSlice(gpa, &.{ "-U", und_s });

        try transpile_fn(gpa, io, transpile_ctx, t_args.items);

        const raw_core = try std.Io.Dir.cwd().readFileAlloc(io, core_out_p, gpa, .limited(64 << 20));
        defer gpa.free(raw_core);
        const core_z = try gpa.dupeSentinel(u8, raw_core, 0);

        const shim_z: [:0]u8 = if (pure_zig_abi) blk_sh: {
            const raw_sh = try std.Io.Dir.cwd().readFileAlloc(io, shim_out_p, gpa, .limited(64 << 20));
            defer gpa.free(raw_sh);
            break :blk_sh try gpa.dupeSentinel(u8, raw_sh, 0);
        } else try gpa.dupeSentinel(u8, "", 0);

        mem_mods[idx] = .{
            .stem = u.module_stem,
            .core_code = core_z,
            .shim_code = shim_z,
        };
        initialized_mods = idx + 1;
    }

    // Step 2: Canonicalize shared header types + link cross-TU extern functions & globals
    var summary = try canonicalizeAndLinkInMemory(gpa, mem_mods);
    defer summary.deinit(gpa);

    // Step 3: Materialize `shared_types.zig`, linked `<stem>.zig`, `root.zig`, `c_abi_bundle.zig`, and `build.zig`
    const shared_p = try std.fmt.allocPrint(gpa, "{s}/shared_types.zig", .{out_dir});
    defer gpa.free(shared_p);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = shared_p, .data = summary.shared_types_code });

    var stems = try gpa.alloc([]const u8, units.len);
    defer gpa.free(stems);
    var total_audit_hits: usize = 0;
    var total_local_vars: usize = 0;

    for (mem_mods, 0..) |mm, idx| {
        stems[idx] = mm.stem;
        const core_out_p = try std.fmt.allocPrint(gpa, "{s}/{s}.zig", .{ out_dir, mm.stem });
        defer gpa.free(core_out_p);
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = core_out_p, .data = mm.core_code });

        const aud = try audit.auditSource(gpa, mm.core_code);
        total_audit_hits += aud.totalHits();
        total_local_vars += try p30_passes.countFnLocalVars(gpa, mm.core_code);
    }

    const root_zig = try generateWorkspaceRootZig(gpa, stems);
    defer gpa.free(root_zig);
    const root_p = try std.fmt.allocPrint(gpa, "{s}/root.zig", .{out_dir});
    defer gpa.free(root_p);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = root_p, .data = root_zig });

    const bundle_zig = try generateCAbiBundleZig(gpa, stems, pure_zig_abi);
    defer gpa.free(bundle_zig);
    const bundle_p = try std.fmt.allocPrint(gpa, "{s}/c_abi_bundle.zig", .{out_dir});
    defer gpa.free(bundle_p);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = bundle_p, .data = bundle_zig });

    const need_libc = summary.unresolved_libc_externs.len > 0 or !pure_zig_abi;
    const build_zig = try generateWorkspaceBuildZig(gpa, lib_name, need_libc);
    defer gpa.free(build_zig);
    const build_p = try std.fmt.allocPrint(gpa, "{s}/build.zig", .{out_dir});
    defer gpa.free(build_p);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = build_p, .data = build_zig });

    const dt_ns = t0.untilNow(io, .awake).nanoseconds;
    const dt_ms: u64 = @intCast(@divTrunc(dt_ns, 1_000_000));
    const shared_sha = sha256Hex(summary.shared_types_code);

    var manifest_buf: std.Io.Writer.Allocating = .init(gpa);
    defer manifest_buf.deinit();
    {
        const mw = &manifest_buf.writer;
        try mw.writeAll("{\n");
        try mw.writeAll("  \"engine\": \"c2zig_workspace_linker\",\n");
        try mw.print("  \"lib_name\": \"{s}\",\n", .{lib_name});
        try mw.print("  \"pure_zig_abi\": {},\n", .{pure_zig_abi});
        try mw.print("  \"translation_units\": {d},\n", .{units.len});
        try mw.print("  \"shared_types_count\": {d},\n", .{summary.shared_type_names.len});
        try mw.print("  \"shared_types_hoisted_instances\": {d},\n", .{summary.shared_types_hoisted_instances});
        try mw.print("  \"shared_types_sha256\": \"{s}\",\n", .{&shared_sha});
        try mw.print("  \"extern_fns_linked\": {d},\n", .{summary.extern_fns_linked});
        try mw.print("  \"extern_vars_linked\": {d},\n", .{summary.extern_vars_linked});
        try mw.print("  \"unresolved_libc_externs_count\": {d},\n", .{summary.unresolved_libc_externs.len});
        try mw.print("  \"total_audit_hits\": {d},\n", .{total_audit_hits});
        try mw.print("  \"total_local_vars\": {d},\n", .{total_local_vars});
        try mw.writeAll("  \"shared_types\": [");
        for (summary.shared_type_names, 0..) |snm, s_i| {
            try mw.print("{s}\"{s}\"", .{ if (s_i > 0) ", " else "", snm });
        }
        try mw.writeAll("],\n  \"units\": [\n");
        for (units, 0..) |u, idx| {
            const c_sha = sha256Hex(mem_mods[idx].core_code);
            try mw.print(
                "    {{\"stem\": \"{s}\", \"c_file\": \"{s}\", \"zig_sha256\": \"{s}\"}}{s}\n",
                .{ u.module_stem, u.c_file, &c_sha, if (idx + 1 < units.len) "," else "" },
            );
        }
        try mw.print("  ],\n  \"elapsed_ms\": {d}\n}}\n", .{dt_ms});
    }

    const ws_manifest_p = try std.fmt.allocPrint(gpa, "{s}/WORKSPACE_MANIFEST.json", .{out_dir});
    defer gpa.free(ws_manifest_p);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = ws_manifest_p, .data = manifest_buf.written() });
    if (report_path.len > 0) {
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = report_path, .data = manifest_buf.written() });
    }

    if (!quiet) {
        var out_buf: [4096]u8 = undefined;
        var stdout_w = std.Io.File.stdout().writer(io, &out_buf);
        try stdout_w.interface.writeAll(manifest_buf.written());
        try stdout_w.interface.flush();
    }
}

test "C33 parseCompileCommands handles arguments array, shell-quoted command, flags, dedup, and stem collisions" {
    const gpa = std.testing.allocator;
    const sample_json =
        \\[
        \\  {
        \\    "directory": "/proj/build",
        \\    "arguments": ["clang", "-O2", "-I../include", "-I", "gen", "-isystem", "/opt/sys", "-DUSE_FAST=1", "-ULEGACY", "-c", "../src/enc/util.c", "-o", "enc_util.o"],
        \\    "file": "../src/enc/util.c"
        \\  },
        \\  {
        \\    "directory": "/proj/build",
        \\    "command": "gcc -I\"../include with space\" -D'NAME=\"demo\"' -c ../src/dec/util.c -o dec_util.o",
        \\    "file": "../src/dec/util.c"
        \\  },
        \\  {
        \\    "directory": "/proj/build",
        \\    "arguments": ["clang", "-c", "../src/enc/util.c"],
        \\    "file": "../src/enc/util.c"
        \\  },
        \\  {
        \\    "directory": "/proj/build",
        \\    "arguments": ["clang++", "-c", "../src/cpp_only.cpp"],
        \\    "file": "../src/cpp_only.cpp"
        \\  }
        \\]
    ;

    const units = try parseCompileCommands(gpa, sample_json);
    defer freeCompileCommandUnits(gpa, units);

    try std.testing.expectEqual(@as(usize, 2), units.len);
    try std.testing.expectEqualStrings("/proj/src/enc/util.c", units[0].c_file);
    try std.testing.expectEqualStrings("enc__util", units[0].module_stem);
    try std.testing.expectEqual(@as(usize, 2), units[0].include_dirs.len);
    try std.testing.expectEqualStrings("/proj/include", units[0].include_dirs[0]);
    try std.testing.expectEqualStrings("/proj/build/gen", units[0].include_dirs[1]);
    try std.testing.expectEqual(@as(usize, 1), units[0].isystem_dirs.len);
    try std.testing.expectEqualStrings("/opt/sys", units[0].isystem_dirs[0]);
    try std.testing.expectEqualStrings("USE_FAST=1", units[0].defines[0]);
    try std.testing.expectEqualStrings("LEGACY", units[0].undefs[0]);

    try std.testing.expectEqualStrings("/proj/src/dec/util.c", units[1].c_file);
    try std.testing.expectEqualStrings("dec__util", units[1].module_stem);
    try std.testing.expectEqualStrings("/proj/include with space", units[1].include_dirs[0]);
    try std.testing.expectEqualStrings("NAME=\"demo\"", units[1].defines[0]);
}

test "C33 canonicalizeAndLinkInMemory deduplicates shared structs, isolates conflicting private structs, and links cross-TU slices & globals" {
    const gpa = std.testing.allocator;

    const tu_a_core: [:0]u8 = try gpa.dupeSentinel(
        u8,
        \\pub fn C2zCPtrConst(comptime T: type) type {
        \\    return [*c]const T;
        \\}
        \\pub const Vec2 = struct {
        \\    x: i32 = 0,
        \\    y: i32 = 0,
        \\};
        \\pub const PrivScratch = struct {
        \\    tag: i32 = 1,
        \\};
        \\pub var g_counter: i32 = 0;
        \\pub fn vecAdd(a: Vec2, b: Vec2) Vec2 {
        \\    g_counter += 1;
        \\    return .{ .x = a.x + b.x, .y = a.y + b.y };
        \\}
        \\pub fn sumSlice(buf: []const u8) i32 {
        \\    var acc: i32 = 0;
        \\    for (buf) |b| acc += b;
        \\    return acc;
        \\}
    ,
        0,
    );
    const tu_a_shim: [:0]u8 = try gpa.dupeSentinel(
        u8,
        \\const __core = @import("math_ops.zig");
        \\pub export fn vec_add(a: __core.Vec2, b: __core.Vec2) callconv(.c) __core.Vec2 {
        \\    return __core.vecAdd(a, b);
        \\}
        \\pub export fn sum_slice(buf: [*c]const u8, len: usize) callconv(.c) i32 {
        \\    return __core.sumSlice(buf[0..len]);
        \\}
    ,
        0,
    );

    const tu_b_core: [:0]u8 = try gpa.dupeSentinel(
        u8,
        \\pub fn C2zCPtrConst(comptime T: type) type {
        \\    return [*c]const T;
        \\}
        \\fn c2zExtSym(comptime Params: []const type, comptime R: type, comptime nm: [:0]const u8) *const fn () callconv(.c) void {
        \\    _ = Params;
        \\    _ = R;
        \\    _ = nm;
        \\    unreachable;
        \\}
        \\fn c2zExtVar(comptime T: type, comptime nm: [:0]const u8) *T {
        \\    return @extern(*T, .{ .name = nm });
        \\}
        \\pub const Vec2 = struct {
        \\    x: i32 = 0,
        \\    y: i32 = 0,
        \\};
        \\pub const PrivScratch = struct {
        \\    wide_x: f64 = 0.0,
        \\    wide_y: f64 = 0.0,
        \\};
        \\const c2z_ev_g_counter = c2zExtVar(i32, "g_counter");
        \\pub const vecAdd = c2zExtSym(&.{Vec2, Vec2}, Vec2, "vec_add");
        \\pub const sumSlice = c2zExtSym(&.{C2zCPtrConst(u8), usize}, i32, "sum_slice");
        \\pub fn runPipeline(p: Vec2, raw: C2zCPtrConst(u8), n: usize) i32 {
        \\    const q = vecAdd(p, .{ .x = 3, .y = 4 });
        \\    return q.x + q.y + sumSlice(raw, n) + c2z_ev_g_counter.*;
        \\}
    ,
        0,
    );
    const tu_b_shim: [:0]u8 = try gpa.dupeSentinel(u8, "", 0);

    var mods = [_]WorkspaceModuleMem{
        .{ .stem = "math_ops", .core_code = tu_a_core, .shim_code = tu_a_shim },
        .{ .stem = "pipeline", .core_code = tu_b_core, .shim_code = tu_b_shim },
    };
    defer {
        for (mods) |mm| {
            gpa.free(mm.core_code);
            gpa.free(mm.shim_code);
        }
    }

    var res = try canonicalizeAndLinkInMemory(gpa, &mods);
    defer res.deinit(gpa);

    // Vec2 hoisted to shared_types.zig; conflicting PrivScratch kept strictly per-TU!
    try std.testing.expectEqual(@as(usize, 1), res.shared_type_names.len);
    try std.testing.expectEqualStrings("Vec2", res.shared_type_names[0]);
    try std.testing.expectEqual(@as(usize, 2), res.shared_types_hoisted_instances);
    try std.testing.expectEqual(@as(usize, 2), res.extern_fns_linked);
    try std.testing.expectEqual(@as(usize, 1), res.extern_vars_linked);
    try std.testing.expectEqual(@as(usize, 0), res.unresolved_libc_externs.len);

    try std.testing.expect(std.mem.indexOf(u8, mods[0].core_code, "pub const Vec2 = @import(\"shared_types.zig\").Vec2;") != null);
    try std.testing.expect(std.mem.indexOf(u8, mods[1].core_code, "pub const Vec2 = @import(\"shared_types.zig\").Vec2;") != null);
    try std.testing.expect(std.mem.indexOf(u8, mods[0].core_code, "tag: i32 = 1") != null);
    try std.testing.expect(std.mem.indexOf(u8, mods[1].core_code, "wide_x: f64 = 0.0") != null);
    try std.testing.expect(std.mem.indexOf(u8, mods[1].core_code, "c2zExtSym") == null);
    try std.testing.expect(std.mem.indexOf(u8, mods[1].core_code, "c2zExtVar") == null);
    try std.testing.expect(std.mem.indexOf(u8, mods[1].core_code, "@import(\"math_ops.zig\").vecAdd") != null);
    try std.testing.expect(std.mem.indexOf(u8, mods[1].core_code, "@import(\"math_ops.zig\").sumSlice") != null);
    try std.testing.expect(std.mem.indexOf(u8, mods[1].core_code, "&@import(\"math_ops.zig\").g_counter") != null);
}
