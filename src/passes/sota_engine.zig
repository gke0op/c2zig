//! smelt_sota.zig — Deterministic, Assayer-Sound `std.zig.Ast` & `Ast.Render.Fixups` SOTA Smelter
//!
//! 100%-deterministic AST transformation & delta-debugging engine for `c2zig`:
//!   0. `eliminateDeadAddrDiscards` & `liftCIntTypes`: Strips redundant `zig translate-c` `_ = &x;`
//!      address discards (`N14`) and lifts ABI-invariant C integer aliases (`c_short`/`c_int`/`c_uint`/
//!      `c_longlong`/`c_long` -> `i16`/`i32`/`u32`/`i64`/`isize`, `N01`) outside `extern`/`export` signatures.
//!   1. `promoteVarDeclAsInit`: Rewrites untyped `const/var X = @as(T, E);` -> `const/var X: T = E;`
//!      via `Ast.fullVarDecl`, preserving exact static types while eliminating `#define` & local `@as`.
//!   2. `peelSandwichesAndCastChainsFixups`: Uses `std.zig.Ast.Render.Fixups`
//!      (`replace_nodes_with_string` + canonical `Ast.renderAlloc`) with frozen-tree recursive
//!      bisection (`ddmin`) under strict Assayer `peel_probe` signedness invariants:
//!        - `@bitCast` and `@truncate` are NEVER peeled off runtime variables (only off non-negative
//!          compile-time literals), preventing signed/unsigned comparison or bit-width shifts.
//!        - `@as(T, @bitCast/@truncate/@intCast(...))` is ONLY peeled when `@as` sits directly in an
//!          explicitly-typed `var_decl` or `return` sink, never inside relational or binary operators
//!          where Zig peer type resolution could alter the inferred target type.
//!        - Collapses Aro verbose `NULL` pointer checks (`@as(?*anyopaque, @ptrCast(...(p))) == @as(?*anyopaque, null)` -> `p == null`)
//!          and value-preserving `@as` / `@intCast` / `@floatCast` chains up to depth 6.
//!   3. `peelWrappingArithmetic`: Upgrades provably overflow-free `+%`/`-%`/`*%`/`+=%`/`-=%`/`*=%`
//!      (`N15`) to checked `+`/`-`/`*`/`+=`/`-=`/`*=` via recursive bisection under live `ReleaseSafe`
//!      C-ABI differential test execution + 6-target Sema.
//!   4. `demoteVarsAndCanonicalizeLoops`: In-RAM AST mutation pre-filtered `var` -> `const` (`N10`)
//!      demotion + canonical C index loop `var i: usize = 0; while (i < n) : (i += 1)` ->
//!      `for (0..n) |i|` (`N13`) lifting.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");
const canon_v06 = @import("ast_canonicalizer.zig");

pub const GateMode = enum {
    fast_sema,
    full_release_safe_abi,
};

pub const GateVerdict = enum {
    pass,
    syntax_reject,
    audit_regression,
    sema_or_build_fail,
    abi_or_overflow_trap,
    cross_target_fail,
};

pub const GateFn = *const fn (ctx: *anyopaque, candidate_core: [:0]const u8, mode: GateMode) GateVerdict;

pub const SotaConfig = struct {
    batch_size: usize = 32,
    max_rounds: usize = 1,
    max_sema_checks: usize = 0, // 0 = unlimited unless zero_sema_budget is set; >0 caps speculative bisection Sema subprocesses
    zero_sema_budget: bool = false,
    skip_initial_gate: bool = false,
    require_hard_zero_gates: bool = true,
    fast_equals_full_abi: bool = false,
    enable_dead_discard_peel: bool = true,
    enable_c_int_type_lift: bool = true,
    enable_var_as_promotion: bool = true,
    enable_cast_chain_and_sandwich_peel: bool = true,
    enable_wrapping_op_peel: bool = true,
    enable_var_and_loop_lift: bool = true,
    enable_var_demote_in_ram: bool = true,
};

pub const SotaReport = struct {
    source: [:0]u8,
    initial_bytes: usize,
    final_bytes: usize,
    initial_audit: audit.AuditSummary,
    final_audit: audit.AuditSummary,
    dead_discards_peeled: usize = 0,
    c_int_types_lifted: usize = 0,
    var_as_promoted: usize = 0,
    fixup_casts_collapsed: usize = 0,
    wrapping_ops_peeled: usize = 0,
    vars_and_loops_lifted: usize = 0,
    in_ram_ast_checks: usize = 0,
    in_ram_rejects: usize = 0,
    fast_sema_invocations: usize = 0,
    full_abi_invocations: usize = 0,
    rounds_run: usize = 0,

    pub fn deinit(self: *SotaReport, gpa: Allocator) void {
        gpa.free(self.source);
        self.* = undefined;
    }
};

pub const Span = struct {
    start: usize,
    end: usize,
};

pub const SpanEdit = struct {
    start: usize,
    end: usize,
    replacement: []const u8,
};

const FixupAction = union(enum) {
    node: Ast.Node.Index,
    str: []const u8,
};

const FixupCandidate = struct {
    target_node: Ast.Node.Index,
    span: Span,
    action: FixupAction,
};

const EngineStats = struct {
    in_ram_ast_checks: usize = 0,
    in_ram_rejects: usize = 0,
    fast_sema_invocations: usize = 0,
    full_abi_invocations: usize = 0,

    fn recordGate(self: *EngineStats, mode: GateMode) void {
        switch (mode) {
            .fast_sema => self.fast_sema_invocations += 1,
            .full_release_safe_abi => self.full_abi_invocations += 1,
        }
    }

    fn semaBudgetExhausted(self: *const EngineStats, cfg: SotaConfig) bool {
        return cfg.zero_sema_budget or (cfg.max_sema_checks > 0 and (self.fast_sema_invocations + self.full_abi_invocations) >= cfg.max_sema_checks);
    }
};

fn nodeSpan(tree: *const Ast, node: Ast.Node.Index) Span {
    const first_t = tree.firstToken(node);
    const last_t = tree.lastToken(node);
    const s = tree.tokenStart(first_t);
    const e = tree.tokenStart(last_t) + tree.tokenSlice(last_t).len;
    return .{ .start = s, .end = e };
}

fn tokenSpan(tree: *const Ast, tok: Ast.TokenIndex) Span {
    const s = tree.tokenStart(tok);
    return .{ .start = s, .end = s + tree.tokenSlice(tok).len };
}

fn isAtomicExpr(tree: *const Ast, node: Ast.Node.Index) bool {
    return switch (tree.nodeTag(node)) {
        .identifier,
        .number_literal,
        .char_literal,
        .string_literal,
        .enum_literal,
        .field_access,
        .call_one,
        .call_one_comma,
        .call,
        .call_comma,
        .builtin_call_two,
        .builtin_call_two_comma,
        .builtin_call,
        .builtin_call_comma,
        .grouped_expression,
        .array_access,
        .unwrap_optional,
        .deref,
        => true,
        else => false,
    };
}

fn unwrapGrouped(tree: *const Ast, start_node: Ast.Node.Index) Ast.Node.Index {
    var cur = start_node;
    while (tree.nodeTag(cur) == .grouped_expression) {
        cur = tree.nodeData(cur).node_and_token[0];
    }
    return cur;
}

const BuiltinCallView = struct {
    name: []const u8,
    params: []const Ast.Node.Index,
};

fn viewBuiltinCall(tree: *const Ast, buf: *[2]Ast.Node.Index, node: Ast.Node.Index) ?BuiltinCallView {
    const params = tree.*.builtinCallParams(buf, node) orelse return null;
    const tok = tree.nodeMainToken(node);
    return .{ .name = tree.*.tokenSlice(tok), .params = params };
}

fn isNonNegLiteral(tree: *const Ast, node: Ast.Node.Index) bool {
    const u = unwrapGrouped(tree, node);
    return switch (tree.nodeTag(u)) {
        .number_literal, .char_literal => true,
        else => false,
    };
}

fn isPeerTypeSensitiveBuiltin(tree: *const Ast, node: Ast.Node.Index) bool {
    const u = unwrapGrouped(tree, node);
    var buf: [2]Ast.Node.Index = undefined;
    const bc = viewBuiltinCall(tree, &buf, u) orelse return false;
    return std.mem.eql(u8, bc.name, "@bitCast") or
        std.mem.eql(u8, bc.name, "@truncate") or
        std.mem.eql(u8, bc.name, "@intCast") or
        std.mem.eql(u8, bc.name, "@floatCast") or
        std.mem.eql(u8, bc.name, "@floatFromInt") or
        std.mem.eql(u8, bc.name, "@splat");
}

/// Sound single-layer cast peel respecting Assayer `peel_probe`:
/// - `@bitCast` and `@truncate` only peel when their argument is a non-negative literal (`3`, `'a'`, `0xFF`).
/// - `@as(T, inner)` only peels an un-typed peer-inferred builtin (`@bitCast`, `@truncate`, `@intCast`)
///   when `allow_peer_sink` is true (i.e., the outermost expression sits directly in an explicitly-typed
///   `var_decl` or `return` statement), NEVER inside `<`, `>`, `==`, or binary arithmetic!
fn peelSingleCastLayerSound(tree: *const Ast, node: Ast.Node.Index, allow_peer_sink: bool) ?Ast.Node.Index {
    const u = unwrapGrouped(tree, node);
    var buf: [2]Ast.Node.Index = undefined;
    const bc = viewBuiltinCall(tree, &buf, u) orelse return null;
    if (std.mem.eql(u8, bc.name, "@as")) {
        if (bc.params.len == 2) {
            const inner = unwrapGrouped(tree, bc.params[1]);
            if (!allow_peer_sink and isPeerTypeSensitiveBuiltin(tree, inner)) {
                return null;
            }
            return inner;
        }
    } else if (std.mem.eql(u8, bc.name, "@intCast") or
        std.mem.eql(u8, bc.name, "@floatCast"))
    {
        if (bc.params.len == 1) {
            const inner = unwrapGrouped(tree, bc.params[0]);
            if (!allow_peer_sink and isPeerTypeSensitiveBuiltin(tree, inner)) {
                return null;
            }
            return inner;
        }
    } else if (std.mem.eql(u8, bc.name, "@truncate") or
        std.mem.eql(u8, bc.name, "@bitCast") or
        std.mem.eql(u8, bc.name, "@floatFromInt"))
    {
        if (bc.params.len == 1) {
            const inner = unwrapGrouped(tree, bc.params[0]);
            if (isNonNegLiteral(tree, inner)) return inner;
        }
    }
    return null;
}

fn markUnwrappedSubexpr(mask: []bool, tree: *const Ast, n: Ast.Node.Index) void {
    mask[@intFromEnum(n)] = true;
    const u = unwrapGrouped(tree, n);
    mask[@intFromEnum(u)] = true;
}

/// Marks direct operands of width-sensitive arithmetic, shift, negation, and bit-not operators
/// (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`, unary `-`, `~`) where stripping `@as(WideT, narrow_var)`
/// down to `narrow_var` could evaluate `i16 * i16` in narrow precision before widening (`q15_mul_rnd`!).
fn buildWideningArithOperandMask(alloc: Allocator, tree: *const Ast) ![]bool {
    const mask = try alloc.alloc(bool, tree.nodes.len);
    @memset(mask, false);
    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const node: Ast.Node.Index = @enumFromInt(ni);
        switch (tree.nodeTag(node)) {
            .add,
            .add_wrap,
            .add_sat,
            .sub,
            .sub_wrap,
            .sub_sat,
            .mul,
            .mul_wrap,
            .mul_sat,
            .div,
            .mod,
            .shl,
            .shl_sat,
            .shr,
            => {
                const lhs, const rhs = tree.nodeData(node).node_and_node;
                markUnwrappedSubexpr(mask, tree, lhs);
                markUnwrappedSubexpr(mask, tree, rhs);
            },
            .negation,
            .negation_wrap,
            .bit_not,
            => {
                const sub = tree.nodeData(node).node;
                markUnwrappedSubexpr(mask, tree, sub);
            },
            else => {},
        }
    }
    return mask;
}

fn isAsBuiltinCall(tree: *const Ast, node: Ast.Node.Index) bool {
    const u = unwrapGrouped(tree, node);
    var bbuf: [2]Ast.Node.Index = undefined;
    const bc = viewBuiltinCall(tree, &bbuf, u) orelse return false;
    return std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2;
}

fn asBuiltinTypeSlice(tree: *const Ast, node: Ast.Node.Index) ?[]const u8 {
    const u = unwrapGrouped(tree, node);
    var bbuf: [2]Ast.Node.Index = undefined;
    const bc = viewBuiltinCall(tree, &bbuf, u) orelse return null;
    if (!std.mem.eql(u8, bc.name, "@as") or bc.params.len != 2) return null;
    return std.mem.trim(u8, tree.getNodeSource(bc.params[0]), " \t\r\n");
}

fn exprHasExplicitType(tree: *const Ast, node: Ast.Node.Index, target_ty: []const u8) bool {
    const u = unwrapGrouped(tree, node);
    if (asBuiltinTypeSlice(tree, u)) |ty| {
        return std.mem.eql(u8, ty, target_ty);
    }
    return switch (tree.nodeTag(u)) {
        .add,
        .add_wrap,
        .add_sat,
        .sub,
        .sub_wrap,
        .sub_sat,
        .mul,
        .mul_wrap,
        .mul_sat,
        .div,
        .mod,
        .bit_or,
        .bit_and,
        .bit_xor,
        => blk: {
            const lhs, const rhs = tree.nodeData(u).node_and_node;
            const l_has = exprHasExplicitType(tree, lhs, target_ty);
            const r_has = exprHasExplicitType(tree, rhs, target_ty);
            break :blk (l_has and (r_has or isNonNegLiteral(tree, rhs))) or
                (r_has and isNonNegLiteral(tree, lhs));
        },
        else => false,
    };
}

/// Marks `@as(T, lit)` operands of binary arithmetic, bitwise, or comparison operators
/// whose peer operand does NOT have explicit type `T` (Opus Assayer Probe 2:
/// `const r: u32 = x * @as(u32, 2);` where `x: u8`). Stripping `@as(u32, 2)` there
/// would drop peer widening and evaluate `x * 2` in `u8` precision!
fn buildUnanchoredPeerLiteralMask(alloc: Allocator, tree: *const Ast) ![]bool {
    const mask = try alloc.alloc(bool, tree.nodes.len);
    @memset(mask, false);
    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const node: Ast.Node.Index = @enumFromInt(ni);
        switch (tree.nodeTag(node)) {
            .add,
            .add_wrap,
            .add_sat,
            .sub,
            .sub_wrap,
            .sub_sat,
            .mul,
            .mul_wrap,
            .mul_sat,
            .div,
            .mod,
            .bit_or,
            .bit_and,
            .bit_xor,
            .equal_equal,
            .bang_equal,
            .less_than,
            .less_or_equal,
            .greater_than,
            .greater_or_equal,
            => {
                const lhs, const rhs = tree.nodeData(node).node_and_node;
                if (asBuiltinTypeSlice(tree, lhs)) |lty| {
                    if (!exprHasExplicitType(tree, rhs, lty)) {
                        markUnwrappedSubexpr(mask, tree, lhs);
                    }
                }
                if (asBuiltinTypeSlice(tree, rhs)) |rty| {
                    if (!exprHasExplicitType(tree, lhs, rty)) {
                        markUnwrappedSubexpr(mask, tree, rhs);
                    }
                }
            },
            else => {},
        }
    }
    return mask;
}

fn buildExplicitTypedSinkMask(alloc: Allocator, tree: *const Ast) ![]bool {
    const mask = try alloc.alloc(bool, tree.nodes.len);
    @memset(mask, false);
    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const node: Ast.Node.Index = @enumFromInt(ni);
        if (tree.fullVarDecl(node)) |vd| {
            if (vd.ast.type_node != .none) {
                if (vd.ast.init_node.unwrap()) |init_n| {
                    const u = unwrapGrouped(tree, init_n);
                    mask[@intFromEnum(init_n)] = true;
                    mask[@intFromEnum(u)] = true;
                }
            }
        } else if (tree.nodeTag(node) == .@"return") {
            if (tree.nodeData(node).opt_node.unwrap()) |ret_n| {
                const u = unwrapGrouped(tree, ret_n);
                mask[@intFromEnum(ret_n)] = true;
                mask[@intFromEnum(u)] = true;
            }
        }
    }
    return mask;
}

const ScalarTypeInfo = struct {
    bits: u16,
    is_signed_int: bool,
    is_unsigned_int: bool,
};

fn classifyScalarType(raw_ty: []const u8) ?ScalarTypeInfo {
    const ty = std.mem.trim(u8, raw_ty, " \t\r\n");
    if (std.mem.eql(u8, ty, "i8") or std.mem.eql(u8, ty, "c_char")) return .{ .bits = 8, .is_signed_int = true, .is_unsigned_int = false };
    if (std.mem.eql(u8, ty, "u8")) return .{ .bits = 8, .is_signed_int = false, .is_unsigned_int = true };
    if (std.mem.eql(u8, ty, "i16") or std.mem.eql(u8, ty, "c_short")) return .{ .bits = 16, .is_signed_int = true, .is_unsigned_int = false };
    if (std.mem.eql(u8, ty, "u16") or std.mem.eql(u8, ty, "c_ushort")) return .{ .bits = 16, .is_signed_int = false, .is_unsigned_int = true };
    if (std.mem.eql(u8, ty, "i32") or std.mem.eql(u8, ty, "c_int")) return .{ .bits = 32, .is_signed_int = true, .is_unsigned_int = false };
    if (std.mem.eql(u8, ty, "u32") or std.mem.eql(u8, ty, "c_uint")) return .{ .bits = 32, .is_signed_int = false, .is_unsigned_int = true };
    if (std.mem.eql(u8, ty, "f32")) return .{ .bits = 32, .is_signed_int = false, .is_unsigned_int = false };
    if (std.mem.eql(u8, ty, "i64") or std.mem.eql(u8, ty, "isize") or std.mem.eql(u8, ty, "ptrdiff_t") or std.mem.eql(u8, ty, "c_long") or std.mem.eql(u8, ty, "c_longlong")) {
        return .{ .bits = 64, .is_signed_int = true, .is_unsigned_int = false };
    }
    if (std.mem.eql(u8, ty, "u64") or std.mem.eql(u8, ty, "usize") or std.mem.eql(u8, ty, "c_ulong") or std.mem.eql(u8, ty, "c_ulonglong")) {
        return .{ .bits = 64, .is_signed_int = false, .is_unsigned_int = true };
    }
    if (std.mem.eql(u8, ty, "f64")) return .{ .bits = 64, .is_signed_int = false, .is_unsigned_int = false };
    return null;
}

fn inferSimpleExprType(tree: *const Ast, raw_n: Ast.Node.Index, known_tys: *const std.StringHashMapUnmanaged([]const u8), depth: usize) ?[]const u8 {
    if (depth > 8) return null;
    const u = unwrapGrouped(tree, raw_n);
    switch (tree.nodeTag(u)) {
        .identifier => return known_tys.get(tree.getNodeSource(u)),
        .negation, .negation_wrap => {
            const sub = tree.nodeData(u).node;
            return inferSimpleExprType(tree, sub, known_tys, depth + 1) orelse "i32";
        },
        .add, .add_wrap, .add_sat, .sub, .sub_wrap, .sub_sat, .mul, .mul_wrap, .mul_sat, .div, .mod, .bit_and, .bit_or, .bit_xor, .shl, .shl_sat, .shr => {
            const lhs, const rhs = tree.nodeData(u).node_and_node;
            if (inferSimpleExprType(tree, lhs, known_tys, depth + 1)) |lt| return lt;
            return inferSimpleExprType(tree, rhs, known_tys, depth + 1);
        },
        .array_access => {
            const arr_n, _ = tree.nodeData(u).node_and_node;
            const aty_raw = inferSimpleExprType(tree, arr_n, known_tys, depth + 1) orelse return null;
            const aty = std.mem.trim(u8, aty_raw, " \t\r\n");
            if (std.mem.startsWith(u8, aty, "[]const ")) return std.mem.trim(u8, aty[8..], " \t\r\n");
            if (std.mem.startsWith(u8, aty, "[]")) return std.mem.trim(u8, aty[2..], " \t\r\n");
            if (std.mem.startsWith(u8, aty, "[*c]const ")) return std.mem.trim(u8, aty[10..], " \t\r\n");
            if (std.mem.startsWith(u8, aty, "[*c]")) return std.mem.trim(u8, aty[4..], " \t\r\n");
            if (std.mem.startsWith(u8, aty, "[*:0]const ")) return std.mem.trim(u8, aty[11..], " \t\r\n");
            if (std.mem.startsWith(u8, aty, "[*:0]")) return std.mem.trim(u8, aty[5..], " \t\r\n");
            return null;
        },
        else => {
            if (asBuiltinTypeSlice(tree, u)) |as_ty| return as_ty;
            return null;
        },
    }
}

const FnNodeBucket = struct {
    decl: Ast.Node.Index,
    first: Ast.TokenIndex,
    last: Ast.TokenIndex,
    nodes: std.ArrayListUnmanaged(Ast.Node.Index) = .empty,
};

fn findEnclosingFnBucketIdx(buckets: []const FnNodeBucket, tok: Ast.TokenIndex) ?usize {
    var lo: usize = 0;
    var hi: usize = buckets.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        if (buckets[mid].last < tok) {
            lo = mid + 1;
        } else if (buckets[mid].first > tok) {
            hi = mid;
        } else {
            return mid;
        }
    }
    return null;
}

fn buildSortedFnNodeBuckets(alloc: Allocator, tree: *const Ast) ![]FnNodeBucket {
    var list: std.ArrayListUnmanaged(FnNodeBucket) = .empty;
    for (tree.rootDecls()) |rdecl| {
        if (tree.nodeTag(rdecl) != .fn_decl) continue;
        try list.append(alloc, .{
            .decl = rdecl,
            .first = tree.firstToken(rdecl),
            .last = tree.lastToken(rdecl),
        });
    }
    const buckets = try list.toOwnedSlice(alloc);
    if (buckets.len == 0) return buckets;
    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const n: Ast.Node.Index = @enumFromInt(ni);
        const nf = tree.firstToken(n);
        if (findEnclosingFnBucketIdx(buckets, nf)) |bidx| {
            if (tree.lastToken(n) <= buckets[bidx].last) {
                try buckets[bidx].nodes.append(alloc, n);
            }
        }
    }
    return buckets;
}

/// Pre-filters unsound cast-chain peels in RAM without burning `zig build-obj` Sema bisections:
/// 1. Cross-width `@bitCast(@as(isize|usize|i64|u64|i8, narrow_or_untyped_expr))` where peeling `@as` mismatches bit-width.
/// 2. Runtime shift RHS `x << @intCast(r)` / `x >> @intCast(r)`.
/// 3. Signed `@intCast(signed_expr)` inside `arr[@intCast(i)]`, slices, or `@as(UnsignedT, @intCast(i))`.
/// 4. Pointer-offset `ptr +/- @as(usize, @intCast(...))` where binary `+`/`-` gives `@intCast` no result type.
fn buildUnsoundCastPeelMask(alloc: Allocator, tree: *const Ast) ![]bool {
    const mask = try alloc.alloc(bool, tree.nodes.len);
    @memset(mask, false);

    var root_tys: std.StringHashMapUnmanaged([]const u8) = .empty;
    var const_syms: std.StringHashMapUnmanaged(void) = .empty;
    var variadic_arity: std.StringHashMapUnmanaged(usize) = .empty;
    var fn_param_tys: std.StringHashMapUnmanaged([]const []const u8) = .empty;
    for (tree.rootDecls()) |rdecl| {
        if (tree.fullVarDecl(rdecl)) |rvd| {
            const ntok = rvd.ast.mut_token + 1;
            if (tree.tokenTag(ntok) == .identifier) {
                const rnm = tree.tokenSlice(ntok);
                if (tree.tokenTag(rvd.ast.mut_token) == .keyword_const) {
                    try const_syms.put(alloc, rnm, {});
                } else if (rvd.ast.type_node.unwrap()) |tn| {
                    try root_tys.put(alloc, rnm, std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n"));
                }
            }
        } else {
            const pnode = switch (tree.nodeTag(rdecl)) {
                .fn_decl => tree.nodeData(rdecl).node_and_node[0],
                .fn_proto, .fn_proto_simple, .fn_proto_one, .fn_proto_multi => rdecl,
                else => continue,
            };
            var rfbuf: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&rfbuf, pnode)) |rfp| {
                if (rfp.name_token) |rnt| {
                    var rpit = rfp.iterate(tree);
                    var pidx: usize = 0;
                    var plist: std.ArrayListUnmanaged([]const u8) = .empty;
                    while (rpit.next()) |rpm| {
                        if (rpm.type_expr) |pte| {
                            pidx += 1;
                            try plist.append(alloc, std.mem.trim(u8, tree.getNodeSource(pte), " \t\r\n"));
                        }
                    }
                    const fn_nm_s = tree.tokenSlice(rnt);
                    try fn_param_tys.put(alloc, fn_nm_s, try plist.toOwnedSlice(alloc));
                    var ptk = rfp.ast.fn_token;
                    const plast = tree.lastToken(pnode);
                    while (ptk <= plast) : (ptk += 1) {
                        if (tree.tokenTag(ptk) == .ellipsis3) {
                            try variadic_arity.put(alloc, fn_nm_s, pidx);
                            break;
                        }
                    }
                }
            }
        }
    }

    const scanNodeWithTypes = struct {
        fn markSignedAsRec(t: *const Ast, m: []bool, sub_n: Ast.Node.Index, depth: usize) void {
            if (depth > 48 or sub_n == .root) return;
            const u = unwrapGrouped(t, sub_n);
            var bb_r: [2]Ast.Node.Index = undefined;
            if (viewBuiltinCall(t, &bb_r, u)) |bc_r| {
                if (std.mem.eql(u8, bc_r.name, "@as") and bc_r.params.len == 2) {
                    const sty = std.mem.trim(u8, t.getNodeSource(bc_r.params[0]), " \t\r\n");
                    if (classifyScalarType(sty)) |sci| {
                        if (sci.is_signed_int) {
                            markUnwrappedSubexpr(m, t, sub_n);
                        }
                    }
                    markSignedAsRec(t, m, bc_r.params[1], depth + 1);
                    return;
                }
                for (bc_r.params) |bp| markSignedAsRec(t, m, bp, depth + 1);
                return;
            }
            switch (t.nodeTag(u)) {
                .negation, .negation_wrap, .bit_not => markSignedAsRec(t, m, t.nodeData(u).node, depth + 1),
                .add, .add_wrap, .add_sat, .sub, .sub_wrap, .sub_sat, .mul, .mul_wrap, .mul_sat, .div, .mod, .bit_and, .bit_or, .bit_xor, .shl, .shl_sat, .shr => {
                    const l, const r = t.nodeData(u).node_and_node;
                    markSignedAsRec(t, m, l, depth + 1);
                    markSignedAsRec(t, m, r, depth + 1);
                },
                .@"if" => {
                    if (t.fullIf(u)) |fif_r| {
                        markSignedAsRec(t, m, fif_r.ast.then_expr, depth + 1);
                        if (fif_r.ast.else_expr.unwrap()) |er| markSignedAsRec(t, m, er, depth + 1);
                    }
                },
                else => {},
            }
        }

        fn scan(t: *const Ast, m: []bool, node: Ast.Node.Index, ktys: *const std.StringHashMapUnmanaged([]const u8), fp_tys: *const std.StringHashMapUnmanaged([]const []const u8)) void {
            var bb: [2]Ast.Node.Index = undefined;
            if (viewBuiltinCall(t, &bb, node)) |bc| {
                if (std.mem.eql(u8, bc.name, "@bitCast") and bc.params.len == 1) {
                    const arg = bc.params[0];
                    const u_arg = unwrapGrouped(t, arg);
                    var allow_arg_peel = isNonNegLiteral(t, u_arg);
                    if (!allow_arg_peel) {
                        var abb: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(t, &abb, u_arg)) |abc| {
                            if (std.mem.eql(u8, abc.name, "@as") and abc.params.len == 2) {
                                const t_as = std.mem.trim(u8, t.getNodeSource(abc.params[0]), " \t\r\n");
                                if (classifyScalarType(t_as)) |ci_as| {
                                    if (inferSimpleExprType(t, abc.params[1], ktys, 0)) |t_in| {
                                        if (classifyScalarType(t_in)) |ci_in| {
                                            if (ci_as.bits == ci_in.bits) allow_arg_peel = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if (!allow_arg_peel) {
                        markUnwrappedSubexpr(m, t, arg);
                        switch (t.nodeTag(u_arg)) {
                            .negation, .negation_wrap, .bit_not => {
                                markUnwrappedSubexpr(m, t, t.nodeData(u_arg).node);
                            },
                            else => {},
                        }
                    }
                } else if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
                    const t_as = std.mem.trim(u8, t.getNodeSource(bc.params[0]), " \t\r\n");
                    const u_in = unwrapGrouped(t, bc.params[1]);
                    var ibb: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(t, &ibb, u_in)) |ibc| {
                        if (std.mem.eql(u8, ibc.name, "@floatCast") and ibc.params.len == 1 and !isNonNegLiteral(t, ibc.params[0])) {
                            markUnwrappedSubexpr(m, t, bc.params[1]);
                        } else if (std.mem.eql(u8, ibc.name, "@truncate") and ibc.params.len == 1 and !isNonNegLiteral(t, ibc.params[0])) {
                            markUnwrappedSubexpr(m, t, ibc.params[0]);
                            if (classifyScalarType(t_as)) |ci_tr| {
                                if (ci_tr.is_signed_int) {
                                    markSignedAsRec(t, m, ibc.params[0], 0);
                                }
                            }
                        } else if (std.mem.eql(u8, ibc.name, "@intCast") and ibc.params.len == 1) {
                            if (classifyScalarType(t_as)) |ci_as| {
                                if (ci_as.is_unsigned_int) {
                                    const sub_ty = inferSimpleExprType(t, ibc.params[0], ktys, 0);
                                    const sub_signed = if (sub_ty) |st| (if (classifyScalarType(st)) |sci| sci.is_signed_int else true) else !isNonNegLiteral(t, ibc.params[0]);
                                    if (sub_signed) markUnwrappedSubexpr(m, t, bc.params[1]);
                                }
                            }
                        }
                    }
                } else if ((std.mem.eql(u8, bc.name, "@ptrCast") or std.mem.eql(u8, bc.name, "@alignCast") or std.mem.eql(u8, bc.name, "@constCast")) and bc.params.len == 1) {
                    const u_p = unwrapGrouped(t, bc.params[0]);
                    var abb_p: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(t, &abb_p, u_p)) |abc_p| {
                        if (std.mem.eql(u8, abc_p.name, "@as") and abc_p.params.len == 2) {
                            var cur_in = unwrapGrouped(t, abc_p.params[1]);
                            var depth_p: usize = 0;
                            while (depth_p < 4) : (depth_p += 1) {
                                var ibb_p: [2]Ast.Node.Index = undefined;
                                const ibc_p = viewBuiltinCall(t, &ibb_p, cur_in) orelse break;
                                if (std.mem.eql(u8, ibc_p.name, "@ptrCast") or
                                    std.mem.eql(u8, ibc_p.name, "@intCast") or
                                    std.mem.eql(u8, ibc_p.name, "@floatCast") or
                                    std.mem.eql(u8, ibc_p.name, "@bitCast") or
                                    std.mem.eql(u8, ibc_p.name, "@truncate"))
                                {
                                    markUnwrappedSubexpr(m, t, node);
                                    markUnwrappedSubexpr(m, t, bc.params[0]);
                                    break;
                                }
                                if ((std.mem.eql(u8, ibc_p.name, "@alignCast") or std.mem.eql(u8, ibc_p.name, "@constCast")) and ibc_p.params.len == 1) {
                                    cur_in = unwrapGrouped(t, ibc_p.params[0]);
                                    continue;
                                }
                                break;
                            }
                        }
                    }
                }
                return;
            }
            if (t.fullVarDecl(node)) |vd_s| {
                if (vd_s.ast.type_node.unwrap()) |tn_s| {
                    if (vd_s.ast.init_node.unwrap()) |in_s| {
                        const uin_s = unwrapGrouped(t, in_s);
                        var ibb_s: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(t, &ibb_s, uin_s)) |ibc_s| {
                            if (std.mem.eql(u8, ibc_s.name, "@intCast") and ibc_s.params.len == 1 and !isNonNegLiteral(t, ibc_s.params[0])) {
                                const dst_ci = classifyScalarType(t.getNodeSource(tn_s));
                                const sub_ty = inferSimpleExprType(t, ibc_s.params[0], ktys, 0);
                                const sub_ci = if (sub_ty) |st| classifyScalarType(st) else null;
                                const safe_widen = if (dst_ci != null and sub_ci != null)
                                    ((sub_ci.?.is_unsigned_int and dst_ci.?.is_unsigned_int and sub_ci.?.bits <= dst_ci.?.bits) or
                                        (sub_ci.?.is_unsigned_int and dst_ci.?.is_signed_int and sub_ci.?.bits < dst_ci.?.bits) or
                                        (sub_ci.?.is_signed_int and dst_ci.?.is_signed_int and sub_ci.?.bits <= dst_ci.?.bits))
                                else
                                    false;
                                const u_p0 = unwrapGrouped(t, ibc_s.params[0]);
                                const is_untyped_ident = t.nodeTag(u_p0) == .identifier and ktys.get(t.getNodeSource(u_p0)) == null;
                                if (!safe_widen and !is_untyped_ident) {
                                    markUnwrappedSubexpr(m, t, in_s);
                                }
                            } else if (std.mem.eql(u8, ibc_s.name, "@floatCast") and ibc_s.params.len == 1 and !isNonNegLiteral(t, ibc_s.params[0])) {
                                markUnwrappedSubexpr(m, t, in_s);
                            }
                        }
                    }
                }
            }
            switch (t.nodeTag(node)) {
                .bit_not => {
                    const sub = t.nodeData(node).node;
                    if (asBuiltinTypeSlice(t, sub) != null) {
                        markUnwrappedSubexpr(m, t, sub);
                    }
                },
                .for_range => {
                    _, const rr_opt = t.nodeData(node).node_and_opt_node;
                    if (rr_opt.unwrap()) |rr| {
                        const urr = unwrapGrouped(t, rr);
                        var rbb: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(t, &rbb, urr)) |rbc| {
                            if (std.mem.eql(u8, rbc.name, "@intCast") and rbc.params.len == 1 and !isNonNegLiteral(t, rbc.params[0])) {
                                markUnwrappedSubexpr(m, t, rr);
                            }
                        }
                    }
                },
                .@"return" => {
                    if (t.nodeData(node).opt_node.unwrap()) |rv| {
                        const urv = unwrapGrouped(t, rv);
                        if (t.nodeTag(urv) == .negation or t.nodeTag(urv) == .negation_wrap) {
                            const neg_sub = unwrapGrouped(t, t.nodeData(urv).node);
                            var nbb: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(t, &nbb, neg_sub)) |nbc| {
                                if (std.mem.eql(u8, nbc.name, "@as") and nbc.params.len == 2) {
                                    const lit_u = unwrapGrouped(t, nbc.params[1]);
                                    if (std.mem.eql(u8, std.mem.trim(u8, t.getNodeSource(lit_u), " \t\r\n"), "1")) {
                                        markUnwrappedSubexpr(m, t, t.nodeData(urv).node);
                                    }
                                }
                            }
                        }
                        var rbb2: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(t, &rbb2, urv)) |rbc2| {
                            if ((std.mem.eql(u8, rbc2.name, "@intCast") or std.mem.eql(u8, rbc2.name, "@floatCast")) and rbc2.params.len == 1 and !isNonNegLiteral(t, rbc2.params[0])) {
                                markUnwrappedSubexpr(m, t, rv);
                            }
                        }
                    }
                },
                .assign, .assign_add, .assign_sub, .assign_mul => {
                    const al, const ar = t.nodeData(node).node_and_node;
                    const uar = unwrapGrouped(t, ar);
                    var abb2: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(t, &abb2, uar)) |abc2| {
                        if ((std.mem.eql(u8, abc2.name, "@intCast") or std.mem.eql(u8, abc2.name, "@floatCast")) and abc2.params.len == 1 and !isNonNegLiteral(t, abc2.params[0])) {
                            markUnwrappedSubexpr(m, t, ar);
                        }
                    } else if (t.nodeTag(node) == .assign) {
                        if (t.fullIf(uar)) |fif_a| {
                            const lhs_signed = if (inferSimpleExprType(t, al, ktys, 0)) |lty|
                                (if (classifyScalarType(lty)) |lci| lci.is_signed_int else false)
                            else
                                false;
                            const uth = unwrapGrouped(t, fif_a.ast.then_expr);
                            const uel_opt: ?Ast.Node.Index = if (fif_a.ast.else_expr.unwrap()) |en| unwrapGrouped(t, en) else null;
                            const th_neg = t.nodeTag(uth) == .negation or t.nodeTag(uth) == .negation_wrap;
                            const el_neg = if (uel_opt) |uel_n| (t.nodeTag(uel_n) == .negation or t.nodeTag(uel_n) == .negation_wrap) else false;
                            var ib_t: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(t, &ib_t, uth)) |bc_t| {
                                if (std.mem.eql(u8, bc_t.name, "@intCast") and bc_t.params.len == 1 and !isNonNegLiteral(t, bc_t.params[0]) and (el_neg or lhs_signed)) {
                                    markUnwrappedSubexpr(m, t, fif_a.ast.then_expr);
                                }
                            }
                            if (uel_opt) |uel| {
                                var ib_e: [2]Ast.Node.Index = undefined;
                                if (viewBuiltinCall(t, &ib_e, uel)) |bc_e| {
                                    if (std.mem.eql(u8, bc_e.name, "@intCast") and bc_e.params.len == 1 and !isNonNegLiteral(t, bc_e.params[0]) and (th_neg or lhs_signed)) {
                                        markUnwrappedSubexpr(m, t, fif_a.ast.else_expr.unwrap().?);
                                    }
                                }
                            }
                        }
                    }
                },
                .call, .call_comma, .call_one, .call_one_comma => {
                    var cbuf_s: [1]Ast.Node.Index = undefined;
                    if (t.fullCall(&cbuf_s, node)) |fc_s| {
                        const ufn_s = unwrapGrouped(t, fc_s.ast.fn_expr);
                        if (t.nodeTag(ufn_s) == .identifier) {
                            if (fp_tys.get(t.getNodeSource(ufn_s))) |ptys| {
                                for (fc_s.ast.params, 0..) |pa_s, pidx_s| {
                                    if (pidx_s >= ptys.len) break;
                                    const u_pas = unwrapGrouped(t, pa_s);
                                    var pbb_s: [2]Ast.Node.Index = undefined;
                                    if (viewBuiltinCall(t, &pbb_s, u_pas)) |pbc_s| {
                                        if (std.mem.eql(u8, pbc_s.name, "@intCast") and pbc_s.params.len == 1 and !isNonNegLiteral(t, pbc_s.params[0])) {
                                            if (classifyScalarType(ptys[pidx_s])) |pci| {
                                                if (pci.is_signed_int) {
                                                    if (inferSimpleExprType(t, pbc_s.params[0], ktys, 0)) |sty| {
                                                        if (classifyScalarType(sty)) |sci| {
                                                            if (sci.is_unsigned_int and sci.bits >= pci.bits) {
                                                                markUnwrappedSubexpr(m, t, pa_s);
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                },
                .shl, .shl_sat, .shr, .assign_shl, .assign_shl_sat, .assign_shr => {
                    const lhs, const rhs = t.nodeData(node).node_and_node;
                    const ur = unwrapGrouped(t, rhs);
                    var sbb: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(t, &sbb, ur)) |sbc| {
                        if (std.mem.eql(u8, sbc.name, "@intCast") and sbc.params.len == 1 and !isNonNegLiteral(t, sbc.params[0])) {
                            markUnwrappedSubexpr(m, t, rhs);
                        }
                    }
                    if (!isNonNegLiteral(t, ur) and (t.nodeTag(node) == .shl or t.nodeTag(node) == .shl_sat or t.nodeTag(node) == .shr)) {
                        const ul = unwrapGrouped(t, lhs);
                        var lbb: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(t, &lbb, ul)) |lbc| {
                            if (std.mem.eql(u8, lbc.name, "@as") and lbc.params.len == 2) {
                                const lin = unwrapGrouped(t, lbc.params[1]);
                                if (isNonNegLiteral(t, lin) or isPeerTypeSensitiveBuiltin(t, lin)) {
                                    markUnwrappedSubexpr(m, t, lhs);
                                }
                            }
                        }
                    }
                },
                .array_access => {
                    _, const idx_n = t.nodeData(node).node_and_node;
                    const ui = unwrapGrouped(t, idx_n);
                    var ibb: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(t, &ibb, ui)) |ibc| {
                        if (std.mem.eql(u8, ibc.name, "@intCast") and ibc.params.len == 1) {
                            const sub_ty = inferSimpleExprType(t, ibc.params[0], ktys, 0);
                            const sub_unsigned = isNonNegLiteral(t, ibc.params[0]) or
                                (if (sub_ty) |st| (if (classifyScalarType(st)) |sci| sci.is_unsigned_int else false) else false);
                            if (!sub_unsigned) markUnwrappedSubexpr(m, t, idx_n);
                        }
                    }
                },
                .slice_open, .slice, .slice_sentinel => {
                    const sl = t.fullSlice(node) orelse return;
                    const checkBound = struct {
                        fn chk(tr: *const Ast, mk: []bool, bn: Ast.Node.Index, kt: *const std.StringHashMapUnmanaged([]const u8)) void {
                            const ub = unwrapGrouped(tr, bn);
                            var b2: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(tr, &b2, ub)) |bc2| {
                                if (std.mem.eql(u8, bc2.name, "@intCast") and bc2.params.len == 1) {
                                    const st = inferSimpleExprType(tr, bc2.params[0], kt, 0);
                                    const is_u = isNonNegLiteral(tr, bc2.params[0]) or
                                        (if (st) |s| (if (classifyScalarType(s)) |ci| ci.is_unsigned_int else false) else false);
                                    if (!is_u) markUnwrappedSubexpr(mk, tr, bn);
                                }
                            }
                        }
                    }.chk;
                    checkBound(t, m, sl.ast.start, ktys);
                    if (sl.ast.end.unwrap()) |en| checkBound(t, m, en, ktys);
                },
                .add, .sub, .mul, .div, .mod, .add_wrap, .sub_wrap, .mul_wrap => {
                    const lhs, const rhs = t.nodeData(node).node_and_node;
                    const chkBinOp = struct {
                        fn run(tr: *const Ast, mk: []bool, op_n: Ast.Node.Index) void {
                            const uo = unwrapGrouped(tr, op_n);
                            var abb: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(tr, &abb, uo)) |abc| {
                                if (std.mem.eql(u8, abc.name, "@as") and abc.params.len == 2) {
                                    if (isPeerTypeSensitiveBuiltin(tr, abc.params[1])) {
                                        markUnwrappedSubexpr(mk, tr, op_n);
                                    }
                                }
                            }
                        }
                    }.run;
                    chkBinOp(t, m, lhs);
                    chkBinOp(t, m, rhs);
                },
                .equal_equal, .bang_equal, .less_than, .less_or_equal, .greater_than, .greater_or_equal => {
                    const cl, const cr = t.nodeData(node).node_and_node;
                    const isUntypedToIntCast = struct {
                        fn chk(tr: *const Ast, raw_op: Ast.Node.Index) bool {
                            var cur = unwrapGrouped(tr, raw_op);
                            var bb_c: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(tr, &bb_c, cur)) |bc_c| {
                                if (std.mem.eql(u8, bc_c.name, "@as") and bc_c.params.len == 2) {
                                    cur = unwrapGrouped(tr, bc_c.params[1]);
                                }
                            }
                            var bb_i: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(tr, &bb_i, cur)) |bc_i| {
                                return std.mem.eql(u8, bc_i.name, "@intFromFloat") or
                                    std.mem.eql(u8, bc_i.name, "@intFromPtr") or
                                    std.mem.eql(u8, bc_i.name, "@intFromError");
                            }
                            return false;
                        }
                    }.chk;
                    if (isUntypedToIntCast(t, cl) and isUntypedToIntCast(t, cr)) {
                        markUnwrappedSubexpr(m, t, cl);
                        markUnwrappedSubexpr(m, t, cr);
                    }
                },
                else => {},
            }
        }
    }.scan;

    // First scan all nodes with root types (catches global initializers), then refine inside each function with local/param types
    var in_fn = try alloc.alloc(bool, tree.nodes.len);
    @memset(in_fn, false);
    const fn_buckets = try buildSortedFnNodeBuckets(alloc, tree);

    for (fn_buckets) |fbk| {
        const rdecl = fbk.decl;
        const fn_proto, const body_n = tree.nodeData(rdecl).node_and_node;
        var fbuf: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fbuf, fn_proto) orelse continue;

        var ktys: std.StringHashMapUnmanaged([]const u8) = .empty;
        var rit = root_tys.iterator();
        while (rit.next()) |re| try ktys.put(alloc, re.key_ptr.*, re.value_ptr.*);

        var pit = fp.iterate(tree);
        while (pit.next()) |pm| {
            const pnt = pm.name_token orelse break;
            const pte = pm.type_expr orelse break;
            try ktys.put(alloc, tree.tokenSlice(pnt), std.mem.trim(u8, tree.getNodeSource(pte), " \t\r\n"));
        }

        const bf = tree.firstToken(body_n);
        const bl = tree.lastToken(body_n);
        for (fbk.nodes.items) |n| {
            const nf = tree.firstToken(n);
            if (nf < bf or nf > bl) continue;
            if (tree.fullVarDecl(n)) |vd| {
                const ntok = vd.ast.mut_token + 1;
                if (tree.tokenTag(ntok) == .identifier and !const_syms.contains(tree.tokenSlice(ntok))) {
                    if (vd.ast.type_node.unwrap()) |tn| {
                        const is_const_lit = tree.tokenTag(vd.ast.mut_token) == .keyword_const and
                            (if (vd.ast.init_node.unwrap()) |in_l| isNonNegLiteral(tree, in_l) else false);
                        if (!is_const_lit) {
                            try ktys.put(alloc, tree.tokenSlice(ntok), std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n"));
                        }
                    }
                }
            } else if (tree.fullFor(n)) |ff| {
                if (ff.ast.inputs.len == 1 and tree.nodeTag(ff.ast.inputs[0]) == .for_range) {
                    var ptok = ff.payload_token;
                    if (tree.tokenTag(ptok) == .pipe) ptok += 1;
                    if (tree.tokenTag(ptok) == .identifier) {
                        try ktys.put(alloc, tree.tokenSlice(ptok), "usize");
                    }
                }
            } else switch (tree.nodeTag(n)) {
                .deref => {
                    const ptr_b = tree.nodeData(n).node;
                    const u_pb = unwrapGrouped(tree, ptr_b);
                    if (asBuiltinTypeSlice(tree, u_pb) != null) {
                        var abb_d: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(tree, &abb_d, u_pb)) |abc_d| {
                            if (abc_d.params.len == 2) {
                                const in_src = tree.getNodeSource(abc_d.params[1]);
                                if (std.mem.indexOf(u8, in_src, "@ptrCast") != null or
                                    std.mem.indexOf(u8, in_src, "@alignCast") != null or
                                    std.mem.indexOf(u8, in_src, "@constCast") != null or
                                    std.mem.indexOf(u8, in_src, "@ptrFromInt") != null)
                                {
                                    markUnwrappedSubexpr(mask, tree, ptr_b);
                                }
                            }
                        }
                    }
                },
                .field_access => {
                    const fld_b, _ = tree.nodeData(n).node_and_token;
                    const u_fb = unwrapGrouped(tree, fld_b);
                    if (asBuiltinTypeSlice(tree, u_fb) != null) {
                        var abb_f: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(tree, &abb_f, u_fb)) |abc_f| {
                            if (abc_f.params.len == 2) {
                                const in_src = tree.getNodeSource(abc_f.params[1]);
                                if (std.mem.indexOf(u8, in_src, "@ptrCast") != null or
                                    std.mem.indexOf(u8, in_src, "@alignCast") != null or
                                    std.mem.indexOf(u8, in_src, "@constCast") != null or
                                    std.mem.indexOf(u8, in_src, "@ptrFromInt") != null)
                                {
                                    markUnwrappedSubexpr(mask, tree, fld_b);
                                }
                            }
                        }
                    }
                },
                .array_access => {
                    const arr_b, _ = tree.nodeData(n).node_and_node;
                    const u_ab = unwrapGrouped(tree, arr_b);
                    if (asBuiltinTypeSlice(tree, u_ab) != null) {
                        var abb_a: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(tree, &abb_a, u_ab)) |abc_a| {
                            if (abc_a.params.len == 2) {
                                const in_src = tree.getNodeSource(abc_a.params[1]);
                                if (std.mem.indexOf(u8, in_src, "@ptrCast") != null or
                                    std.mem.indexOf(u8, in_src, "@alignCast") != null or
                                    std.mem.indexOf(u8, in_src, "@constCast") != null or
                                    std.mem.indexOf(u8, in_src, "@ptrFromInt") != null)
                                {
                                    markUnwrappedSubexpr(mask, tree, arr_b);
                                }
                            }
                        }
                    }
                },
                .slice_open, .slice, .slice_sentinel => {
                    if (tree.fullSlice(n)) |fsl_m| {
                        const u_sb = unwrapGrouped(tree, fsl_m.ast.sliced);
                        if (asBuiltinTypeSlice(tree, u_sb) != null) {
                            var abb_s: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(tree, &abb_s, u_sb)) |abc_s| {
                                if (abc_s.params.len == 2) {
                                    const in_src = tree.getNodeSource(abc_s.params[1]);
                                    if (std.mem.indexOf(u8, in_src, "@ptrCast") != null or
                                        std.mem.indexOf(u8, in_src, "@alignCast") != null or
                                        std.mem.indexOf(u8, in_src, "@constCast") != null or
                                        std.mem.indexOf(u8, in_src, "@ptrFromInt") != null)
                                    {
                                        markUnwrappedSubexpr(mask, tree, fsl_m.ast.sliced);
                                    }
                                }
                            }
                        }
                    }
                },
                .call, .call_comma, .call_one, .call_one_comma => {
                    var cbuf_v: [1]Ast.Node.Index = undefined;
                    if (tree.fullCall(&cbuf_v, n)) |fc_v| {
                        const ufn_v = unwrapGrouped(tree, fc_v.ast.fn_expr);
                        if (tree.nodeTag(ufn_v) == .identifier) {
                            if (variadic_arity.get(tree.getNodeSource(ufn_v))) |va_cnt| {
                                for (fc_v.ast.params, 0..) |pa_v, pidx_v| {
                                    if (pidx_v >= va_cnt) {
                                        const u_pav = unwrapGrouped(tree, pa_v);
                                        var mark_va = false;
                                        if (asBuiltinTypeSlice(tree, u_pav)) |asty_v| {
                                            if (std.mem.startsWith(u8, asty_v, "[*c]") or
                                                std.mem.startsWith(u8, asty_v, "[*:0]") or
                                                std.mem.startsWith(u8, asty_v, "[*]") or
                                                std.mem.startsWith(u8, asty_v, "*") or
                                                std.mem.startsWith(u8, asty_v, "?*"))
                                            {
                                                mark_va = true;
                                            }
                                        } else {
                                            var vbb: [2]Ast.Node.Index = undefined;
                                            if (viewBuiltinCall(tree, &vbb, u_pav)) |vbc| {
                                                if (std.mem.eql(u8, vbc.name, "@ptrCast") or
                                                    std.mem.eql(u8, vbc.name, "@intCast") or
                                                    std.mem.eql(u8, vbc.name, "@floatCast") or
                                                    std.mem.eql(u8, vbc.name, "@bitCast") or
                                                    std.mem.eql(u8, vbc.name, "@truncate"))
                                                {
                                                    mark_va = true;
                                                }
                                            }
                                        }
                                        if (mark_va) markUnwrappedSubexpr(mask, tree, pa_v);
                                    }
                                }
                            }
                        }
                    }
                },
                else => {},
            }
        }
        for (fbk.nodes.items) |n| {
            const nf = tree.firstToken(n);
            if (nf < bf or nf > bl) continue;
            in_fn[@intFromEnum(n)] = true;
            scanNodeWithTypes(tree, mask, n, &ktys, &fn_param_tys);
        }
    }

    var gni: u32 = 1;
    while (gni < tree.nodes.len) : (gni += 1) {
        if (in_fn[gni]) continue;
        scanNodeWithTypes(tree, mask, @enumFromInt(gni), &root_tys, &fn_param_tys);
    }
    return mask;
}

fn peelPtrNullCheckChain(tree: *const Ast, node: Ast.Node.Index) Ast.Node.Index {
    var cur = unwrapGrouped(tree, node);
    var steps: usize = 0;
    while (steps < 8) : (steps += 1) {
        var bbuf: [2]Ast.Node.Index = undefined;
        const bc = viewBuiltinCall(tree, &bbuf, cur) orelse break;
        if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
            cur = unwrapGrouped(tree, bc.params[1]);
        } else if ((std.mem.eql(u8, bc.name, "@ptrCast") or
            std.mem.eql(u8, bc.name, "@alignCast") or
            std.mem.eql(u8, bc.name, "@constCast")) and bc.params.len == 1)
        {
            cur = unwrapGrouped(tree, bc.params[0]);
        } else {
            break;
        }
    }
    return cur;
}

fn validateAndGateCandidate(
    gpa: Allocator,
    cand_z: [:0]const u8,
    cur_best_audit: audit.AuditSummary,
    cur_best_bytes: usize,
    cfg: SotaConfig,
    mode: GateMode,
    stats: *EngineStats,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
) !?audit.AuditSummary {
    if (stats.semaBudgetExhausted(cfg)) return null;
    stats.in_ram_ast_checks += 1;
    var parsed = try Ast.parse(gpa, cand_z, .{ .mode = .zig });
    defer parsed.deinit(gpa);
    if (parsed.errors.len != 0) {
        stats.in_ram_rejects += 1;
        return null;
    }

    const cand_audit = try audit.auditSource(gpa, cand_z);
    if (cfg.require_hard_zero_gates and !cand_audit.passesHardZeroGates()) {
        stats.in_ram_rejects += 1;
        return null;
    }
    if (!cand_audit.paretoImproves(cur_best_audit, cand_z.len, cur_best_bytes)) {
        stats.in_ram_rejects += 1;
        return null;
    }

    stats.recordGate(mode);
    if (gate_fn(gate_ctx, cand_z, mode) != .pass) {
        return null;
    }
    return cand_audit;
}

fn renderWithFixups(
    gpa: Allocator,
    tree: *const Ast,
    accepted: []const FixupCandidate,
    trial: []const FixupCandidate,
) ![:0]u8 {
    var fixups: Ast.Render.Fixups = .{};
    defer fixups.deinit(gpa);

    for (accepted) |item| {
        switch (item.action) {
            .node => |n| try fixups.replace_nodes_with_node.put(gpa, item.target_node, n),
            .str => |s| try fixups.replace_nodes_with_string.put(gpa, item.target_node, s),
        }
    }
    for (trial) |item| {
        switch (item.action) {
            .node => |n| try fixups.replace_nodes_with_node.put(gpa, item.target_node, n),
            .str => |s| try fixups.replace_nodes_with_string.put(gpa, item.target_node, s),
        }
    }

    var aw: std.Io.Writer.Allocating = .init(gpa);
    defer aw.deinit();
    try tree.*.render(gpa, &aw.writer, fixups);
    const raw_z = try gpa.dupeSentinel(u8, aw.written(), 0);
    defer gpa.free(raw_z);
    var reparsed = try Ast.parse(gpa, raw_z, .{ .mode = .zig });
    defer reparsed.deinit(gpa);
    if (reparsed.errors.len != 0) return error.InvalidRenderedAst;
    const fmt_bytes = try reparsed.renderAlloc(gpa);
    defer gpa.free(fmt_bytes);
    return gpa.dupeSentinel(u8, fmt_bytes, 0);
}

const FixupBisectState = struct {
    gpa: Allocator,
    tree: *const Ast,
    cfg: SotaConfig,
    mode: GateMode,
    stats: *EngineStats,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
    accepted: std.ArrayListUnmanaged(FixupCandidate) = .empty,
    best_src: [:0]u8,
    best_audit: audit.AuditSummary,
};

fn bisectFixupSlice(st: *FixupBisectState, slice: []const FixupCandidate) !void {
    if (slice.len == 0) return;
    if (st.stats.semaBudgetExhausted(st.cfg)) return;

    const cand_z = renderWithFixups(st.gpa, st.tree, st.accepted.items, slice) catch {
        st.stats.in_ram_rejects += 1;
        if (slice.len == 1) return;
        const mid0 = slice.len / 2;
        try bisectFixupSlice(st, slice[0..mid0]);
        try bisectFixupSlice(st, slice[mid0..]);
        return;
    };

    if (try validateAndGateCandidate(
        st.gpa,
        cand_z,
        st.best_audit,
        st.best_src.len,
        st.cfg,
        st.mode,
        st.stats,
        st.gate_ctx,
        st.gate_fn,
    )) |new_audit| {
        st.gpa.free(st.best_src);
        st.best_src = cand_z;
        st.best_audit = new_audit;
        try st.accepted.appendSlice(st.gpa, slice);
        return;
    }
    st.gpa.free(cand_z);

    if (slice.len == 1) return;
    const mid = slice.len / 2;
    try bisectFixupSlice(st, slice[0..mid]);
    try bisectFixupSlice(st, slice[mid..]);
}

fn spanEditLessThan(_: void, a: SpanEdit, b: SpanEdit) bool {
    if (a.start != b.start) return a.start < b.start;
    return a.end < b.end;
}

fn renderWithSpanEdits(
    gpa: Allocator,
    base_src: []const u8,
    accepted: []const SpanEdit,
    trial: []const SpanEdit,
) !?[:0]u8 {
    var combined = try gpa.alloc(SpanEdit, accepted.len + trial.len);
    defer gpa.free(combined);
    @memcpy(combined[0..accepted.len], accepted);
    @memcpy(combined[accepted.len..], trial);
    std.mem.sort(SpanEdit, combined, {}, spanEditLessThan);

    for (combined, 0..) |ed, idx| {
        if (ed.start > ed.end or ed.end > base_src.len) return null;
        if (idx > 0 and combined[idx - 1].end > ed.start) return null;
    }

    var raw_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer raw_buf.deinit(gpa);
    try raw_buf.ensureTotalCapacity(gpa, base_src.len + 64);

    var cursor: usize = 0;
    for (combined) |ed| {
        try raw_buf.appendSlice(gpa, base_src[cursor..ed.start]);
        try raw_buf.appendSlice(gpa, ed.replacement);
        cursor = ed.end;
    }
    try raw_buf.appendSlice(gpa, base_src[cursor..]);

    const raw_z = try raw_buf.toOwnedSliceSentinel(gpa, 0);
    defer gpa.free(raw_z);

    var parsed = try Ast.parse(gpa, raw_z, .{ .mode = .zig });
    defer parsed.deinit(gpa);
    if (parsed.errors.len != 0) return null;

    const formatted = try parsed.renderAlloc(gpa);
    defer gpa.free(formatted);
    return try gpa.dupeSentinel(u8, formatted, 0);
}

const SpanBisectState = struct {
    gpa: Allocator,
    base_src: []const u8,
    cfg: SotaConfig,
    mode: GateMode,
    stats: *EngineStats,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
    accepted: std.ArrayListUnmanaged(SpanEdit) = .empty,
    best_src: [:0]u8,
    best_audit: audit.AuditSummary,
};

fn bisectSpanSlice(st: *SpanBisectState, slice: []const SpanEdit) !void {
    if (slice.len == 0) return;

    st.stats.in_ram_ast_checks += 1;
    const maybe_cand = try renderWithSpanEdits(st.gpa, st.base_src, st.accepted.items, slice);
    if (maybe_cand) |cand_z| {
        const cand_audit = try audit.auditSource(st.gpa, cand_z);
        const gates_ok = (!st.cfg.require_hard_zero_gates or cand_audit.passesHardZeroGates()) and
            cand_audit.paretoImproves(st.best_audit, cand_z.len, st.best_src.len);
        if (gates_ok) {
            st.stats.recordGate(st.mode);
            if (st.gate_fn(st.gate_ctx, cand_z, st.mode) == .pass) {
                st.gpa.free(st.best_src);
                st.best_src = cand_z;
                st.best_audit = cand_audit;
                try st.accepted.appendSlice(st.gpa, slice);
                return;
            }
        } else {
            st.stats.in_ram_rejects += 1;
        }
        st.gpa.free(cand_z);
    } else {
        st.stats.in_ram_rejects += 1;
    }

    if (slice.len == 1) return;
    const mid = slice.len / 2;
    try bisectSpanSlice(st, slice[0..mid]);
    try bisectSpanSlice(st, slice[mid..]);
}

fn runBatchedSpanEditsWithMode(
    gpa: Allocator,
    current: *[:0]u8,
    cur_audit: *audit.AuditSummary,
    disjoint: []const SpanEdit,
    mode: GateMode,
    cfg: SotaConfig,
    stats: *EngineStats,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
) !usize {
    var st = SpanBisectState{
        .gpa = gpa,
        .base_src = current.*,
        .cfg = cfg,
        .mode = mode,
        .stats = stats,
        .gate_ctx = gate_ctx,
        .gate_fn = gate_fn,
        .best_src = try gpa.dupeSentinel(u8, current.*, 0),
        .best_audit = cur_audit.*,
    };
    defer st.accepted.deinit(gpa);

    const chunk = @max(@as(usize, 1), cfg.batch_size);
    var whole_passed = false;
    if (disjoint.len > chunk) {
        st.stats.in_ram_ast_checks += 1;
        if (try renderWithSpanEdits(gpa, st.base_src, &.{}, disjoint)) |cand_z| {
            const cand_audit = try audit.auditSource(gpa, cand_z);
            const gates_ok = (!cfg.require_hard_zero_gates or cand_audit.passesHardZeroGates()) and
                cand_audit.paretoImproves(st.best_audit, cand_z.len, st.best_src.len);
            if (gates_ok) {
                st.stats.recordGate(mode);
                if (gate_fn(gate_ctx, cand_z, mode) == .pass) {
                    gpa.free(st.best_src);
                    st.best_src = cand_z;
                    st.best_audit = cand_audit;
                    try st.accepted.appendSlice(gpa, disjoint);
                    whole_passed = true;
                } else {
                    gpa.free(cand_z);
                }
            } else {
                st.stats.in_ram_rejects += 1;
                gpa.free(cand_z);
            }
        } else {
            st.stats.in_ram_rejects += 1;
        }
    }
    if (!whole_passed) {
        var i: usize = 0;
        while (i < disjoint.len) : (i += chunk) {
            const hi = @min(i + chunk, disjoint.len);
            try bisectSpanSlice(&st, disjoint[i..hi]);
        }
    }

    const committed = st.accepted.items.len;
    if (committed > 0) {
        if (mode == .fast_sema and !cfg.fast_equals_full_abi) {
            stats.recordGate(.full_release_safe_abi);
            if (gate_fn(gate_ctx, st.best_src, .full_release_safe_abi) != .pass) {
                gpa.free(st.best_src);
                return runBatchedSpanEditsWithMode(gpa, current, cur_audit, disjoint, .full_release_safe_abi, cfg, stats, gate_ctx, gate_fn);
            }
        }
        gpa.free(current.*);
        current.* = st.best_src;
        cur_audit.* = st.best_audit;
        return committed;
    } else {
        gpa.free(st.best_src);
        return 0;
    }
}

fn runBatchedSpanEdits(
    gpa: Allocator,
    current: *[:0]u8,
    cur_audit: *audit.AuditSummary,
    edits: []const SpanEdit,
    mode: GateMode,
    cfg: SotaConfig,
    stats: *EngineStats,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
) !usize {
    if (edits.len == 0) return 0;

    var disjoint: std.ArrayListUnmanaged(SpanEdit) = .empty;
    defer disjoint.deinit(gpa);
    var last_end: usize = 0;
    for (edits) |ed| {
        if (ed.start >= last_end and ed.end >= ed.start) {
            try disjoint.append(gpa, ed);
            last_end = ed.end;
        }
    }
    if (disjoint.items.len == 0) return 0;
    return runBatchedSpanEditsWithMode(gpa, current, cur_audit, disjoint.items, mode, cfg, stats, gate_ctx, gate_fn);
}

fn runBatchedFixupsWithMode(
    gpa: Allocator,
    tree: *const Ast,
    current: *[:0]u8,
    cur_audit: *audit.AuditSummary,
    disjoint: []const FixupCandidate,
    mode: GateMode,
    cfg: SotaConfig,
    stats: *EngineStats,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
) !usize {
    var st = FixupBisectState{
        .gpa = gpa,
        .tree = tree,
        .cfg = cfg,
        .mode = mode,
        .stats = stats,
        .gate_ctx = gate_ctx,
        .gate_fn = gate_fn,
        .best_src = try gpa.dupeSentinel(u8, current.*, 0),
        .best_audit = cur_audit.*,
    };
    defer st.accepted.deinit(gpa);

    const chunk = @max(@as(usize, 1), cfg.batch_size);
    var whole_passed = false;
    if (disjoint.len > chunk and !st.stats.semaBudgetExhausted(st.cfg)) {
        if (renderWithFixups(gpa, tree, &.{}, disjoint)) |cand_z| {
            if (try validateAndGateCandidate(
                gpa,
                cand_z,
                st.best_audit,
                st.best_src.len,
                cfg,
                mode,
                stats,
                gate_ctx,
                gate_fn,
            )) |new_audit| {
                gpa.free(st.best_src);
                st.best_src = cand_z;
                st.best_audit = new_audit;
                try st.accepted.appendSlice(gpa, disjoint);
                whole_passed = true;
            } else {
                gpa.free(cand_z);
            }
        } else |_| {
            st.stats.in_ram_rejects += 1;
        }
    }
    if (!whole_passed) {
        var i: usize = 0;
        while (i < disjoint.len) : (i += chunk) {
            const hi = @min(i + chunk, disjoint.len);
            try bisectFixupSlice(&st, disjoint[i..hi]);
        }
    }

    const committed = st.accepted.items.len;
    if (committed > 0) {
        if (mode == .fast_sema and !cfg.fast_equals_full_abi) {
            stats.recordGate(.full_release_safe_abi);
            if (gate_fn(gate_ctx, st.best_src, .full_release_safe_abi) != .pass) {
                gpa.free(st.best_src);
                return runBatchedFixupsWithMode(gpa, tree, current, cur_audit, disjoint, .full_release_safe_abi, cfg, stats, gate_ctx, gate_fn);
            }
        }
        gpa.free(current.*);
        current.* = st.best_src;
        cur_audit.* = st.best_audit;
        return committed;
    } else {
        gpa.free(st.best_src);
        return 0;
    }
}

fn runBatchedFixups(
    gpa: Allocator,
    tree: *const Ast,
    current: *[:0]u8,
    cur_audit: *audit.AuditSummary,
    cands: []const FixupCandidate,
    mode: GateMode,
    cfg: SotaConfig,
    stats: *EngineStats,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
) !usize {
    if (cands.len == 0) return 0;

    var disjoint: std.ArrayListUnmanaged(FixupCandidate) = .empty;
    defer disjoint.deinit(gpa);
    var last_end: usize = 0;
    for (cands) |c| {
        if (c.span.start >= last_end and c.span.end > c.span.start) {
            try disjoint.append(gpa, c);
            last_end = c.span.end;
        }
    }
    if (disjoint.items.len == 0) return 0;
    return runBatchedFixupsWithMode(gpa, tree, current, cur_audit, disjoint.items, mode, cfg, stats, gate_ctx, gate_fn);
}

fn isPointerElementTypeToken(tree: *const Ast, t: Ast.TokenIndex) bool {
    if (t == 0) return false;
    var p = t - 1;
    while (true) {
        const ptag = tree.tokenTag(p);
        if (ptag == .keyword_const or ptag == .keyword_volatile or ptag == .keyword_allowzero) {
            if (p == 0) return false;
            p -= 1;
            continue;
        }
        return ptag == .asterisk or ptag == .r_bracket;
    }
}

fn collectDeadAddrDiscardEdits(a: Allocator, tree: *const Ast, stats: *EngineStats) ![]SpanEdit {
    const total_toks: Ast.TokenIndex = @intCast(tree.tokens.len);
    const fn_ranges = try buildSortedFnNodeBuckets(a, tree);

    const KeptKey = struct { scope_first: Ast.TokenIndex, name: []const u8 };
    var kept_one_for_key: std.ArrayListUnmanaged(KeptKey) = .empty;

    var edits: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const node: Ast.Node.Index = @enumFromInt(ni);
        if (tree.nodeTag(node) != .assign) continue;
        const lhs, const rhs_raw = tree.nodeData(node).node_and_node;
        if (tree.nodeTag(lhs) != .identifier) continue;
        if (!std.mem.eql(u8, tree.getNodeSource(lhs), "_")) continue;
        const rhs = unwrapGrouped(tree, rhs_raw);
        if (tree.nodeTag(rhs) != .address_of) continue;

        const first_t = tree.firstToken(node);
        const last_t = tree.lastToken(node);
        if (last_t + 1 >= total_toks or tree.tokenTag(last_t + 1) != .semicolon) continue;

        const addr_sub = unwrapGrouped(tree, tree.nodeData(rhs).node);
        if (tree.nodeTag(addr_sub) == .identifier) {
            const id_nm = tree.getNodeSource(addr_sub);
            if (std.mem.eql(u8, id_nm, "__c2z_jmp")) {
                stats.in_ram_rejects += 1;
                continue;
            }
            const enclosing_idx: ?usize = if (findEnclosingFnBucketIdx(fn_ranges, first_t)) |cand_idx|
                (if (last_t <= fn_ranges[cand_idx].last) cand_idx else null)
            else
                null;
            if (enclosing_idx) |fidx| {
                const fr = fn_ranges[fidx];
                // Find innermost enclosing block containing `first_t .. last_t` so shadowed sibling block vars (`const zz`) never collide!
                var sc_first: Ast.TokenIndex = fr.first;
                var sc_last: Ast.TokenIndex = fr.last;
                for (fr.nodes.items) |bn_s| {
                    switch (tree.nodeTag(bn_s)) {
                        .block, .block_semicolon, .block_two, .block_two_semicolon => {
                            const bf_s = tree.firstToken(bn_s);
                            const bl_s = tree.lastToken(bn_s);
                            if (bf_s <= first_t and bl_s >= last_t and (bl_s - bf_s) <= (sc_last - sc_first)) {
                                sc_first = bf_s;
                                sc_last = bl_s;
                            }
                        },
                        else => {},
                    }
                }
                var id_occ: usize = 0;
                var disc_cnt: usize = 0;
                var tk: Ast.TokenIndex = sc_first;
                while (tk <= sc_last) : (tk += 1) {
                    if (tree.tokenTag(tk) == .identifier and std.mem.eql(u8, tree.tokenSlice(tk), id_nm)) {
                        if (tk == 0 or tree.tokenTag(tk - 1) != .period) {
                            id_occ += 1;
                            if (isDiscardAddressOfIdent(tree, tk) and tk + 1 < total_toks and tree.tokenTag(tk + 1) == .semicolon) {
                                disc_cnt += 1;
                            }
                        }
                    }
                }
                var var_decl_cnt: usize = 0;
                var single_var_node: ?Ast.Node.Index = null;
                for (fr.nodes.items) |vn| {
                    const vnf = tree.firstToken(vn);
                    if (vnf < sc_first or vnf > sc_last) continue;
                    if (tree.fullVarDecl(vn)) |vd_chk| {
                        const ntok = vd_chk.ast.mut_token + 1;
                        if (tree.tokenTag(ntok) == .identifier and std.mem.eql(u8, tree.tokenSlice(ntok), id_nm)) {
                            var_decl_cnt += 1;
                            if (tree.tokenTag(vd_chk.ast.mut_token) == .keyword_var) {
                                single_var_node = vn;
                            }
                        }
                    }
                }
                const still_unmutated_var = if (var_decl_cnt == 1 and single_var_node != null)
                    !isObviouslyMutatedOrAddressedAfterDeclScoped(tree, fr.nodes.items, null, single_var_node.?, id_nm)
                else
                    false;

                const must_keep_one = (id_occ <= 1 + disc_cnt) or still_unmutated_var;
                if (must_keep_one) {
                    var already_kept = false;
                    for (kept_one_for_key.items) |kk| {
                        if (kk.scope_first == sc_first and std.mem.eql(u8, kk.name, id_nm)) {
                            already_kept = true;
                            break;
                        }
                    }
                    if (!already_kept) {
                        try kept_one_for_key.append(a, .{ .scope_first = sc_first, .name = id_nm });
                        stats.in_ram_rejects += 1;
                        continue;
                    }
                }
            }
        }

        const start_b = tree.tokenStart(first_t);
        const semi_sp = tokenSpan(tree, last_t + 1);
        try edits.append(a, .{
            .start = start_b,
            .end = semi_sp.end,
            .replacement = "",
        });
    }

    std.mem.sort(SpanEdit, edits.items, {}, spanEditLessThan);
    return edits.toOwnedSlice(a);
}

/// Pass 0A: Strip redundant `_ = &ident;` statements (`N14`) emitted by `zig translate-c`.
fn passEliminateDeadAddrDiscards(
    gpa: Allocator,
    current: *[:0]u8,
    cur_audit: *audit.AuditSummary,
    cfg: SotaConfig,
    stats: *EngineStats,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
) !usize {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(gpa, current.*, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) return 0;

    const edits = try collectDeadAddrDiscardEdits(a, &tree, stats);
    return runBatchedSpanEdits(gpa, current, cur_audit, edits, .fast_sema, cfg, stats, gate_ctx, gate_fn);
}

fn mapCIntTokenToZig(slice: []const u8) ?[]const u8 {
    if (std.mem.eql(u8, slice, "c_short")) return "i16";
    if (std.mem.eql(u8, slice, "c_ushort")) return "u16";
    if (std.mem.eql(u8, slice, "c_int")) return "i32";
    if (std.mem.eql(u8, slice, "c_uint")) return "u32";
    if (std.mem.eql(u8, slice, "c_longlong")) return "i64";
    if (std.mem.eql(u8, slice, "c_ulonglong")) return "u64";
    if (std.mem.eql(u8, slice, "c_long")) return "isize";
    if (std.mem.eql(u8, slice, "c_ulong")) return "usize";
    return null;
}

fn collectLiftCIntTypeEdits(a: Allocator, tree: *const Ast) ![]SpanEdit {
    var excluded: std.ArrayListUnmanaged(Span) = .empty;
    const AbiPtrSig = struct {
        fn_name: []const u8,
        c_types: []const []const u8,
    };
    var abi_ptr_sigs: std.ArrayListUnmanaged(AbiPtrSig) = .empty;
    const FnPtrGuard = struct {
        span: Span,
        c_types: []const []const u8,
    };
    var fn_ptr_guards: std.ArrayListUnmanaged(FnPtrGuard) = .empty;

    for (tree.rootDecls()) |decl| {
        const pnode = switch (tree.nodeTag(decl)) {
            .fn_decl => tree.nodeData(decl).node_and_node[0],
            .fn_proto, .fn_proto_simple, .fn_proto_one, .fn_proto_multi => decl,
            else => continue,
        };
        var fbuf: [1]Ast.Node.Index = undefined;
        if (tree.fullFnProto(&fbuf, pnode)) |fp| {
            var t = tree.firstToken(decl);
            var is_ext_or_exp = false;
            while (t < fp.ast.fn_token) : (t += 1) {
                const tag = tree.tokenTag(t);
                if (tag == .keyword_extern or tag == .keyword_export) {
                    is_ext_or_exp = true;
                    break;
                }
            }
            if (is_ext_or_exp) {
                const sig_first = tree.firstToken(decl);
                const sig_s = tree.tokenStart(sig_first);
                const sig_last = if (fp.ast.return_type.unwrap()) |rt_n| tree.lastToken(rt_n) else fp.ast.fn_token;
                const sig_e = tokenSpan(tree, sig_last).end;
                try excluded.append(a, .{ .start = sig_s, .end = sig_e });

                var ptr_c_tys: std.ArrayListUnmanaged([]const u8) = .empty;
                var st = sig_first;
                while (st <= sig_last) : (st += 1) {
                    if (tree.tokenTag(st) == .identifier and mapCIntTokenToZig(tree.tokenSlice(st)) != null and isPointerElementTypeToken(tree, st)) {
                        try ptr_c_tys.append(a, tree.tokenSlice(st));
                    }
                }
                if (ptr_c_tys.items.len > 0) {
                    const tys_owned = try ptr_c_tys.toOwnedSlice(a);
                    if (fp.name_token) |nt| {
                        try abi_ptr_sigs.append(a, .{ .fn_name = tree.tokenSlice(nt), .c_types = tys_owned });
                    }
                    if (tree.nodeTag(decl) == .fn_decl) {
                        const body_n = tree.nodeData(decl).node_and_node[1];
                        try fn_ptr_guards.append(a, .{ .span = nodeSpan(tree, body_n), .c_types = tys_owned });
                    }
                }
            }
        }
    }

    if (abi_ptr_sigs.items.len > 0) {
        for (tree.rootDecls()) |decl| {
            if (tree.nodeTag(decl) != .fn_decl) continue;
            const body_n = tree.nodeData(decl).node_and_node[1];
            const bf = tree.firstToken(body_n);
            const bl = tree.lastToken(body_n);
            var called_tys: std.ArrayListUnmanaged([]const u8) = .empty;
            var btk = bf;
            while (btk <= bl) : (btk += 1) {
                if (tree.tokenTag(btk) == .identifier and btk + 1 <= bl and tree.tokenTag(btk + 1) == .l_paren) {
                    const cal_nm = tree.tokenSlice(btk);
                    for (abi_ptr_sigs.items) |aps| {
                        if (std.mem.eql(u8, aps.fn_name, cal_nm)) {
                            try called_tys.appendSlice(a, aps.c_types);
                        }
                    }
                }
            }
            if (called_tys.items.len > 0) {
                try fn_ptr_guards.append(a, .{ .span = nodeSpan(tree, body_n), .c_types = try called_tys.toOwnedSlice(a) });
            }
        }
    }

    var edits: std.ArrayListUnmanaged(SpanEdit) = .empty;
    const total_toks: Ast.TokenIndex = @intCast(tree.tokens.len);
    var t: Ast.TokenIndex = 0;
    while (t < total_toks) : (t += 1) {
        if (tree.tokenTag(t) != .identifier) continue;
        if (t > 0) {
            const prev_tag = tree.tokenTag(t - 1);
            if (prev_tag == .period or prev_tag == .keyword_const or prev_tag == .keyword_var or prev_tag == .keyword_fn) continue;
        }
        if (t >= 2 and tree.tokenTag(t - 1) == .l_paren and tree.tokenTag(t - 2) == .identifier and
            std.mem.eql(u8, tree.tokenSlice(t - 2), "promoteIntLiteral"))
        {
            continue;
        }

        const slice = tree.tokenSlice(t);
        if (mapCIntTokenToZig(slice)) |r_type| {
            const sp = tokenSpan(tree, t);
            var skip = false;
            for (excluded.items) |ex| {
                if (sp.start >= ex.start and sp.end <= ex.end) {
                    skip = true;
                    break;
                }
            }
            if (!skip and isPointerElementTypeToken(tree, t)) {
                for (fn_ptr_guards.items) |fpg| {
                    if (sp.start >= fpg.span.start and sp.end <= fpg.span.end) {
                        for (fpg.c_types) |ct| {
                            if (std.mem.eql(u8, ct, slice)) {
                                skip = true;
                                break;
                            }
                        }
                        if (skip) break;
                    }
                }
            }
            if (!skip) {
                try edits.append(a, .{
                    .start = sp.start,
                    .end = sp.end,
                    .replacement = r_type,
                });
            }
        }
    }

    std.mem.sort(SpanEdit, edits.items, {}, spanEditLessThan);
    return edits.toOwnedSlice(a);
}

/// Pass 0B: Lift C integer type aliases (`c_short`, `c_int`, `c_uint`, `c_longlong`, `c_long`, etc.)
/// to fixed-width / pointer-width Zig primitives outside `extern`/`export` signatures (`N01`).
fn passLiftCIntTypes(
    gpa: Allocator,
    current: *[:0]u8,
    cur_audit: *audit.AuditSummary,
    cfg: SotaConfig,
    stats: *EngineStats,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
) !usize {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(gpa, current.*, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) return 0;

    const edits = try collectLiftCIntTypeEdits(a, &tree);
    return runBatchedSpanEdits(gpa, current, cur_audit, edits, .fast_sema, cfg, stats, gate_ctx, gate_fn);
}

fn collectPromoteVarDeclAsInitEdits(a: Allocator, tree: *const Ast) ![]SpanEdit {
    var edits: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const node: Ast.Node.Index = @enumFromInt(ni);
        const vd = tree.fullVarDecl(node) orelse continue;
        if (vd.ast.type_node != .none or vd.ast.align_node != .none or vd.ast.addrspace_node != .none or vd.ast.section_node != .none) continue;
        const init_node = vd.ast.init_node.unwrap() orelse continue;

        var bbuf: [2]Ast.Node.Index = undefined;
        const bc = viewBuiltinCall(tree, &bbuf, init_node) orelse continue;
        if (!std.mem.eql(u8, bc.name, "@as") or bc.params.len != 2) continue;

        const name_tok = vd.ast.mut_token + 1;
        if (tree.tokenTag(name_tok) != .identifier) continue;

        const name_sp = tokenSpan(tree, name_tok);
        const init_sp = nodeSpan(tree, init_node);
        if (init_sp.start <= name_sp.end) continue;

        const type_src = tree.getNodeSource(bc.params[0]);
        const val_src = tree.getNodeSource(bc.params[1]);
        const repl = try std.fmt.allocPrint(a, ": {s} = {s}", .{ type_src, val_src });
        try edits.append(a, .{
            .start = name_sp.end,
            .end = init_sp.end,
            .replacement = repl,
        });
    }

    std.mem.sort(SpanEdit, edits.items, {}, spanEditLessThan);
    return edits.toOwnedSlice(a);
}

/// Pass 1: Rewrite untyped `const/var NAME = @as(T, EXPR);` -> `const/var NAME: T = EXPR;`
fn passPromoteVarDeclAsInit(
    gpa: Allocator,
    current: *[:0]u8,
    cur_audit: *audit.AuditSummary,
    cfg: SotaConfig,
    stats: *EngineStats,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
) !usize {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(gpa, current.*, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) return 0;

    const edits = try collectPromoteVarDeclAsInitEdits(a, &tree);
    return runBatchedSpanEdits(gpa, current, cur_audit, edits, .fast_sema, cfg, stats, gate_ctx, gate_fn);
}

fn tryMatchSoundStructuralShortcut(
    alloc: Allocator,
    tree: *const Ast,
    node: Ast.Node.Index,
) !?FixupAction {
    // Pattern A: Aro verbose `NULL` check `@as(?*anyopaque, @ptrCast(@alignCast(@constCast(p)))) == @as(?*anyopaque, null)` -> `(p == null)`
    const ntag = tree.nodeTag(node);
    if (ntag == .equal_equal or ntag == .bang_equal) {
        const lhs_raw, const rhs_raw = tree.nodeData(node).node_and_node;
        const rhs_u = unwrapGrouped(tree, rhs_raw);
        var b_rhs: [2]Ast.Node.Index = undefined;
        if (viewBuiltinCall(tree, &b_rhs, rhs_u)) |bc_r| {
            if (std.mem.eql(u8, bc_r.name, "@as") and bc_r.params.len == 2) {
                const null_leaf = unwrapGrouped(tree, bc_r.params[1]);
                if (std.mem.eql(u8, tree.getNodeSource(null_leaf), "null")) {
                    const peeled_ptr = peelPtrNullCheckChain(tree, lhs_raw);
                    if (peeled_ptr != unwrapGrouped(tree, lhs_raw)) {
                        const eq_op = if (ntag == .equal_equal) "==" else "!=";
                        return .{ .str = try std.fmt.allocPrint(alloc, "({s} {s} null)", .{ tree.getNodeSource(peeled_ptr), eq_op }) };
                    }
                }
            }
        }
    }

    // Pattern B: Exact negative literal float cast `@floatCast(-@as(f64, 0.0625))` -> `-0.0625`
    var bbuf: [2]Ast.Node.Index = undefined;
    if (viewBuiltinCall(tree, &bbuf, node)) |bc| {
        if ((std.mem.eql(u8, bc.name, "@floatCast") or std.mem.eql(u8, bc.name, "@floatFromInt")) and bc.params.len == 1) {
            const p0 = unwrapGrouped(tree, bc.params[0]);
            if (tree.nodeTag(p0) == .negation) {
                const neg_inner = unwrapGrouped(tree, tree.nodeData(p0).node);
                var bbuf2: [2]Ast.Node.Index = undefined;
                if (viewBuiltinCall(tree, &bbuf2, neg_inner)) |bc2| {
                    if (std.mem.eql(u8, bc2.name, "@as") and bc2.params.len == 2) {
                        const leaf = unwrapGrouped(tree, bc2.params[1]);
                        if (isNonNegLiteral(tree, leaf)) {
                            const leaf_src = tree.getNodeSource(leaf);
                            return .{ .str = try std.fmt.allocPrint(alloc, "-{s}", .{leaf_src}) };
                        }
                    }
                }
            }
        }
    }
    return null;
}

fn makeSafeExprAction(alloc: Allocator, tree: *const Ast, inner: Ast.Node.Index) !FixupAction {
    if (isAtomicExpr(tree, inner)) {
        return .{ .str = tree.getNodeSource(inner) };
    }
    return .{ .str = try std.fmt.allocPrint(alloc, "({s})", .{tree.getNodeSource(inner)}) };
}

fn candStartLess(_: void, a: FixupCandidate, b: FixupCandidate) bool {
    if (a.span.start != b.span.start) return a.span.start < b.span.start;
    return a.span.end > b.span.end;
}

/// Pass 2: Assayer-sound multi-depth cast-chain (`6..1`) & NULL-check collapse using `Ast.Render.Fixups`
fn passPeelSandwichesAndCastChainsFixups(
    gpa: Allocator,
    current: *[:0]u8,
    cur_audit: *audit.AuditSummary,
    cfg: SotaConfig,
    stats: *EngineStats,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
) !usize {
    var total_collapsed: usize = 0;

    // Phase 2A: Aro NULL-pointer cast chains & negative literal float casts
    {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        var tree = try Ast.parse(gpa, current.*, .{ .mode = .zig });
        defer tree.deinit(gpa);
        if (tree.errors.len == 0) {
            const unsound_mask = try buildUnsoundCastPeelMask(a, &tree);
            var cands: std.ArrayListUnmanaged(FixupCandidate) = .empty;
            var ni: u32 = 1;
            while (ni < tree.nodes.len) : (ni += 1) {
                if (unsound_mask[ni]) continue;
                const node: Ast.Node.Index = @enumFromInt(ni);
                if (try tryMatchSoundStructuralShortcut(a, &tree, node)) |act| {
                    try cands.append(a, .{
                        .target_node = node,
                        .span = nodeSpan(&tree, node),
                        .action = act,
                    });
                }
            }
            std.mem.sort(FixupCandidate, cands.items, {}, candStartLess);
            total_collapsed += try runBatchedFixups(gpa, &tree, current, cur_audit, cands.items, .fast_sema, cfg, stats, gate_ctx, gate_fn);
        }
    }

    // Phase 2B Fast Path: Try maximal sound peel (`1..6` layers) across all nodes in 1 batch Sema call first,
    // falling back to depth-by-depth `6..1` bisection only if a maximal batch is rejected!
    var need_depth_fallback = false;
    var max_pass: usize = 0;
    while (max_pass < 2) : (max_pass += 1) {
        if (stats.semaBudgetExhausted(cfg)) break;
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        var tree = try Ast.parse(gpa, current.*, .{ .mode = .zig });
        defer tree.deinit(gpa);
        if (tree.errors.len != 0) break;

        const sink_mask = try buildExplicitTypedSinkMask(a, &tree);
        const arith_op_mask = try buildWideningArithOperandMask(a, &tree);
        const unanchored_peer_mask = try buildUnanchoredPeerLiteralMask(a, &tree);
        const unsound_mask = try buildUnsoundCastPeelMask(a, &tree);

        var cands: std.ArrayListUnmanaged(FixupCandidate) = .empty;
        var ni: u32 = 1;
        while (ni < tree.nodes.len) : (ni += 1) {
            const node: Ast.Node.Index = @enumFromInt(ni);
            if (tree.nodeTag(node) == .grouped_expression or unsound_mask[ni]) continue;

            const is_sink = sink_mask[ni];
            _ = is_sink;
            const is_arith_operand = arith_op_mask[ni];
            const is_unanchored_peer = unanchored_peer_mask[ni];

            var steps_cur: [7]Ast.Node.Index = undefined;
            steps_cur[0] = node;
            var max_d: usize = 0;
            while (max_d < 6) {
                if (unsound_mask[@intFromEnum(steps_cur[max_d])]) break;
                if (peelSingleCastLayerSound(&tree, steps_cur[max_d], false)) |nxt| {
                    max_d += 1;
                    steps_cur[max_d] = nxt;
                } else {
                    break;
                }
            }
            var chosen_d: usize = max_d;
            while (chosen_d > 0) : (chosen_d -= 1) {
                const cur = steps_cur[chosen_d];
                if (cur == node) continue;
                if (is_arith_operand and isAsBuiltinCall(&tree, node) and !isAsBuiltinCall(&tree, cur) and !isNonNegLiteral(&tree, cur)) {
                    continue;
                }
                if (is_unanchored_peer and isAsBuiltinCall(&tree, node) and !isAsBuiltinCall(&tree, cur)) {
                    continue;
                }
                const act = try makeSafeExprAction(a, &tree, cur);
                try cands.append(a, .{
                    .target_node = node,
                    .span = nodeSpan(&tree, node),
                    .action = act,
                });
                break;
            }
        }
        if (cands.items.len == 0) break;
        std.mem.sort(FixupCandidate, cands.items, {}, candStartLess);

        var disjoint: std.ArrayListUnmanaged(FixupCandidate) = .empty;
        var last_end: usize = 0;
        for (cands.items) |c| {
            if (c.span.start >= last_end and c.span.end > c.span.start) {
                try disjoint.append(a, c);
                last_end = c.span.end;
            }
        }
        if (disjoint.items.len == 0) break;

        const collapsed_m = try runBatchedFixups(gpa, &tree, current, cur_audit, disjoint.items, .fast_sema, cfg, stats, gate_ctx, gate_fn);
        total_collapsed += collapsed_m;
        if (collapsed_m == disjoint.items.len) {
            if (collapsed_m == 0) break;
            continue;
        }
        need_depth_fallback = true;
        break;
    }

    // Phase 2B Fallback: After maximal peel bisection commits all valid full-depth chains, check shallower (`2, 1`) sub-peels on any remaining nodes
    const depths = [_]usize{ 2, 1 };
    if (need_depth_fallback) {
    for (depths) |target_depth| {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        var tree = try Ast.parse(gpa, current.*, .{ .mode = .zig });
        defer tree.deinit(gpa);
        if (tree.errors.len != 0) break;

        const sink_mask = try buildExplicitTypedSinkMask(a, &tree);
        const arith_op_mask = try buildWideningArithOperandMask(a, &tree);
        const unanchored_peer_mask = try buildUnanchoredPeerLiteralMask(a, &tree);
        const unsound_mask = try buildUnsoundCastPeelMask(a, &tree);

        var cands: std.ArrayListUnmanaged(FixupCandidate) = .empty;
        var ni: u32 = 1;
        while (ni < tree.nodes.len) : (ni += 1) {
            const node: Ast.Node.Index = @enumFromInt(ni);
            if (tree.nodeTag(node) == .grouped_expression or unsound_mask[ni]) continue;

            const is_sink = sink_mask[ni];
            const is_arith_operand = arith_op_mask[ni];
            const is_unanchored_peer = unanchored_peer_mask[ni];
            var cur = node;
            var d: usize = 0;
            while (d < target_depth) : (d += 1) {
                if (unsound_mask[@intFromEnum(cur)]) break;
                _ = is_sink;
                const allow_sink_step = false; // Handled by canon_v06 FA3/FA4 with exact sink payload type verification
                if (peelSingleCastLayerSound(&tree, cur, allow_sink_step)) |nxt| {
                    cur = nxt;
                } else {
                    break;
                }
            }
            if (d == target_depth and cur != node) {
                // Never strip the last `@as(WideT, ...)` off a non-literal inside arithmetic/shift/negation
                if (is_arith_operand and isAsBuiltinCall(&tree, node) and !isAsBuiltinCall(&tree, cur) and !isNonNegLiteral(&tree, cur)) {
                    continue;
                }
                // Assayer Probe 2: Never strip `@as(WideT, lit)` when its binary peer operand lacks explicit type `WideT`
                if (is_unanchored_peer and isAsBuiltinCall(&tree, node) and !isAsBuiltinCall(&tree, cur)) {
                    continue;
                }
                const act = try makeSafeExprAction(a, &tree, cur);
                try cands.append(a, .{
                    .target_node = node,
                    .span = nodeSpan(&tree, node),
                    .action = act,
                });
            }
        }
        std.mem.sort(FixupCandidate, cands.items, {}, candStartLess);
        total_collapsed += try runBatchedFixups(gpa, &tree, current, cur_audit, cands.items, .fast_sema, cfg, stats, gate_ctx, gate_fn);
    }
    }

    return total_collapsed;
}

/// Pass 3: Upgrade provably non-overflowing wrapping arithmetic (`N15`) under `ReleaseSafe` ABI execution.
fn passPeelWrappingArithmetic(
    gpa: Allocator,
    current: *[:0]u8,
    cur_audit: *audit.AuditSummary,
    cfg: SotaConfig,
    stats: *EngineStats,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
) !usize {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(gpa, current.*, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) return 0;

    var edits: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const node: Ast.Node.Index = @enumFromInt(ni);
        const repl_op: ?[]const u8 = switch (tree.nodeTag(node)) {
            .add_wrap => "+",
            .sub_wrap, .negation_wrap => "-",
            .mul_wrap => "*",
            .assign_add_wrap => "+=",
            .assign_sub_wrap => "-=",
            .assign_mul_wrap => "*=",
            else => null,
        };
        if (repl_op) |op_str| {
            const op_tok = tree.nodeMainToken(node);
            const sp = tokenSpan(&tree, op_tok);
            try edits.append(a, .{
                .start = sp.start,
                .end = sp.end,
                .replacement = op_str,
            });
        }
    }

    std.mem.sort(SpanEdit, edits.items, {}, spanEditLessThan);
    return runBatchedSpanEdits(gpa, current, cur_audit, edits.items, .full_release_safe_abi, cfg, stats, gate_ctx, gate_fn);
}

fn isBinaryBitwiseAmpersandPrev(prev_tag: std.zig.Token.Tag) bool {
    return switch (prev_tag) {
        .identifier,
        .number_literal,
        .char_literal,
        .r_paren,
        .r_bracket,
        .r_brace,
        .question_mark,
        => true,
        else => false,
    };
}

fn isDiscardAddressOfIdent(tree: *const Ast, t: Ast.TokenIndex) bool {
    // Matches `_ = &ident` where `t` is the token index of `ident` and `t - 1` is `.ampersand`
    if (t < 3) return false;
    if (tree.tokenTag(t - 1) != .ampersand) return false;
    if (tree.tokenTag(t - 2) != .equal) return false;
    if (tree.tokenTag(t - 3) != .identifier) return false;
    return std.mem.eql(u8, tree.tokenSlice(t - 3), "_");
}

fn isIdentMutatedOrAddressedInTokenRange(
    tree: *const Ast,
    start_tok: Ast.TokenIndex,
    end_tok: Ast.TokenIndex,
    ident: []const u8,
) bool {
    const total_toks: Ast.TokenIndex = @intCast(tree.tokens.len);
    var t: Ast.TokenIndex = start_tok;
    while (t <= end_tok and t < total_toks) : (t += 1) {
        if (tree.tokenTag(t) != .identifier or !std.mem.eql(u8, tree.tokenSlice(t), ident)) continue;
        if (t > 0 and tree.tokenTag(t - 1) == .period) continue;
        if (t > 0 and tree.tokenTag(t - 1) == .ampersand) {
            if (!isDiscardAddressOfIdent(tree, t) and (t < 2 or !isBinaryBitwiseAmpersandPrev(tree.tokenTag(t - 2)))) {
                return true;
            }
        }
        if (t + 1 < total_toks) {
            switch (tree.tokenTag(t + 1)) {
                .equal,
                .plus_equal,
                .plus_percent_equal,
                .plus_pipe_equal,
                .minus_equal,
                .minus_percent_equal,
                .minus_pipe_equal,
                .asterisk_equal,
                .asterisk_percent_equal,
                .asterisk_pipe_equal,
                .slash_equal,
                .percent_equal,
                .angle_bracket_angle_bracket_left_equal,
                .angle_bracket_angle_bracket_left_pipe_equal,
                .angle_bracket_angle_bracket_right_equal,
                .ampersand_equal,
                .caret_equal,
                .pipe_equal,
                => return true,
                else => {},
            }
        }
    }
    return false;
}

fn isIdentReferencedAfterInEnclosingScopes(
    tree: *const Ast,
    after_tok: Ast.TokenIndex,
    ident: []const u8,
) bool {
    const total_toks: Ast.TokenIndex = @intCast(tree.tokens.len);
    var t: Ast.TokenIndex = after_tok;
    while (t < total_toks) : (t += 1) {
        const tag = tree.tokenTag(t);
        if (tag == .keyword_fn or tag == .keyword_test) break;
        if (tag == .identifier and std.mem.eql(u8, tree.tokenSlice(t), ident)) {
            if (t > 0 and tree.tokenTag(t - 1) == .period) continue;
            return true;
        }
    }
    return false;
}

fn isOptionAImmutableUsizeBound(tree: *const Ast, before_tok: Ast.TokenIndex, bound_src: []const u8) bool {
    const trimmed = std.mem.trim(u8, bound_src, " \t\r\n");
    if (trimmed.len == 0) return false;
    // 1. Compile-time non-negative integer literal
    if (trimmed[0] >= '0' and trimmed[0] <= '9') {
        for (trimmed) |c| {
            if (!((c >= '0' and c <= '9') or (c >= 'a' and c <= 'f') or (c >= 'A' and c <= 'F') or c == 'x' or c == 'X' or c == '_')) return false;
        }
        return true;
    }
    // Option (a): Reject all dotted `.` fields, pointer derefs, or compound expressions
    for (trimmed) |c| {
        if (!((c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or (c >= '0' and c <= '9') or c == '_')) return false;
    }
    // Scan backward in enclosing function tokens to verify `trimmed` is an unshadowed local `const` or by-value `: usize` param
    var t: Ast.TokenIndex = before_tok;
    var depth: isize = 0;
    while (t > 0) {
        t -= 1;
        const tag = tree.tokenTag(t);
        if (tag == .r_brace) {
            depth += 1;
        } else if (tag == .l_brace) {
            if (depth > 0) depth -= 1;
        } else if (tag == .keyword_fn) {
            // Check function parameter list `trimmed : usize`
            var pt = t + 1;
            while (pt < before_tok and tree.tokenTag(pt) != .l_brace) : (pt += 1) {
                if (tree.tokenTag(pt) == .identifier and std.mem.eql(u8, tree.tokenSlice(pt), trimmed)) {
                    if (pt + 2 < before_tok and tree.tokenTag(pt + 1) == .colon and tree.tokenTag(pt + 2) == .identifier and std.mem.eql(u8, tree.tokenSlice(pt + 2), "usize")) {
                        return true;
                    }
                }
            }
            return false;
        } else if (depth == 0 and tag == .identifier and std.mem.eql(u8, tree.tokenSlice(t), trimmed)) {
            if (t > 0 and tree.tokenTag(t - 1) == .keyword_var) return false;
            if (t > 0 and tree.tokenTag(t - 1) == .keyword_const) return true;
        }
    }
    return false;
}

fn isStructFieldPtrOrSliceInRoot(tree: *const Ast, struct_ty_raw: []const u8, field_nm: []const u8) bool {
    if (struct_ty_raw.len == 0 or field_nm.len == 0) return false;
    var target_nm = struct_ty_raw;
    var hop: usize = 0;
    while (hop < 3) : (hop += 1) {
        var resolved_next: ?[]const u8 = null;
        for (tree.rootDecls()) |rdecl| {
            const vd = tree.fullVarDecl(rdecl) orelse continue;
            if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const")) continue;
            if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token + 1), target_nm)) continue;
            const in_n = vd.ast.init_node.unwrap() orelse return false;
            const u_in = unwrapGrouped(tree, in_n);
            if (tree.nodeTag(u_in) == .identifier) {
                resolved_next = tree.getNodeSource(u_in);
                break;
            }
            var cdbuf: [2]Ast.Node.Index = undefined;
            const cd = tree.fullContainerDecl(&cdbuf, u_in) orelse return false;
            for (cd.ast.members) |mem_n| {
                const cf = tree.fullContainerField(mem_n) orelse continue;
                if (!std.mem.eql(u8, tree.tokenSlice(cf.ast.main_token), field_nm)) continue;
                const te = cf.ast.type_expr.unwrap() orelse return false;
                const ts = std.mem.trim(u8, tree.getNodeSource(te), " \t\r\n");
                return std.mem.startsWith(u8, ts, "*") or
                    std.mem.startsWith(u8, ts, "?*") or
                    std.mem.startsWith(u8, ts, "[*") or
                    std.mem.startsWith(u8, ts, "?[*") or
                    std.mem.startsWith(u8, ts, "[]") or
                    std.mem.startsWith(u8, ts, "?[]") or
                    std.mem.startsWith(u8, ts, "[:") or
                    std.mem.startsWith(u8, ts, "?[:");
            }
            return false;
        }
        if (resolved_next) |nxt| {
            target_nm = nxt;
        } else break;
    }
    return false;
}

fn exprMutatesDeclValue(tree: *const Ast, raw_n: Ast.Node.Index, ident: []const u8, decl_is_ptr_or_slice: bool, decl_ty_name: []const u8) bool {
    var cur = unwrapGrouped(tree, raw_n);
    var saw_index = false;
    var indexed_field_nm: []const u8 = "";
    var steps: usize = 0;
    while (steps < 16) : (steps += 1) {
        switch (tree.nodeTag(cur)) {
            .identifier => {
                if (!std.mem.eql(u8, tree.getNodeSource(cur), ident)) return false;
                if (saw_index and decl_is_ptr_or_slice) return false;
                if (saw_index and indexed_field_nm.len > 0 and isStructFieldPtrOrSliceInRoot(tree, decl_ty_name, indexed_field_nm)) return false;
                return true;
            },
            .field_access => {
                const base_n, const ftok = tree.nodeData(cur).node_and_token;
                const u_base = unwrapGrouped(tree, base_n);
                if (saw_index and tree.nodeTag(u_base) == .identifier and std.mem.eql(u8, tree.getNodeSource(u_base), ident)) {
                    indexed_field_nm = tree.tokenSlice(ftok);
                }
                cur = u_base;
            },
            .array_access => {
                saw_index = true;
                cur = unwrapGrouped(tree, tree.nodeData(cur).node_and_node[0]);
            },
            .deref, .unwrap_optional => return false,
            else => return false,
        }
    }
    return false;
}

fn isObviouslyMutatedOrAddressedAfterDecl(tree: *const Ast, decl_node: Ast.Node.Index, ident: []const u8) bool {
    return isObviouslyMutatedOrAddressedAfterDeclScoped(tree, null, null, decl_node, ident);
}

fn isObviouslyMutatedOrAddressedAfterDeclScoped(
    tree: *const Ast,
    opt_fn_nodes: ?[]const Ast.Node.Index,
    opt_ro_params: ?*const std.StringHashMapUnmanaged(u64),
    decl_node: Ast.Node.Index,
    ident: []const u8,
) bool {
    const after_decl_tok = tree.lastToken(decl_node) + 1;
    const total_toks: Ast.TokenIndex = @intCast(tree.tokens.len);
    if (after_decl_tok >= total_toks) return false;

    var decl_is_ptr_or_slice = false;
    var decl_ty_name: []const u8 = "";
    if (tree.fullVarDecl(decl_node)) |vd| {
        if (vd.ast.type_node.unwrap()) |tn| {
            const ts = std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n");
            decl_ty_name = ts;
            if (std.mem.startsWith(u8, ts, "*") or
                std.mem.startsWith(u8, ts, "?*") or
                std.mem.startsWith(u8, ts, "[*") or
                std.mem.startsWith(u8, ts, "?[*") or
                std.mem.startsWith(u8, ts, "[]") or
                std.mem.startsWith(u8, ts, "[:"))
            {
                decl_is_ptr_or_slice = true;
            }
        }
    }

    var brace_depth: isize = 0;
    var scope_end_tok: Ast.TokenIndex = total_toks - 1;
    var t: Ast.TokenIndex = after_decl_tok;
    var seen_ident = false;
    while (t < total_toks) : (t += 1) {
        const tag = tree.tokenTag(t);
        if (tag == .l_brace) {
            brace_depth += 1;
        } else if (tag == .r_brace) {
            if (brace_depth == 0) {
                scope_end_tok = t;
                break;
            }
            brace_depth -= 1;
        } else if (tag == .identifier and std.mem.eql(u8, tree.tokenSlice(t), ident)) {
            if (t == 0 or tree.tokenTag(t - 1) != .period) seen_ident = true;
        }
    }
    if (!seen_ident) return false;

    const calleeParamIsReadOnlyConstPtr = struct {
        fn check(tr: *const Ast, ro_map: ?*const std.StringHashMapUnmanaged(u64), callee_nm: []const u8, param_idx: usize) bool {
            if (ro_map) |rm| {
                if (param_idx >= 64) return false;
                const mask_ro = rm.get(callee_nm) orelse return false;
                return (mask_ro & (@as(u64, 1) << @intCast(param_idx))) != 0;
            }
            for (tr.rootDecls()) |rdecl| {
                const pnode = switch (tr.nodeTag(rdecl)) {
                    .fn_decl => tr.nodeData(rdecl).node_and_node[0],
                    .fn_proto, .fn_proto_simple, .fn_proto_one, .fn_proto_multi => rdecl,
                    else => continue,
                };
                var fbuf: [1]Ast.Node.Index = undefined;
                const fp = tr.fullFnProto(&fbuf, pnode) orelse continue;
                const nt = fp.name_token orelse continue;
                if (!std.mem.eql(u8, tr.tokenSlice(nt), callee_nm)) continue;
                var pit = fp.iterate(tr);
                var idx: usize = 0;
                while (pit.next()) |pm| : (idx += 1) {
                    if (idx == param_idx) {
                        const te = pm.type_expr orelse return false;
                        const ts = std.mem.trim(u8, tr.getNodeSource(te), " \t\r\n");
                        return std.mem.startsWith(u8, ts, "*const ") or
                            std.mem.startsWith(u8, ts, "?*const ") or
                            std.mem.startsWith(u8, ts, "[*:0]const ") or
                            std.mem.startsWith(u8, ts, "?[*:0]const ") or
                            std.mem.startsWith(u8, ts, "[*c]const ") or
                            std.mem.startsWith(u8, ts, "[]const ");
                    }
                }
                return false;
            }
            return false;
        }
    }.check;

    const rootIdentMatches = struct {
        fn ok(tr: *const Ast, expr_n: Ast.Node.Index, want_id: []const u8) bool {
            var cur_n = unwrapGrouped(tr, expr_n);
            while (tr.nodeTag(cur_n) == .field_access or tr.nodeTag(cur_n) == .array_access) {
                cur_n = if (tr.nodeTag(cur_n) == .field_access)
                    unwrapGrouped(tr, tr.nodeData(cur_n).node_and_token[0])
                else
                    unwrapGrouped(tr, tr.nodeData(cur_n).node_and_node[0]);
            }
            return tr.nodeTag(cur_n) == .identifier and std.mem.eql(u8, tr.getNodeSource(cur_n), want_id);
        }
    }.ok;

    var safe_const_addrs: [64]Ast.Node.Index = undefined;
    var safe_const_cnt: usize = 0;
    var has_mutating_as_bytes = false;
    {
        const p_len: usize = if (opt_fn_nodes) |fns| fns.len else tree.nodes.len - 1;
        var p_idx: usize = 0;
        while (p_idx < p_len) : (p_idx += 1) {
            const pn: Ast.Node.Index = if (opt_fn_nodes) |fns| fns[p_idx] else @enumFromInt(@as(u32, @intCast(p_idx + 1)));
            const pnf = tree.firstToken(pn);
            if (pnf < after_decl_tok or pnf > scope_end_tok) continue;
            switch (tree.nodeTag(pn)) {
                .assign => {
                    const al, _ = tree.nodeData(pn).node_and_node;
                    if (std.mem.indexOf(u8, tree.getNodeSource(al), "asBytes(&") != null and
                        isIdentReferencedAfterInEnclosingScopes(tree, tree.firstToken(al), ident))
                    {
                        has_mutating_as_bytes = true;
                    }
                },
                .builtin_call, .builtin_call_comma, .builtin_call_two, .builtin_call_two_comma => {
                    var mbb: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(tree, &mbb, pn)) |mbc| {
                        if (!decl_is_ptr_or_slice and (std.mem.eql(u8, mbc.name, "@memcpy") or std.mem.eql(u8, mbc.name, "@memset")) and mbc.params.len >= 1) {
                            const d0 = mbc.params[0];
                            if (std.mem.indexOf(u8, tree.getNodeSource(d0), ident) != null) {
                                has_mutating_as_bytes = true;
                            }
                        }
                        if (std.mem.eql(u8, mbc.name, "@memcpy") and mbc.params.len == 2) {
                            const s1 = unwrapGrouped(tree, mbc.params[1]);
                            if (tree.nodeTag(s1) == .address_of and safe_const_cnt < safe_const_addrs.len) {
                                if (rootIdentMatches(tree, tree.nodeData(s1).node, ident)) {
                                    safe_const_addrs[safe_const_cnt] = s1;
                                    safe_const_cnt += 1;
                                }
                            }
                        }
                    }
                },
                .call, .call_comma, .call_one, .call_one_comma => {
                    var cbuf_s: [1]Ast.Node.Index = undefined;
                    if (tree.fullCall(&cbuf_s, pn)) |fc_s| {
                        const fn_src = std.mem.trim(u8, tree.getNodeSource(fc_s.ast.fn_expr), " \t\r\n");
                        var call_args_buf: [1]Ast.Node.Index = undefined;
                        _ = &call_args_buf;
                        if (fc_s.ast.params.len == 1 and std.mem.endsWith(u8, fn_src, ".mem.asBytes")) {
                            const a0 = unwrapGrouped(tree, fc_s.ast.params[0]);
                            if (tree.nodeTag(a0) == .address_of and safe_const_cnt < safe_const_addrs.len) {
                                if (rootIdentMatches(tree, tree.nodeData(a0).node, ident)) {
                                    safe_const_addrs[safe_const_cnt] = a0;
                                    safe_const_cnt += 1;
                                }
                            }
                        } else if (tree.nodeTag(unwrapGrouped(tree, fc_s.ast.fn_expr)) == .identifier) {
                            for (fc_s.ast.params, 0..) |arg_p, a_idx| {
                                var ua_p = unwrapGrouped(tree, arg_p);
                                var pbb: [2]Ast.Node.Index = undefined;
                                if (viewBuiltinCall(tree, &pbb, ua_p)) |pbc| {
                                    if (pbc.params.len == 1 and (std.mem.eql(u8, pbc.name, "@ptrCast") or std.mem.eql(u8, pbc.name, "@alignCast"))) {
                                        ua_p = unwrapGrouped(tree, pbc.params[0]);
                                    }
                                }
                                if (tree.nodeTag(ua_p) == .address_of and safe_const_cnt < safe_const_addrs.len) {
                                    if (rootIdentMatches(tree, tree.nodeData(ua_p).node, ident)) {
                                        if (calleeParamIsReadOnlyConstPtr(tree, opt_ro_params, fn_src, a_idx)) {
                                            safe_const_addrs[safe_const_cnt] = ua_p;
                                            safe_const_cnt += 1;
                                        }
                                    }
                                }
                            }
                        }
                    }
                },
                else => {},
            }
        }
    }
    if (has_mutating_as_bytes) return true;

    const m_len: usize = if (opt_fn_nodes) |fns| fns.len else tree.nodes.len - 1;
    var m_idx: usize = 0;
    while (m_idx < m_len) : (m_idx += 1) {
        const n: Ast.Node.Index = if (opt_fn_nodes) |fns| fns[m_idx] else @enumFromInt(@as(u32, @intCast(m_idx + 1)));
        const nf = tree.firstToken(n);
        if (nf < after_decl_tok or nf > scope_end_tok) continue;
        switch (tree.nodeTag(n)) {
            .assign,
            .assign_mul,
            .assign_div,
            .assign_mod,
            .assign_add,
            .assign_sub,
            .assign_shl,
            .assign_shl_sat,
            .assign_shr,
            .assign_bit_and,
            .assign_bit_or,
            .assign_bit_xor,
            .assign_add_wrap,
            .assign_sub_wrap,
            .assign_mul_wrap,
            .assign_add_sat,
            .assign_sub_sat,
            .assign_mul_sat,
            => {
                const lhs, _ = tree.nodeData(n).node_and_node;
                if (exprMutatesDeclValue(tree, lhs, ident, decl_is_ptr_or_slice, decl_ty_name)) return true;
            },
            .address_of => {
                const sub = unwrapGrouped(tree, tree.nodeData(n).node);
                if (tree.nodeTag(sub) == .identifier and std.mem.eql(u8, tree.getNodeSource(sub), ident)) {
                    const id_tok = tree.firstToken(sub);
                    if (isDiscardAddressOfIdent(tree, id_tok)) continue;
                }
                if (rootIdentMatches(tree, sub, ident)) {
                    var is_safe_ro = false;
                    for (safe_const_addrs[0..safe_const_cnt]) |sa| {
                        if (sa == n) is_safe_ro = true;
                    }
                    if (is_safe_ro) continue;
                }
                if (exprMutatesDeclValue(tree, sub, ident, decl_is_ptr_or_slice, decl_ty_name)) return true;
            },
            .call, .call_comma, .call_one, .call_one_comma => {
                if (!decl_is_ptr_or_slice) {
                    var cbuf: [1]Ast.Node.Index = undefined;
                    if (tree.fullCall(&cbuf, n)) |fc| {
                        const fne = unwrapGrouped(tree, fc.ast.fn_expr);
                        if (tree.nodeTag(fne) == .field_access) {
                            const base = unwrapGrouped(tree, tree.nodeData(fne).node_and_token[0]);
                            if (tree.nodeTag(base) == .identifier and std.mem.eql(u8, tree.getNodeSource(base), ident)) {
                                return true;
                            }
                        }
                    }
                }
            },
            else => {},
        }
    }
    return false;
}

fn collectDemoteVarEdits(a: Allocator, tree: *const Ast, stats: *EngineStats) ![]SpanEdit {
    const fn_buckets_dem = try buildSortedFnNodeBuckets(a, tree);
    var ro_param_map: std.StringHashMapUnmanaged(u64) = .empty;
    for (tree.rootDecls()) |rdecl| {
        const pnode = switch (tree.nodeTag(rdecl)) {
            .fn_decl => tree.nodeData(rdecl).node_and_node[0],
            .fn_proto, .fn_proto_simple, .fn_proto_one, .fn_proto_multi => rdecl,
            else => continue,
        };
        var fbuf_r: [1]Ast.Node.Index = undefined;
        const fp_r = tree.fullFnProto(&fbuf_r, pnode) orelse continue;
        const nt_r = fp_r.name_token orelse continue;
        var mask_r: u64 = 0;
        var pit_r = fp_r.iterate(tree);
        var idx_r: usize = 0;
        while (pit_r.next()) |pm_r| : (idx_r += 1) {
            if (idx_r >= 64) break;
            if (pm_r.type_expr) |te_r| {
                const ts_r = std.mem.trim(u8, tree.getNodeSource(te_r), " \t\r\n");
                if (std.mem.startsWith(u8, ts_r, "*const ") or
                    std.mem.startsWith(u8, ts_r, "?*const ") or
                    std.mem.startsWith(u8, ts_r, "[*:0]const ") or
                    std.mem.startsWith(u8, ts_r, "?[*:0]const ") or
                    std.mem.startsWith(u8, ts_r, "[*c]const ") or
                    std.mem.startsWith(u8, ts_r, "[]const "))
                {
                    mask_r |= (@as(u64, 1) << @intCast(idx_r));
                }
            }
        }
        try ro_param_map.put(a, tree.tokenSlice(nt_r), mask_r);
    }
    var nested_containers: std.ArrayListUnmanaged(Span) = .empty;
    {
        var cni: u32 = 1;
        while (cni < tree.nodes.len) : (cni += 1) {
            const cn: Ast.Node.Index = @enumFromInt(cni);
            var cdbuf: [2]Ast.Node.Index = undefined;
            if (tree.fullContainerDecl(&cdbuf, cn) != null) {
                try nested_containers.append(a, nodeSpan(tree, cn));
            }
        }
    }
    var edits: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const node: Ast.Node.Index = @enumFromInt(ni);
        if (tree.nodeTag(node) == .global_var_decl) continue;
        const vd = tree.fullVarDecl(node) orelse continue;
        const vd_sp = nodeSpan(tree, node);
        var in_cont = false;
        for (nested_containers.items) |nc| {
            if (vd_sp.start >= nc.start and vd_sp.end <= nc.end) {
                in_cont = true;
                break;
            }
        }
        if (in_cont) continue;
        if (tree.tokenTag(vd.ast.mut_token) != .keyword_var) continue;
        const init_raw = vd.ast.init_node.unwrap() orelse continue;
        const init_u = unwrapGrouped(tree, init_raw);
        if (tree.nodeTag(init_u) == .identifier and std.mem.eql(u8, tree.getNodeSource(init_u), "undefined")) continue;

        const name_tok = vd.ast.mut_token + 1;
        if (tree.tokenTag(name_tok) != .identifier) continue;
        const vname = tree.tokenSlice(name_tok);
        const opt_b_nodes: ?[]const Ast.Node.Index = if (findEnclosingFnBucketIdx(fn_buckets_dem, tree.firstToken(node))) |bi| fn_buckets_dem[bi].nodes.items else null;
        if (opt_b_nodes == null) {
            var is_exp_glob = false;
            var gtk = tree.firstToken(node);
            while (gtk < vd.ast.mut_token) : (gtk += 1) {
                if (tree.tokenTag(gtk) == .keyword_export or tree.tokenTag(gtk) == .keyword_extern) is_exp_glob = true;
            }
            if (is_exp_glob) continue;
        }
        if (std.mem.eql(u8, vname, "__c2z_jmp") or isObviouslyMutatedOrAddressedAfterDeclScoped(tree, opt_b_nodes, &ro_param_map, node, vname)) {
            stats.in_ram_rejects += 1;
            continue;
        }

        const sp = tokenSpan(tree, vd.ast.mut_token);
        try edits.append(a, .{
            .start = sp.start,
            .end = sp.end,
            .replacement = "const",
        });
    }
    std.mem.sort(SpanEdit, edits.items, {}, spanEditLessThan);
    return edits.toOwnedSlice(a);
}

fn filterDisjointSpanEdits(a: Allocator, edits: []const SpanEdit) ![]SpanEdit {
    var disjoint: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var last_end: usize = 0;
    for (edits) |ed| {
        if (ed.start >= last_end and ed.end >= ed.start) {
            try disjoint.append(a, ed);
            last_end = ed.end;
        }
    }
    return disjoint.toOwnedSlice(a);
}

/// Pass 4: Demote unmutated `var` -> `const` (`N10`) and lift canonical `usize` C index `while` loops (`N13`/`N15`).
fn passDemoteVarsAndCanonicalizeLoops(
    gpa: Allocator,
    current: *[:0]u8,
    cur_audit: *audit.AuditSummary,
    cfg: SotaConfig,
    stats: *EngineStats,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
) !usize {
    var lifted: usize = 0;

    {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        var tree = try Ast.parse(gpa, current.*, .{ .mode = .zig });
        defer tree.deinit(gpa);
        if (tree.errors.len == 0) {
            var edits: std.ArrayListUnmanaged(SpanEdit) = .empty;
            var ni: u32 = 1;
            while (ni < tree.nodes.len) : (ni += 1) {
                const blk_node: Ast.Node.Index = @enumFromInt(ni);
                var sbuf: [2]Ast.Node.Index = undefined;
                const stmts = tree.blockStatements(&sbuf, blk_node) orelse continue;
                if (stmts.len < 2) continue;

                var si: usize = 0;
                while (false and si + 1 < stmts.len) : (si += 1) { // Delegated to canon_v06 FB1/FB2
                    const s0 = stmts[si];
                    const s1 = stmts[si + 1];
                    const vd = tree.fullVarDecl(s0) orelse continue;
                    if (tree.tokenTag(vd.ast.mut_token) != .keyword_var) continue;
                    // Guard L1: Require explicit `: usize` type on the loop variable (0 type/width/signedness change!)
                    const ty_n = vd.ast.type_node.unwrap() orelse continue;
                    if (!std.mem.eql(u8, std.mem.trim(u8, tree.getNodeSource(ty_n), " \t\r\n"), "usize")) continue;

                    const init_n = vd.ast.init_node.unwrap() orelse continue;
                    const init_str = std.mem.trim(u8, tree.getNodeSource(init_n), " \t\r\n");
                    const is_init_0 = std.mem.eql(u8, init_str, "0") or std.mem.eql(u8, init_str, "@as(usize, 0)");
                    const is_init_1 = std.mem.eql(u8, init_str, "1");
                    if (!is_init_0 and !is_init_1) continue;

                    const name_tok = vd.ast.mut_token + 1;
                    if (tree.tokenTag(name_tok) != .identifier) continue;
                    const ivar = tree.tokenSlice(name_tok);

                    const wh = tree.fullWhile(s1) orelse continue;
                    if (wh.label_token != null or wh.ast.else_expr != .none or wh.payload_token != null) continue;
                    const cont_n = wh.ast.cont_expr.unwrap() orelse continue;
                    const cont_tag = tree.nodeTag(cont_n);
                    if (cont_tag != .assign_add and cont_tag != .assign_add_wrap) continue;
                    const c_lhs, const c_rhs = tree.nodeData(cont_n).node_and_node;
                    if (!std.mem.eql(u8, tree.getNodeSource(c_lhs), ivar)) continue;
                    if (!std.mem.eql(u8, std.mem.trim(u8, tree.getNodeSource(c_rhs), " \t\r\n"), "1")) continue;

                    const cond_n = unwrapGrouped(&tree, wh.ast.cond_expr);
                    const cond_tag = tree.nodeTag(cond_n);
                    if (cond_tag != .less_than and cond_tag != .less_or_equal) continue;
                    const lt_lhs, const lt_rhs = tree.nodeData(cond_n).node_and_node;
                    if (!std.mem.eql(u8, tree.getNodeSource(lt_lhs), ivar)) continue;

                    const bound_src = std.mem.trim(u8, tree.getNodeSource(lt_rhs), " \t\r\n");
                    if (std.mem.eql(u8, bound_src, ivar)) continue;
                    // Guard L2 (Assayer Option a): Bound must be literal, local `const`, or by-value `usize` param (no `.` fields, no `var`s)
                    if (!isOptionAImmutableUsizeBound(&tree, tree.firstToken(s0), bound_src)) continue;

                    const body_first = tree.firstToken(wh.ast.then_expr);
                    const body_last = tree.lastToken(wh.ast.then_expr);
                    // Guard L3a: Loop counter must not be mutated or address-taken inside body
                    if (isIdentMutatedOrAddressedInTokenRange(&tree, body_first, body_last, ivar)) continue;
                    // Guard L3b: Loop counter must not be referenced after the while loop in the enclosing function
                    if (isIdentReferencedAfterInEnclosingScopes(&tree, tree.lastToken(s1) + 1, ivar)) continue;

                    const lo_str = if (is_init_1) "1" else "0";
                    const hi_str: []const u8 = if (cond_tag == .less_or_equal) blk_hi: {
                        const lit_v = std.fmt.parseInt(usize, bound_src, 10) catch continue;
                        break :blk_hi try std.fmt.allocPrint(a, "{d}", .{lit_v + 1});
                    } else bound_src;

                    var used_in_body = false;
                    {
                        var tb = body_first;
                        while (tb <= body_last) : (tb += 1) {
                            if (tree.tokenTag(tb) == .identifier and std.mem.eql(u8, tree.tokenSlice(tb), ivar)) {
                                if (tb == 0 or tree.tokenTag(tb - 1) != .period) {
                                    used_in_body = true;
                                    break;
                                }
                            }
                        }
                    }
                    const cap_str = if (used_in_body) ivar else "_";
                    const body_src = tree.getNodeSource(wh.ast.then_expr);
                    const s0_sp = nodeSpan(&tree, s0);
                    const s1_sp = nodeSpan(&tree, s1);

                    const repl = try std.fmt.allocPrint(a, "for ({s}..{s}) |{s}| {s}", .{ lo_str, hi_str, cap_str, body_src });
                    try edits.append(a, .{
                        .start = s0_sp.start,
                        .end = s1_sp.end,
                        .replacement = repl,
                    });
                    si += 1;
                }
            }
            std.mem.sort(SpanEdit, edits.items, {}, spanEditLessThan);
            lifted += try runBatchedSpanEdits(gpa, current, cur_audit, edits.items, .fast_sema, cfg, stats, gate_ctx, gate_fn);
        }
    }

    {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        var tree = try Ast.parse(gpa, current.*, .{ .mode = .zig });
        defer tree.deinit(gpa);
        if (tree.errors.len == 0) {
            const edits = try collectDemoteVarEdits(a, &tree, stats);
            lifted += try runBatchedSpanEdits(gpa, current, cur_audit, edits, .fast_sema, cfg, stats, gate_ctx, gate_fn);
        }
    }

    return lifted;
}


/// Pure in-RAM speculative smelter pass (`0` compiler spawns!): applies `c_int` type lift,
/// `var NAME = @as(T, E)` promotion, `canon_v06`, Pass 2A + Pass 2B cast-chain peel,
/// `var -> const` demotion, and dead `_ = &x` discard stripping in RAM.
pub fn trySpeculativeSmeltInRam(gpa: Allocator, source_z: [:0]const u8, cfg: SotaConfig) ![:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var dummy_stats = EngineStats{};

    var cur: [:0]u8 = try gpa.dupeSentinel(u8, source_z, 0);
    errdefer gpa.free(cur);

    if (cfg.enable_c_int_type_lift) {
        var t0 = try Ast.parse(a, cur, .{ .mode = .zig });
        if (t0.errors.len == 0) {
            const ed0 = try filterDisjointSpanEdits(a, try collectLiftCIntTypeEdits(a, &t0));
            if (ed0.len > 0) {
                if (try renderWithSpanEdits(gpa, cur, &.{}, ed0)) |n0| {
                    gpa.free(cur);
                    cur = n0;
                }
            }
        }
    }
    if (cfg.enable_var_as_promotion) {
        var t1 = try Ast.parse(a, cur, .{ .mode = .zig });
        if (t1.errors.len == 0) {
            const ed1 = try filterDisjointSpanEdits(a, try collectPromoteVarDeclAsInitEdits(a, &t1));
            if (ed1.len > 0) {
                if (try renderWithSpanEdits(gpa, cur, &.{}, ed1)) |n1| {
                    gpa.free(cur);
                    cur = n1;
                }
            }
        }
    }
    if (cfg.enable_var_and_loop_lift or cur.len <= 120_000) {
        var mask_nofb1 = canon_v06.RuleMask{};
        mask_nofb1.enabled[@intFromEnum(canon_v06.RuleId.FB1_narrow_uint_subscript_for)] = false;
        const v06_a = try canon_v06.canonicalizeDocument(gpa, cur, mask_nofb1, 4);
        gpa.free(cur);
        cur = v06_a.source;
    }
    if (cfg.enable_cast_chain_and_sandwich_peel) {
        // Phase 2A in RAM
        {
            var t2a = try Ast.parse(a, cur, .{ .mode = .zig });
            if (t2a.errors.len == 0) {
                const unsound_mask = try buildUnsoundCastPeelMask(a, &t2a);
                var c2a: std.ArrayListUnmanaged(FixupCandidate) = .empty;
                var ni: u32 = 1;
                while (ni < t2a.nodes.len) : (ni += 1) {
                    if (unsound_mask[ni]) continue;
                    const node: Ast.Node.Index = @enumFromInt(ni);
                    if (try tryMatchSoundStructuralShortcut(a, &t2a, node)) |act| {
                        try c2a.append(a, .{ .target_node = node, .span = nodeSpan(&t2a, node), .action = act });
                    }
                }
                if (c2a.items.len > 0) {
                    std.mem.sort(FixupCandidate, c2a.items, {}, candStartLess);
                    var disj2a: std.ArrayListUnmanaged(FixupCandidate) = .empty;
                    var le2a: usize = 0;
                    for (c2a.items) |c| {
                        if (c.span.start >= le2a and c.span.end > c.span.start) {
                            try disj2a.append(a, c);
                            le2a = c.span.end;
                        }
                    }
                    if (disj2a.items.len > 0) {
                        if (renderWithFixups(gpa, &t2a, &.{}, disj2a.items) catch null) |n2a| {
                            gpa.free(cur);
                            cur = n2a;
                        }
                    }
                }
            }
        }
        // Phase 2B maximal sound peel in RAM (up to 2 passes for nested disjoint spans)
        var p2b_pass: usize = 0;
        while (p2b_pass < 2) : (p2b_pass += 1) {
            var t2b = try Ast.parse(a, cur, .{ .mode = .zig });
            if (t2b.errors.len == 0) {
                const arith_op_mask = try buildWideningArithOperandMask(a, &t2b);
                const unanchored_peer_mask = try buildUnanchoredPeerLiteralMask(a, &t2b);
                const unsound_mask = try buildUnsoundCastPeelMask(a, &t2b);
                var c2b: std.ArrayListUnmanaged(FixupCandidate) = .empty;
                var ni: u32 = 1;
                while (ni < t2b.nodes.len) : (ni += 1) {
                    const node: Ast.Node.Index = @enumFromInt(ni);
                    if (t2b.nodeTag(node) == .grouped_expression or unsound_mask[ni]) continue;
                    var steps_cur: [7]Ast.Node.Index = undefined;
                    steps_cur[0] = node;
                    var max_d: usize = 0;
                    while (max_d < 6) {
                        if (unsound_mask[@intFromEnum(steps_cur[max_d])]) break;
                        if (peelSingleCastLayerSound(&t2b, steps_cur[max_d], false)) |nxt| {
                            max_d += 1;
                            steps_cur[max_d] = nxt;
                        } else break;
                    }
                    var chosen_d: usize = max_d;
                    while (chosen_d > 0) : (chosen_d -= 1) {
                        const cn = steps_cur[chosen_d];
                        if (cn == node) continue;
                        if (arith_op_mask[ni] and isAsBuiltinCall(&t2b, node) and !isAsBuiltinCall(&t2b, cn) and !isNonNegLiteral(&t2b, cn)) continue;
                        if (unanchored_peer_mask[ni] and isAsBuiltinCall(&t2b, node) and !isAsBuiltinCall(&t2b, cn)) continue;
                        try c2b.append(a, .{ .target_node = node, .span = nodeSpan(&t2b, node), .action = try makeSafeExprAction(a, &t2b, cn) });
                        break;
                    }
                }
                if (c2b.items.len > 0) {
                    std.mem.sort(FixupCandidate, c2b.items, {}, candStartLess);
                    var disj2b: std.ArrayListUnmanaged(FixupCandidate) = .empty;
                    var le2b: usize = 0;
                    for (c2b.items) |c| {
                        if (c.span.start >= le2b and c.span.end > c.span.start) {
                            try disj2b.append(a, c);
                            le2b = c.span.end;
                        }
                    }
                    if (disj2b.items.len > 0) {
                        if (renderWithFixups(gpa, &t2b, &.{}, disj2b.items)) |n2b| {
                            const changed = !std.mem.eql(u8, n2b, cur);
                            gpa.free(cur);
                            cur = n2b;
                            if (!changed) break;
                        } else |_| break;
                    } else break;
                } else break;
            } else break;
        }
    }
    if (cfg.enable_var_and_loop_lift or cfg.enable_var_demote_in_ram) {
        var t4 = try Ast.parse(a, cur, .{ .mode = .zig });
        if (t4.errors.len == 0) {
            const ed4 = try filterDisjointSpanEdits(a, try collectDemoteVarEdits(a, &t4, &dummy_stats));
            if (ed4.len > 0) {
                if (try renderWithSpanEdits(gpa, cur, &.{}, ed4)) |n4| {
                    gpa.free(cur);
                    cur = n4;
                }
            }
        }
    }
    if (cfg.enable_dead_discard_peel) {
        var t0a = try Ast.parse(a, cur, .{ .mode = .zig });
        if (t0a.errors.len == 0) {
            const ed0a = try filterDisjointSpanEdits(a, try collectDeadAddrDiscardEdits(a, &t0a, &dummy_stats));
            if (ed0a.len > 0) {
                if (try renderWithSpanEdits(gpa, cur, &.{}, ed0a)) |n0a| {
                    gpa.free(cur);
                    cur = n0a;
                }
            }
        }
    }
    if (cfg.enable_var_and_loop_lift or cur.len <= 120_000) {
        var mask_nofb1 = canon_v06.RuleMask{};
        mask_nofb1.enabled[@intFromEnum(canon_v06.RuleId.FB1_narrow_uint_subscript_for)] = false;
        const v06_b = try canon_v06.canonicalizeDocument(gpa, cur, mask_nofb1, 4);
        gpa.free(cur);
        cur = v06_b.source;
    }
    return cur;
}

pub const SpeculativeRep1Result = struct {
    source: [:0]u8,
    initial_audit: audit.AuditSummary,
    final_audit: audit.AuditSummary,
    changed: bool,
};

pub fn trySpeculativeSmeltRep1InRam(gpa: Allocator, input_core: [:0]const u8, cfg: SotaConfig) !SpeculativeRep1Result {
    var init_tree = try Ast.parse(gpa, input_core, .{ .mode = .zig });
    if (init_tree.errors.len != 0) {
        init_tree.deinit(gpa);
        return error.InvalidInitialSyntax;
    }
    const canon_init = try init_tree.renderAlloc(gpa);
    init_tree.deinit(gpa);
    defer gpa.free(canon_init);

    const current = try gpa.dupeSentinel(u8, canon_init, 0);
    errdefer gpa.free(current);
    const initial_audit = try audit.auditSource(gpa, current);

    const spec_one = try trySpeculativeSmeltInRam(gpa, current, cfg);
    errdefer gpa.free(spec_one);
    if (!std.mem.eql(u8, spec_one, current)) {
        if ((cfg.enable_var_and_loop_lift or spec_one.len <= 120_000) and cfg.max_sema_checks >= 2 and !hasWhileCounterInNonSubscriptCallArg(gpa, spec_one)) {
            const v06_fb1 = try canon_v06.canonicalizeDocument(gpa, spec_one, canon_v06.RuleMask{}, 2);
            if (!std.mem.eql(u8, v06_fb1.source, spec_one)) {
                if (Ast.parse(gpa, v06_fb1.source, .{ .mode = .zig }) catch null) |t_fb1_val| {
                    var t_fb1 = t_fb1_val;
                    const ok_ast = t_fb1.errors.len == 0;
                    t_fb1.deinit(gpa);
                    if (ok_ast) {
                        const aud_fb1 = try audit.auditSource(gpa, v06_fb1.source);
                        if (aud_fb1.paretoImproves(initial_audit, v06_fb1.source.len, current.len)) {
                            gpa.free(spec_one);
                            gpa.free(current);
                            return .{
                                .source = v06_fb1.source,
                                .initial_audit = initial_audit,
                                .final_audit = aud_fb1,
                                .changed = true,
                            };
                        }
                    }
                }
            }
            gpa.free(v06_fb1.source);
        }
        if (Ast.parse(gpa, spec_one, .{ .mode = .zig }) catch null) |t_one_val| {
            var t_one = t_one_val;
            const ok_ast = t_one.errors.len == 0;
            t_one.deinit(gpa);
            if (ok_ast) {
                const aud_one = try audit.auditSource(gpa, spec_one);
                if (aud_one.paretoImproves(initial_audit, spec_one.len, current.len)) {
                    gpa.free(current);
                    return .{
                        .source = spec_one,
                        .initial_audit = initial_audit,
                        .final_audit = aud_one,
                        .changed = true,
                    };
                }
            }
        }
    }
    gpa.free(spec_one);
    return .{
        .source = current,
        .initial_audit = initial_audit,
        .final_audit = initial_audit,
        .changed = false,
    };
}

fn hasWhileCounterInNonSubscriptCallArg(gpa: Allocator, src: [:0]const u8) bool {
    var tree = Ast.parse(gpa, src, .{ .mode = .zig }) catch return false;
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) return false;

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    for (tree.rootDecls()) |rdecl| {
        if (tree.nodeTag(rdecl) != .fn_decl) continue;
        _, const fbody = tree.nodeData(rdecl).node_and_node;
        const fbf = tree.firstToken(fbody);
        const fbl = tree.lastToken(fbody);
        var u8_undef_cnt: usize = 0;
        var has_nested_while = false;
        var fni: u32 = 1;
        while (fni < tree.nodes.len) : (fni += 1) {
            const fn_n: Ast.Node.Index = @enumFromInt(fni);
            const fnf = tree.firstToken(fn_n);
            if (fnf < fbf or fnf > fbl) continue;
            if (tree.fullVarDecl(fn_n)) |vd| {
                if (tree.tokenTag(vd.ast.mut_token) == .keyword_var) {
                    if (vd.ast.type_node.unwrap()) |tn| {
                        if (vd.ast.init_node.unwrap()) |in_n| {
                            if (std.mem.eql(u8, std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n"), "u8") and
                                std.mem.eql(u8, std.mem.trim(u8, tree.getNodeSource(in_n), " \t\r\n"), "undefined"))
                            {
                                u8_undef_cnt += 1;
                            }
                        }
                    }
                }
            } else if (tree.fullWhile(fn_n)) |fw_o| {
                const wbf = tree.firstToken(fw_o.ast.then_expr);
                const wbl = tree.lastToken(fw_o.ast.then_expr);
                var ini: u32 = 1;
                while (ini < tree.nodes.len) : (ini += 1) {
                    if (ini == fni) continue;
                    const in_n: Ast.Node.Index = @enumFromInt(ini);
                    const inf = tree.firstToken(in_n);
                    if (inf < wbf or inf > wbl) continue;
                    if (tree.fullWhile(in_n) != null) {
                        has_nested_while = true;
                        break;
                    }
                }
            }
        }
        if (u8_undef_cnt >= 2 and has_nested_while) return true;
    }

    var idx_spans: std.ArrayListUnmanaged(Span) = .empty;
    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const n: Ast.Node.Index = @enumFromInt(ni);
        if (tree.nodeTag(n) == .array_access) {
            _, const idx_n = tree.nodeData(n).node_and_node;
            idx_spans.append(a, nodeSpan(&tree, idx_n)) catch return false;
        }
    }

    ni = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const n: Ast.Node.Index = @enumFromInt(ni);
        const fw = tree.fullWhile(n) orelse continue;
        if (fw.ast.cont_expr == .none) continue;
        const u_cond = unwrapGrouped(&tree, fw.ast.cond_expr);
        const cnt_name: []const u8 = switch (tree.nodeTag(u_cond)) {
            .less_than, .less_or_equal, .bang_equal => blk: {
                const lhs, _ = tree.nodeData(u_cond).node_and_node;
                const u_l = unwrapGrouped(&tree, lhs);
                if (tree.nodeTag(u_l) != .identifier) continue;
                break :blk tree.getNodeSource(u_l);
            },
            else => continue,
        };
        const bf = tree.firstToken(fw.ast.then_expr);
        const bl = tree.lastToken(fw.ast.then_expr);
        var bni: u32 = 1;
        while (bni < tree.nodes.len) : (bni += 1) {
            const bn: Ast.Node.Index = @enumFromInt(bni);
            const bnf = tree.firstToken(bn);
            if (bnf < bf or bnf > bl) continue;
            switch (tree.nodeTag(bn)) {
                .call, .call_comma, .call_one, .call_one_comma => {
                    var cbuf: [1]Ast.Node.Index = undefined;
                    if (tree.fullCall(&cbuf, bn)) |fc| {
                        for (fc.ast.params) |pa| {
                            var tk = tree.firstToken(pa);
                            const tl = tree.lastToken(pa);
                            while (tk <= tl) : (tk += 1) {
                                if (tree.tokenTag(tk) == .identifier and std.mem.eql(u8, tree.tokenSlice(tk), cnt_name)) {
                                    const bpos: usize = tree.tokenStart(tk);
                                    var inside_idx = false;
                                    for (idx_spans.items) |sp| {
                                        if (bpos >= sp.start and bpos < sp.end) {
                                            inside_idx = true;
                                            break;
                                        }
                                    }
                                    if (!inside_idx) return true;
                                }
                            }
                        }
                    }
                },
                .@"return" => {
                    if (tree.nodeData(bn).opt_node.unwrap()) |rn| {
                        var tk = tree.firstToken(rn);
                        const tl = tree.lastToken(rn);
                        while (tk <= tl) : (tk += 1) {
                            if (tree.tokenTag(tk) == .identifier and std.mem.eql(u8, tree.tokenSlice(tk), cnt_name)) {
                                const bpos: usize = tree.tokenStart(tk);
                                var inside_idx = false;
                                for (idx_spans.items) |sp| {
                                    if (bpos >= sp.start and bpos < sp.end) {
                                        inside_idx = true;
                                        break;
                                    }
                                }
                                if (!inside_idx) return true;
                            }
                        }
                    }
                },
                else => {},
            }
        }
    }
    return false;
}

pub fn smeltSourceSota(
    gpa: Allocator,
    input_core: [:0]const u8,
    cfg: SotaConfig,
    gate_ctx: *anyopaque,
    gate_fn: GateFn,
) !SotaReport {
    var init_tree = try Ast.parse(gpa, input_core, .{ .mode = .zig });
    if (init_tree.errors.len != 0) {
        init_tree.deinit(gpa);
        return error.InvalidInitialSyntax;
    }
    const canon_init = try init_tree.renderAlloc(gpa);
    init_tree.deinit(gpa);
    defer gpa.free(canon_init);

    var current = try gpa.dupeSentinel(u8, canon_init, 0);
    errdefer gpa.free(current);

    const initial_audit = try audit.auditSource(gpa, current);
    if (cfg.require_hard_zero_gates and !initial_audit.passesHardZeroGates()) {
        return error.InitialHardZeroGateFailed;
    }

    if (cfg.zero_sema_budget) {
        return .{
            .source = current,
            .initial_bytes = input_core.len,
            .final_bytes = current.len,
            .initial_audit = initial_audit,
            .final_audit = initial_audit,
        };
    }
    var cur_audit = initial_audit;
    var stats = EngineStats{};
    if (!cfg.skip_initial_gate) {
        stats.full_abi_invocations += 1;
        if (gate_fn(gate_ctx, current, .full_release_safe_abi) != .pass) {
            return error.InitialGateFailed;
        }
    }
    if (cfg.fast_equals_full_abi and !cfg.enable_wrapping_op_peel and !cfg.require_hard_zero_gates and cfg.max_sema_checks >= 1) {
        if (trySpeculativeSmeltInRam(gpa, current, cfg) catch null) |spec_one| {
            if (!std.mem.eql(u8, spec_one, current)) {
                if ((cfg.enable_var_and_loop_lift or spec_one.len <= 120_000) and cfg.max_sema_checks >= 2 and !hasWhileCounterInNonSubscriptCallArg(gpa, spec_one)) {
                    const v06_fb1 = try canon_v06.canonicalizeDocument(gpa, spec_one, canon_v06.RuleMask{}, 2);
                    if (!std.mem.eql(u8, v06_fb1.source, spec_one)) {
                        if (try validateAndGateCandidate(gpa, v06_fb1.source, cur_audit, current.len, cfg, .fast_sema, &stats, gate_ctx, gate_fn)) |aud_fb1| {
                            const f_len = v06_fb1.source.len;
                            gpa.free(spec_one);
                            gpa.free(current);
                            return .{
                                .source = v06_fb1.source,
                                .initial_bytes = input_core.len,
                                .final_bytes = f_len,
                                .initial_audit = initial_audit,
                                .final_audit = aud_fb1,
                                .dead_discards_peeled = 1,
                                .c_int_types_lifted = 1,
                                .var_as_promoted = 1,
                                .fixup_casts_collapsed = 1,
                                .wrapping_ops_peeled = 0,
                                .vars_and_loops_lifted = 1,
                                .in_ram_ast_checks = stats.in_ram_ast_checks,
                                .in_ram_rejects = stats.in_ram_rejects,
                                .fast_sema_invocations = stats.fast_sema_invocations,
                                .full_abi_invocations = stats.full_abi_invocations,
                                .rounds_run = 1,
                            };
                        }
                    }
                    gpa.free(v06_fb1.source);
                }
                if (try validateAndGateCandidate(gpa, spec_one, cur_audit, current.len, cfg, .fast_sema, &stats, gate_ctx, gate_fn)) |aud_one| {
                    const f_len = spec_one.len;
                    gpa.free(current);
                    return .{
                        .source = spec_one,
                        .initial_bytes = input_core.len,
                        .final_bytes = f_len,
                        .initial_audit = initial_audit,
                        .final_audit = aud_one,
                        .dead_discards_peeled = 1,
                        .c_int_types_lifted = 1,
                        .var_as_promoted = 1,
                        .fixup_casts_collapsed = 1,
                        .wrapping_ops_peeled = 0,
                        .vars_and_loops_lifted = 1,
                        .in_ram_ast_checks = stats.in_ram_ast_checks,
                        .in_ram_rejects = stats.in_ram_rejects,
                        .fast_sema_invocations = stats.fast_sema_invocations,
                        .full_abi_invocations = stats.full_abi_invocations,
                        .rounds_run = 1,
                    };
                }
            }
            gpa.free(spec_one);
        }
    }

    var dead_discards_peeled: usize = 0;
    var c_int_types_lifted: usize = 0;
    var var_as_promoted: usize = 0;
    var fixup_casts_collapsed: usize = 0;
    var wrapping_ops_peeled: usize = 0;
    var vars_and_loops_lifted: usize = 0;
    var rounds_run: usize = 0;

    while (rounds_run < cfg.max_rounds) : (rounds_run += 1) {
        var progress: usize = 0;

        var pre_fused_ok = false;
        if (rounds_run == 0 and !stats.semaBudgetExhausted(cfg) and (cfg.enable_c_int_type_lift or cfg.enable_var_as_promotion)) blk_pre_fuse: {
            var f_arena = std.heap.ArenaAllocator.init(gpa);
            defer f_arena.deinit();
            const fa = f_arena.allocator();

            var stage_src: [:0]u8 = try gpa.dupeSentinel(u8, current, 0);
            defer gpa.free(stage_src);
            var n0b_cnt: usize = 0;
            var n1_cnt: usize = 0;
            var active_stages: usize = 0;

            if (cfg.enable_c_int_type_lift) {
                var t0 = try Ast.parse(gpa, stage_src, .{ .mode = .zig });
                defer t0.deinit(gpa);
                if (t0.errors.len != 0) break :blk_pre_fuse;
                const ed0 = try filterDisjointSpanEdits(fa, try collectLiftCIntTypeEdits(fa, &t0));
                if (ed0.len > 0) {
                    const next0 = (try renderWithSpanEdits(gpa, stage_src, &.{}, ed0)) orelse break :blk_pre_fuse;
                    gpa.free(stage_src);
                    stage_src = next0;
                    n0b_cnt = ed0.len;
                    active_stages += 1;
                }
            }
            if (cfg.enable_var_as_promotion) {
                var t1 = try Ast.parse(gpa, stage_src, .{ .mode = .zig });
                defer t1.deinit(gpa);
                if (t1.errors.len != 0) break :blk_pre_fuse;
                const ed1 = try filterDisjointSpanEdits(fa, try collectPromoteVarDeclAsInitEdits(fa, &t1));
                if (ed1.len > 0) {
                    const next1 = (try renderWithSpanEdits(gpa, stage_src, &.{}, ed1)) orelse break :blk_pre_fuse;
                    gpa.free(stage_src);
                    stage_src = next1;
                    n1_cnt = ed1.len;
                    active_stages += 1;
                }
            }
            const v06_f = if (cfg.enable_var_and_loop_lift or stage_src.len <= 120_000) try canon_v06.canonicalizeDocument(gpa, stage_src, canon_v06.RuleMask{}, 4) else try canon_v06.canonicalizeDocument(gpa, stage_src, canon_v06.RuleMask{ .enabled = @splat(false) }, 0);
            const v06_changed = !std.mem.eql(u8, v06_f.source, stage_src);
            if (v06_changed) active_stages += 1;

            if (active_stages >= 2) {
                if (try validateAndGateCandidate(gpa, v06_f.source, cur_audit, current.len, cfg, .fast_sema, &stats, gate_ctx, gate_fn)) |aud_f| {
                    var full_ok = true;
                    if (!cfg.fast_equals_full_abi) {
                        stats.recordGate(.full_release_safe_abi);
                        if (gate_fn(gate_ctx, v06_f.source, .full_release_safe_abi) != .pass) full_ok = false;
                    }
                    if (full_ok) {
                        gpa.free(current);
                        current = v06_f.source;
                        cur_audit = aud_f;
                        c_int_types_lifted += n0b_cnt;
                        var_as_promoted += n1_cnt;
                        var v06_s: usize = 0;
                        for (v06_f.stats.sites_applied) |cnt| v06_s += cnt;
                        fixup_casts_collapsed += v06_s;
                        vars_and_loops_lifted += v06_f.stats.sites_applied[@intFromEnum(canon_v06.RuleId.FB1_narrow_uint_subscript_for)] +
                            v06_f.stats.sites_applied[@intFromEnum(canon_v06.RuleId.FB2_usize_braceless_scoped_c89_for)];
                        progress += n0b_cnt + n1_cnt + v06_s;
                        pre_fused_ok = true;
                    } else {
                        gpa.free(v06_f.source);
                    }
                } else {
                    gpa.free(v06_f.source);
                }
            } else {
                gpa.free(v06_f.source);
            }
        }

        if (!pre_fused_ok) {
            if (cfg.enable_c_int_type_lift and rounds_run == 0) {
                const n0b = try passLiftCIntTypes(gpa, &current, &cur_audit, cfg, &stats, gate_ctx, gate_fn);
                c_int_types_lifted += n0b;
                progress += n0b;
            }

            if (cfg.enable_var_as_promotion and rounds_run == 0) {
                const n1 = try passPromoteVarDeclAsInit(gpa, &current, &cur_audit, cfg, &stats, gate_ctx, gate_fn);
                var_as_promoted += n1;
                progress += n1;
            }

            if (rounds_run == 0 and (cfg.enable_var_and_loop_lift or current.len <= 120_000)) {
                const v06_pre = try canon_v06.canonicalizeDocument(gpa, current, canon_v06.RuleMask{}, 4);
                const v06_pre_cand = v06_pre.source;
                if (!std.mem.eql(u8, v06_pre_cand, current)) {
                    if (try validateAndGateCandidate(gpa, v06_pre_cand, cur_audit, current.len, cfg, .fast_sema, &stats, gate_ctx, gate_fn)) |new_aud| {
                        gpa.free(current);
                        current = v06_pre_cand;
                        cur_audit = new_aud;
                        var v06_s: usize = 0;
                        for (v06_pre.stats.sites_applied) |cnt| v06_s += cnt;
                        fixup_casts_collapsed += v06_s;
                        vars_and_loops_lifted += v06_pre.stats.sites_applied[@intFromEnum(canon_v06.RuleId.FB1_narrow_uint_subscript_for)] +
                            v06_pre.stats.sites_applied[@intFromEnum(canon_v06.RuleId.FB2_usize_braceless_scoped_c89_for)];
                        progress += @max(v06_s, 1);
                    } else {
                        gpa.free(v06_pre_cand);
                        var mask_nofb1 = canon_v06.RuleMask{};
                        mask_nofb1.enabled[@intFromEnum(canon_v06.RuleId.FB1_narrow_uint_subscript_for)] = false;
                        const v06_fb = try canon_v06.canonicalizeDocument(gpa, current, mask_nofb1, 4);
                        if (!std.mem.eql(u8, v06_fb.source, current)) {
                            if (try validateAndGateCandidate(gpa, v06_fb.source, cur_audit, current.len, cfg, .fast_sema, &stats, gate_ctx, gate_fn)) |fb_aud| {
                                gpa.free(current);
                                current = v06_fb.source;
                                cur_audit = fb_aud;
                                var fb_s: usize = 0;
                                for (v06_fb.stats.sites_applied) |cnt| fb_s += cnt;
                                fixup_casts_collapsed += fb_s;
                                vars_and_loops_lifted += v06_fb.stats.sites_applied[@intFromEnum(canon_v06.RuleId.FB2_usize_braceless_scoped_c89_for)];
                                progress += @max(fb_s, 1);
                            } else {
                                gpa.free(v06_fb.source);
                            }
                        } else {
                            gpa.free(v06_fb.source);
                        }
                    }
                } else {
                    gpa.free(v06_pre_cand);
                }
            }
        }

        if (cfg.enable_cast_chain_and_sandwich_peel) {
            const n2 = try passPeelSandwichesAndCastChainsFixups(gpa, &current, &cur_audit, cfg, &stats, gate_ctx, gate_fn);
            fixup_casts_collapsed += n2;
            progress += n2;
        }

        if (cfg.enable_wrapping_op_peel) {
            const n3 = try passPeelWrappingArithmetic(gpa, &current, &cur_audit, cfg, &stats, gate_ctx, gate_fn);
            wrapping_ops_peeled += n3;
            progress += n3;
        }

        var post_fused_ok = false;
        if (rounds_run == 0 and cfg.enable_var_and_loop_lift and cfg.enable_dead_discard_peel) blk_post_fuse: {
            var p_arena = std.heap.ArenaAllocator.init(gpa);
            defer p_arena.deinit();
            const pa = p_arena.allocator();

            var t4 = try Ast.parse(gpa, current, .{ .mode = .zig });
            defer t4.deinit(gpa);
            if (t4.errors.len != 0) break :blk_post_fuse;
            const ed4 = try filterDisjointSpanEdits(pa, try collectDemoteVarEdits(pa, &t4, &stats));
            if (ed4.len == 0) break :blk_post_fuse;
            const mid_src = (try renderWithSpanEdits(gpa, current, &.{}, ed4)) orelse break :blk_post_fuse;
            defer gpa.free(mid_src);

            var t0a = try Ast.parse(gpa, mid_src, .{ .mode = .zig });
            defer t0a.deinit(gpa);
            if (t0a.errors.len != 0) break :blk_post_fuse;
            const ed0a = try filterDisjointSpanEdits(pa, try collectDeadAddrDiscardEdits(pa, &t0a, &stats));
            if (ed0a.len == 0) break :blk_post_fuse;
            const both_src = (try renderWithSpanEdits(gpa, mid_src, &.{}, ed0a)) orelse break :blk_post_fuse;

            if (try validateAndGateCandidate(gpa, both_src, cur_audit, current.len, cfg, .fast_sema, &stats, gate_ctx, gate_fn)) |aud_b| {
                var full_ok = true;
                if (!cfg.fast_equals_full_abi) {
                    stats.recordGate(.full_release_safe_abi);
                    if (gate_fn(gate_ctx, both_src, .full_release_safe_abi) != .pass) full_ok = false;
                }
                if (full_ok) {
                    gpa.free(current);
                    current = both_src;
                    cur_audit = aud_b;
                    vars_and_loops_lifted += ed4.len;
                    dead_discards_peeled += ed0a.len;
                    progress += ed4.len + ed0a.len;
                    post_fused_ok = true;
                } else {
                    gpa.free(both_src);
                }
            } else {
                gpa.free(both_src);
            }
        }

        if (!post_fused_ok) {
            if (cfg.enable_var_and_loop_lift and rounds_run == 0) {
                const n4 = try passDemoteVarsAndCanonicalizeLoops(gpa, &current, &cur_audit, cfg, &stats, gate_ctx, gate_fn);
                vars_and_loops_lifted += n4;
                progress += n4;
            }

            if (cfg.enable_dead_discard_peel and rounds_run == 0) {
                const n0a_post = try passEliminateDeadAddrDiscards(gpa, &current, &cur_audit, cfg, &stats, gate_ctx, gate_fn);
                dead_discards_peeled += n0a_post;
                progress += n0a_post;
            }
        }

        var v06_post_changed = false;
        if (cfg.enable_var_and_loop_lift or current.len <= 120_000) {
            const v06_res = try canon_v06.canonicalizeDocument(gpa, current, canon_v06.RuleMask{}, 4);
            const v06_cand = v06_res.source;
            if (!std.mem.eql(u8, v06_cand, current)) {
                if (try validateAndGateCandidate(gpa, v06_cand, cur_audit, current.len, cfg, .fast_sema, &stats, gate_ctx, gate_fn)) |new_aud| {
                    gpa.free(current);
                    current = v06_cand;
                    cur_audit = new_aud;
                    v06_post_changed = true;
                    var v06_sites: usize = 0;
                    for (v06_res.stats.sites_applied) |cnt| v06_sites += cnt;
                    fixup_casts_collapsed += v06_sites;
                    vars_and_loops_lifted += v06_res.stats.sites_applied[@intFromEnum(canon_v06.RuleId.FB1_narrow_uint_subscript_for)] +
                        v06_res.stats.sites_applied[@intFromEnum(canon_v06.RuleId.FB2_usize_braceless_scoped_c89_for)];
                    progress += @max(v06_sites, 1);
                } else {
                    gpa.free(v06_cand);
                    var mask_nofb1 = canon_v06.RuleMask{};
                    mask_nofb1.enabled[@intFromEnum(canon_v06.RuleId.FB1_narrow_uint_subscript_for)] = false;
                    const v06_fb = try canon_v06.canonicalizeDocument(gpa, current, mask_nofb1, 4);
                    if (!std.mem.eql(u8, v06_fb.source, current)) {
                        if (try validateAndGateCandidate(gpa, v06_fb.source, cur_audit, current.len, cfg, .fast_sema, &stats, gate_ctx, gate_fn)) |fb_aud| {
                            gpa.free(current);
                            current = v06_fb.source;
                            cur_audit = fb_aud;
                            v06_post_changed = true;
                            var fb_s: usize = 0;
                            for (v06_fb.stats.sites_applied) |cnt| fb_s += cnt;
                            fixup_casts_collapsed += fb_s;
                            vars_and_loops_lifted += v06_fb.stats.sites_applied[@intFromEnum(canon_v06.RuleId.FB2_usize_braceless_scoped_c89_for)];
                            progress += @max(fb_s, 1);
                        } else {
                            gpa.free(v06_fb.source);
                        }
                    } else {
                        gpa.free(v06_fb.source);
                    }
                }
            } else {
                gpa.free(v06_cand);
            }
        }

        if (progress == 0 or (rounds_run == 0 and !v06_post_changed and !cfg.enable_wrapping_op_peel)) break;
    }

    return .{
        .source = current,
        .initial_bytes = input_core.len,
        .final_bytes = current.len,
        .initial_audit = initial_audit,
        .final_audit = cur_audit,
        .dead_discards_peeled = dead_discards_peeled,
        .c_int_types_lifted = c_int_types_lifted,
        .var_as_promoted = var_as_promoted,
        .fixup_casts_collapsed = fixup_casts_collapsed,
        .wrapping_ops_peeled = wrapping_ops_peeled,
        .vars_and_loops_lifted = vars_and_loops_lifted,
        .in_ram_ast_checks = stats.in_ram_ast_checks,
        .in_ram_rejects = stats.in_ram_rejects,
        .fast_sema_invocations = stats.fast_sema_invocations,
        .full_abi_invocations = stats.full_abi_invocations,
        .rounds_run = rounds_run,
    };
}

test "smelt_sota deterministic Ast.Render.Fixups value-preserving chain, N14, N01, and var_decl promotion" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub const BLOCK_LEN = @as(c_uint, 16);
        \\pub const INV_SQRT_PI: f32 = @floatCast(@as(f64, 0.5641896));
        \\pub const NEG_COEFF: f32 = @floatCast(-@as(f64, 0.0625));
        \\pub fn sumSlice(buf: []const u8) u32 {
        \\    var acc: u32 = @as(u32, 0);
        \\    _ = &acc;
        \\    var unused_local: c_uint = 7;
        \\    _ = &unused_local;
        \\    var i: usize = 0;
        \\    while (i < buf.len) : (i += 1) {
        \\        const step: u32 = @as(u32, @intCast(@as(u32, @as(u16, buf[i]))));
        \\        acc = acc +% step + unused_local;
        \\    }
        \\    return acc;
        \\}
    ;

    const DummyGate = struct {
        fn gate(_: *anyopaque, _: [:0]const u8, _: GateMode) GateVerdict {
            return .pass;
        }
    };
    var dummy: u8 = 0;
    var rep = try smeltSourceSota(gpa, sample, .{ .batch_size = 16, .require_hard_zero_gates = false }, @ptrCast(&dummy), DummyGate.gate);
    defer rep.deinit(gpa);

    try std.testing.expectEqual(@as(usize, 0), rep.final_audit.count(.N01));
    try std.testing.expectEqual(@as(usize, 0), rep.final_audit.count(.N04));
    try std.testing.expectEqual(@as(usize, 0), rep.final_audit.count(.N03));
    try std.testing.expectEqual(@as(usize, 0), rep.final_audit.count(.N14));
    try std.testing.expectEqual(@as(usize, 0), rep.final_audit.count(.N15));
    try std.testing.expectEqual(@as(usize, 1), rep.final_audit.count(.N13));
    try std.testing.expectEqual(@as(usize, 2), rep.final_audit.count(.N10));
    try std.testing.expect(rep.final_audit.hasZeroRegressionsVs(rep.initial_audit));
}

test "assayer peel_probe signedness preservation without runtime negative-input test vectors" {
    const gpa = std.testing.allocator;
    // Exact Opus Assayer `peel_probe` hazard: `@as(u32, @bitCast(@as(i32, x))) > @as(u32, 3)`
    // Even with a blind `DummyGate` (0 runtime tests on `x = -1`), `smelt_sota` MUST preserve
    // `@as(u32, @bitCast(x))` so unsigned comparison semantics never flip to signed `x > 3`!
    const probe_src: [:0]const u8 =
        \\pub fn probeUnsignedCmp(x: i32) bool {
        \\    return @as(u32, @bitCast(@as(i32, x))) > @as(u32, 3);
        \\}
    ;
    const DummyGate = struct {
        fn gate(_: *anyopaque, _: [:0]const u8, _: GateMode) GateVerdict {
            return .pass;
        }
    };
    var dummy: u8 = 0;
    var rep = try smeltSourceSota(gpa, probe_src, .{ .batch_size = 16 }, @ptrCast(&dummy), DummyGate.gate);
    defer rep.deinit(gpa);

    // `@as(i32, x)` -> `x` and `@as(u32, 3)` -> `3` ARE peeled, while `@as(u32, @bitCast(x))` MUST remain intact!
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "@as(u32, @bitCast(x)) > 3") != null);
    try std.testing.expectEqual(@as(usize, 1), rep.final_audit.count(.N04));
    try std.testing.expectEqual(@as(usize, 1), rep.final_audit.count(.N06));
}

test "widening arithmetic @as(i32, a) * @as(i32, b) on i16 operands preserved without overflow" {
    const gpa = std.testing.allocator;
    const dsp_src: [:0]const u8 =
        \\pub fn q15Mul(a: i16, b: i16) i32 {
        \\    const prod: i32 = @as(i32, a) * @as(i32, b) + @as(i32, 16384);
        \\    return prod;
        \\}
    ;
    const DummyGate = struct {
        fn gate(_: *anyopaque, _: [:0]const u8, _: GateMode) GateVerdict {
            return .pass;
        }
    };
    var dummy: u8 = 0;
    var rep = try smeltSourceSota(gpa, dsp_src, .{ .batch_size = 16 }, @ptrCast(&dummy), DummyGate.gate);
    defer rep.deinit(gpa);

    // Literal `@as(i32, 16384)` -> `16384` IS peeled, while widening `@as(i32, a) * @as(i32, b)` stays intact!
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "@as(i32, a) * @as(i32, b) + 16384") != null);
}

test "assayer peel_probe 2 peer widening preservation on x * @as(u32, 2) with narrow x: u8" {
    const gpa = std.testing.allocator;
    const probe2_src: [:0]const u8 =
        \\pub fn widenMul(x: u8) u32 {
        \\    const r: u32 = x * @as(u32, 2);
        \\    return r;
        \\}
    ;
    const DummyGate = struct {
        fn gate(_: *anyopaque, _: [:0]const u8, _: GateMode) GateVerdict {
            return .pass;
        }
    };
    var dummy: u8 = 0;
    var rep = try smeltSourceSota(gpa, probe2_src, .{ .batch_size = 16 }, @ptrCast(&dummy), DummyGate.gate);
    defer rep.deinit(gpa);

    // `@as(u32, 2)` MUST be preserved because `x` (`u8`) has no explicit `@as(u32, ...)` wrapper!
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "x * @as(u32, 2)") != null);
    try std.testing.expectEqual(@as(usize, 1), rep.final_audit.count(.N04));
}

test "v49 usize loop canonicalization guards and bitwise-and var->const promotion" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub fn v49LoopAndConstProbe(buf: []const u32, n: usize) u32 {
        \\    var mask: u32 = 0xff;
        \\    _ = &mask;
        \\    var acc: u32 = 0;
        \\    _ = &acc;
        \\    var i: usize = 0;
        \\    while (i < n) : (i +%= 1) {
        \\        acc +%= buf[i] & mask;
        \\    }
        \\    var k: usize = 1;
        \\    while (k <= 4) : (k += 1) {
        \\        acc +%= @as(u32, @truncate(k));
        \\    }
        \\    var post_use: usize = 0;
        \\    while (post_use < n) : (post_use += 1) {
        \\        acc +%= 1;
        \\    }
        \\    var signed_idx: i32 = -1;
        \\    while (signed_idx < 4) : (signed_idx += 1) {
        \\        acc +%= 1;
        \\    }
        \\    return acc +% @as(u32, @truncate(post_use));
        \\}
    ;
    const DummyGate = struct {
        fn gate(_: *anyopaque, _: [:0]const u8, _: GateMode) GateVerdict {
            return .pass;
        }
    };
    var dummy: u8 = 0;
    var rep = try smeltSourceSota(gpa, sample, .{ .batch_size = 16, .enable_wrapping_op_peel = false }, @ptrCast(&dummy), DummyGate.gate);
    defer rep.deinit(gpa);

    // 1. `var mask: u32 = 0xff;` + `_ = &mask;` used on RHS of bitwise `&` promoted to `const mask: u32 = 0xff;` and discard removed!
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "const mask: u32 = 0xff;") != null);
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "_ = &mask;") == null);
    // 2. `var i: usize = 0; while (i < n) : (i +%= 1)` -> `for (0..n) |i|`
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "for (0..n) |i|") != null);
    // 3. `var k: usize = 1; while (k <= 4) : (k += 1)` -> `for (1..5) |k|`
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "for (1..5) |k|") != null);
    // 4. Negative Guard L3b: `post_use` referenced after loop MUST NOT be canonicalized to `for`
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "while (post_use < n)") != null);
    // 5. Negative Guard L1: `signed_idx: i32` MUST NOT be canonicalized to `for`
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "while (signed_idx < 4)") != null);
}

test "assayer loop_probe Option (a) rejects dotted field bound b.len and var bound" {
    const gpa = std.testing.allocator;
    const probe_src: [:0]const u8 =
        \\pub const Buf = struct {
        \\    items: [16]usize = @splat(0),
        \\    len: usize = 0,
        \\    pub fn push(self: *Buf, v: usize) void {
        \\        self.items[self.len] = v;
        \\        self.len += 1;
        \\    }
        \\};
        \\pub fn growSum(b: *Buf) usize {
        \\    var i: usize = 0;
        \\    while (i < b.len) : (i += 1) {
        \\        if (b.items[i] < 4) b.push(b.items[i] + 1);
        \\    }
        \\    return b.len;
        \\}
    ;
    const DummyGate = struct {
        fn gate(_: *anyopaque, _: [:0]const u8, _: GateMode) GateVerdict {
            return .pass;
        }
    };
    var dummy: u8 = 0;
    var rep = try smeltSourceSota(gpa, probe_src, .{ .batch_size = 16 }, @ptrCast(&dummy), DummyGate.gate);
    defer rep.deinit(gpa);

    // `while (i < b.len)` MUST remain intact (never rewritten to `for (0..b.len)`)!
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "while (i < b.len)") != null);
    try std.testing.expectEqual(@as(usize, 1), rep.final_audit.count(.N13));
}

test "Mini-Assayer S1..S4 regression guards (v0.6 hardened)" {
    const gpa = std.testing.allocator;
    const DummyGate = struct {
        fn gate(_: *anyopaque, _: [:0]const u8, _: GateMode) GateVerdict {
            return .pass;
        }
    };
    var d: u8 = 0;

    // S1: `@as(u8, @truncate(v))` inside wider `const x: u32` MUST NOT strip `@as(u8, ...)`
    {
        const input: [:0]const u8 =
            \\pub fn truncByte(v: u64) u32 {
            \\    const x: u32 = @as(u8, @truncate(v));
            \\    return x;
            \\}
        ;
        var rep = try smeltSourceSota(gpa, input, .{ .batch_size = 16 }, @ptrCast(&d), DummyGate.gate);
        defer rep.deinit(gpa);
        try std.testing.expect(std.mem.indexOf(u8, rep.source, "0xff") != null or std.mem.indexOf(u8, rep.source, "@as(u8, @truncate(v))") != null);
    }

    // S2: `var i: usize = 1; while (i < n)` with runtime param `n` MUST NOT rewrite to `for (1..n)`
    {
        const input: [:0]const u8 =
            \\pub fn loopFromOne(n: usize) usize {
            \\    var cnt: usize = 0;
            \\    var i: usize = 1;
            \\    while (i < n) : (i += 1) {
            \\        cnt += i;
            \\    }
            \\    return cnt;
            \\}
        ;
        var rep = try smeltSourceSota(gpa, input, .{ .batch_size = 16 }, @ptrCast(&d), DummyGate.gate);
        defer rep.deinit(gpa);
        try std.testing.expect(std.mem.indexOf(u8, rep.source, "while (i < n)") != null);
    }

    // S3: Local fn-ptr signature `*const fn (n: usize) void` MUST NOT spoof mutable `var n: usize`
    {
        const input: [:0]const u8 =
            \\pub fn spoofBound() usize {
            \\    var n: usize = 2;
            \\    const Cb = *const fn (n: usize) void;
            \\    _ = Cb;
            \\    var iters: usize = 0;
            \\    var i: usize = 0;
            \\    while (i < n) : (i += 1) {
            \\        iters += 1;
            \\        if (iters < 5) n += 1;
            \\    }
            \\    return iters;
            \\}
        ;
        var rep = try smeltSourceSota(gpa, input, .{ .batch_size = 16 }, @ptrCast(&d), DummyGate.gate);
        defer rep.deinit(gpa);
        try std.testing.expect(std.mem.indexOf(u8, rep.source, "while (i < n)") != null);
    }

    // S4: `const n: u64 = 4` loop MUST NOT rewrite to `for (0..n)` (fails 32-bit ILP32 Sema)
    {
        const input: [:0]const u8 =
            \\pub fn u64ConstLoop() usize {
            \\    const n: u64 = 4;
            \\    var acc: usize = 0;
            \\    var i: usize = 0;
            \\    while (i < n) : (i += 1) {
            \\        acc += i;
            \\    }
            \\    return acc;
            \\}
        ;
        var rep = try smeltSourceSota(gpa, input, .{ .batch_size = 16 }, @ptrCast(&d), DummyGate.gate);
        defer rep.deinit(gpa);
        try std.testing.expect(std.mem.indexOf(u8, rep.source, "while (i < n)") != null);
    }
}

test "Cycle 16 speculative cast-peel guards (return -@as(i32, 1) N09 & ptrCast deref)" {
    const gpa = std.testing.allocator;
    const StrictOneSemaGate = struct {
        calls: usize = 0,
        fn gate(ctx: *anyopaque, cand: [:0]const u8, _: GateMode) GateVerdict {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            self.calls += 1;
            if (std.mem.indexOf(u8, cand, "@ptrCast(@alignCast(dst))).* =") != null and
                std.mem.indexOf(u8, cand, "@as(*?[*:0]const u8, @ptrCast(@alignCast(dst))).* =") == null)
            {
                return .syntax_reject;
            }
            return .pass;
        }
    };
    const sample: [:0]const u8 =
        \\pub fn demo(dst: ?*anyopaque, val: ?[*:0]const u8, bad: bool) i32 {
        \\    if (bad) return -@as(i32, 1);
        \\    @as(*?[*:0]const u8, @ptrCast(@alignCast(dst))).* = val;
        \\    return @as(i32, 0);
        \\}
    ;
    var g = StrictOneSemaGate{};
    var rep = try smeltSourceSota(
        gpa,
        sample,
        .{
            .max_rounds = 2,
            .max_sema_checks = 3,
            .skip_initial_gate = true,
            .require_hard_zero_gates = false,
            .fast_equals_full_abi = true,
        },
        @ptrCast(&g),
        StrictOneSemaGate.gate,
    );
    defer rep.deinit(gpa);
    try std.testing.expectEqual(@as(usize, 1), g.calls);
    try std.testing.expectEqual(@as(usize, 0), rep.final_audit.count(.N09));
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "@as(*?[*:0]const u8, @ptrCast(@alignCast(dst))).*") != null);
}

test "Cycle 19: demote var struct when only pointer/slice field pointee is mutated" {
    const gpa = std.testing.allocator;
    const DummyGate = struct {
        fn gate(_: *anyopaque, _: [:0]const u8, _: GateMode) GateVerdict {
            return .pass;
        }
    };
    var d: u8 = 0;
    const sample: [:0]const u8 =
        \\pub const OutSpan = struct {
        \\    buf: []u8,
        \\    tag: u32,
        \\};
        \\pub const FixedPair = struct {
        \\    arr: [4]u8,
        \\};
        \\pub fn writeThroughSliceField(out: []u8) u32 {
        \\    var view: OutSpan = .{ .buf = out, .tag = 7 };
        \\    view.buf[0] = 'Z';
        \\    var local_arr: FixedPair = .{ .arr = .{ 1, 2, 3, 4 } };
        \\    local_arr.arr[0] = 9;
        \\    return view.tag + local_arr.arr[0];
        \\}
    ;
    var rep = try smeltSourceSota(gpa, sample, .{ .batch_size = 16 }, @ptrCast(&d), DummyGate.gate);
    defer rep.deinit(gpa);
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "const view: OutSpan") != null);
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "var local_arr: FixedPair") != null);
    try std.testing.expectEqual(@as(usize, 1), rep.final_audit.count(.N10));
}

test "Cycle 20: demote var struct when &s.field is passed exclusively to *const / ?*const parameters" {
    const gpa = std.testing.allocator;
    const DummyGate = struct {
        fn gate(_: *anyopaque, _: [:0]const u8, _: GateMode) GateVerdict {
            return .pass;
        }
    };
    var d: u8 = 0;
    const sample: [:0]const u8 =
        \\pub const BigWord = struct {
        \\    limbs: [4]u32 = @splat(0),
        \\};
        \\pub const PairWs = struct {
        \\    lhs: BigWord = .{},
        \\    rhs: BigWord = .{},
        \\};
        \\pub fn cmpWords(a: ?*const BigWord, b: *const BigWord) i32 {
        \\    return if (a.?.limbs[0] == b.limbs[0]) 0 else 1;
        \\}
        \\pub fn mutWord(a: *BigWord) void {
        \\    a.limbs[0] += 1;
        \\}
        \\pub fn checkReadOnlySubfieldAddr() i32 {
        \\    var ro_ws: PairWs = .{};
        \\    var rw_ws: PairWs = .{};
        \\    mutWord(&rw_ws.lhs);
        \\    return cmpWords(&ro_ws.lhs, &ro_ws.rhs) + cmpWords(&rw_ws.lhs, &rw_ws.rhs);
        \\}
    ;
    var rep = try smeltSourceSota(gpa, sample, .{ .batch_size = 16 }, @ptrCast(&d), DummyGate.gate);
    defer rep.deinit(gpa);
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "const ro_ws: PairWs") != null);
    try std.testing.expect(std.mem.indexOf(u8, rep.source, "var rw_ws: PairWs") != null);
    try std.testing.expectEqual(@as(usize, 1), rep.final_audit.count(.N10));
}


// ============================================================================
// Cycle 25: Non-Adjacent C89 `var x = undefined;` Sink + Straight-Line SSA +
//           Guarded `f32 -> f64 -> f32` Promotion Sandwich & Pointer-Cast Peel
// ============================================================================

fn c25HasNonFieldIdentInTokens(tree: *const Ast, first_tok: Ast.TokenIndex, last_tok: Ast.TokenIndex, ident: []const u8) bool {
    if (first_tok > last_tok) return false;
    var tk = first_tok;
    while (tk <= last_tok) : (tk += 1) {
        if (tree.tokenTag(tk) == .identifier and std.mem.eql(u8, tree.tokenSlice(tk), ident)) {
            if (tk == 0 or tree.tokenTag(tk - 1) != .period) return true;
        }
    }
    return false;
}

fn c25IsDiscardAddrStmt(tree: *const Ast, stmt: Ast.Node.Index, ident: []const u8) bool {
    if (tree.nodeTag(stmt) != .assign) return false;
    const lhs, const rhs_raw = tree.nodeData(stmt).node_and_node;
    if (tree.nodeTag(lhs) != .identifier or !std.mem.eql(u8, tree.getNodeSource(lhs), "_")) return false;
    const rhs = unwrapGrouped(tree, rhs_raw);
    if (tree.nodeTag(rhs) != .address_of) return false;
    const sub = unwrapGrouped(tree, tree.nodeData(rhs).node);
    return tree.nodeTag(sub) == .identifier and std.mem.eql(u8, tree.getNodeSource(sub), ident);
}

fn c25StmtEndWithSemi(tree: *const Ast, node: Ast.Node.Index) usize {
    const total_toks: Ast.TokenIndex = @intCast(tree.tokens.len);
    var lt = tree.lastToken(node);
    if (lt + 1 < total_toks and tree.tokenTag(lt + 1) == .semicolon) lt += 1;
    return tree.tokenStart(lt) + tree.tokenSlice(lt).len;
}

fn c25BuildRoParamMap(a: Allocator, tree: *const Ast) !std.StringHashMapUnmanaged(u64) {
    var ro_param_map: std.StringHashMapUnmanaged(u64) = .empty;
    for (tree.rootDecls()) |rdecl| {
        const pnode = switch (tree.nodeTag(rdecl)) {
            .fn_decl => tree.nodeData(rdecl).node_and_node[0],
            .fn_proto, .fn_proto_simple, .fn_proto_one, .fn_proto_multi => rdecl,
            else => continue,
        };
        var fbuf_r: [1]Ast.Node.Index = undefined;
        const fp_r = tree.fullFnProto(&fbuf_r, pnode) orelse continue;
        const nt_r = fp_r.name_token orelse continue;
        var mask_r: u64 = 0;
        var pit_r = fp_r.iterate(tree);
        var idx_r: usize = 0;
        while (pit_r.next()) |pm_r| : (idx_r += 1) {
            if (idx_r >= 64) break;
            if (pm_r.type_expr) |te_r| {
                const ts_r = std.mem.trim(u8, tree.getNodeSource(te_r), " \t\r\n");
                if (std.mem.startsWith(u8, ts_r, "*const ") or
                    std.mem.startsWith(u8, ts_r, "?*const ") or
                    std.mem.startsWith(u8, ts_r, "[*:0]const ") or
                    std.mem.startsWith(u8, ts_r, "?[*:0]const ") or
                    std.mem.startsWith(u8, ts_r, "[*c]const ") or
                    std.mem.startsWith(u8, ts_r, "[]const "))
                {
                    mask_r |= (@as(u64, 1) << @intCast(idx_r));
                }
            }
        }
        try ro_param_map.put(a, tree.tokenSlice(nt_r), mask_r);
    }
    return ro_param_map;
}

fn c25IsMutatedOrAddressedInRange(
    tree: *const Ast,
    fn_nodes: []const Ast.Node.Index,
    ro_param_map: *const std.StringHashMapUnmanaged(u64),
    is_ptr_or_slice_ty: bool,
    start_tok: Ast.TokenIndex,
    end_tok: Ast.TokenIndex,
    vname: []const u8,
) bool {
    if (start_tok > end_tok) return false;
    var ro_addr_Count: usize = 0;
    var total_addr_Count: usize = 0;

    for (fn_nodes) |n| {
        const nf = tree.firstToken(n);
        const nl = tree.lastToken(n);
        if (nl < start_tok or nf > end_tok) continue;
        switch (tree.nodeTag(n)) {
            .assign,
            .assign_mul,
            .assign_div,
            .assign_mod,
            .assign_add,
            .assign_sub,
            .assign_shl,
            .assign_shl_sat,
            .assign_shr,
            .assign_bit_and,
            .assign_bit_xor,
            .assign_bit_or,
            .assign_mul_wrap,
            .assign_add_wrap,
            .assign_sub_wrap,
            .assign_mul_sat,
            .assign_add_sat,
            .assign_sub_sat,
            => {
                if (nf < start_tok) continue;
                const lhs, _ = tree.nodeData(n).node_and_node;
                var cur = unwrapGrouped(tree, lhs);
                var via_deref = false;
                var via_sub = false;
                while (true) {
                    switch (tree.nodeTag(cur)) {
                        .identifier => {
                            if (std.mem.eql(u8, tree.getNodeSource(cur), vname)) {
                                if (via_deref) break;
                                if (via_sub and is_ptr_or_slice_ty) break;
                                return true;
                            }
                            break;
                        },
                        .deref => {
                            via_deref = true;
                            cur = unwrapGrouped(tree, tree.nodeData(cur).node);
                        },
                        .field_access => {
                            cur = unwrapGrouped(tree, tree.nodeData(cur).node_and_token[0]);
                        },
                        .array_access => {
                            via_sub = true;
                            cur = unwrapGrouped(tree, tree.nodeData(cur).node_and_node[0]);
                        },
                        .unwrap_optional => {
                            cur = unwrapGrouped(tree, tree.nodeData(cur).node_and_token[0]);
                        },
                        else => break,
                    }
                }
            },
            .address_of => {
                if (nf < start_tok) continue;
                var cur_a = unwrapGrouped(tree, tree.nodeData(n).node);
                while (true) {
                    switch (tree.nodeTag(cur_a)) {
                        .identifier => {
                            if (std.mem.eql(u8, tree.getNodeSource(cur_a), vname)) {
                                total_addr_Count += 1;
                            }
                            break;
                        },
                        .field_access => cur_a = unwrapGrouped(tree, tree.nodeData(cur_a).node_and_token[0]),
                        .array_access => cur_a = unwrapGrouped(tree, tree.nodeData(cur_a).node_and_node[0]),
                        else => break,
                    }
                }
            },
            .call, .call_comma, .call_one, .call_one_comma => {
                var cbuf: [1]Ast.Node.Index = undefined;
                if (tree.fullCall(&cbuf, n)) |fc| {
                    const ufn = unwrapGrouped(tree, fc.ast.fn_expr);
                    if (tree.nodeTag(ufn) == .identifier) {
                        if (ro_param_map.get(tree.getNodeSource(ufn))) |rmask| {
                            for (fc.ast.params, 0..) |pa, pidx| {
                                if (pidx >= 64) break;
                                const paf = tree.firstToken(pa);
                                if (paf < start_tok or tree.lastToken(pa) > end_tok) continue;
                                const upa = unwrapGrouped(tree, pa);
                                if (tree.nodeTag(upa) == .address_of and (rmask & (@as(u64, 1) << @intCast(pidx))) != 0) {
                                    var cur_p = unwrapGrouped(tree, tree.nodeData(upa).node);
                                    while (true) {
                                        switch (tree.nodeTag(cur_p)) {
                                            .identifier => {
                                                if (std.mem.eql(u8, tree.getNodeSource(cur_p), vname)) ro_addr_Count += 1;
                                                break;
                                            },
                                            .field_access => cur_p = unwrapGrouped(tree, tree.nodeData(cur_p).node_and_token[0]),
                                            else => break,
                                        }
                                    }
                                }
                            }
                        }
                    } else if (tree.nodeTag(ufn) == .field_access) {
                        // Method call `vname.method(...)` may require `*T` mutable receiver
                        const base_m, _ = tree.nodeData(ufn).node_and_token;
                        if (tree.nodeTag(unwrapGrouped(tree, base_m)) == .identifier and
                            std.mem.eql(u8, tree.getNodeSource(unwrapGrouped(tree, base_m)), vname))
                        {
                            return true;
                        }
                    }
                }
            },
            else => {},
        }
    }
    return total_addr_Count > ro_addr_Count;
}

fn c25ReplaceIdentInSliceAlloc(
    a: Allocator,
    tree: *const Ast,
    src: []const u8,
    first_tok: Ast.TokenIndex,
    last_tok: Ast.TokenIndex,
    old_ident: []const u8,
    new_ident: []const u8,
) ![]u8 {
    const start_b: usize = tree.tokenStart(first_tok);
    const end_b = tree.tokenStart(last_tok) + tree.tokenSlice(last_tok).len;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    var cur_b = start_b;
    var tk = first_tok;
    while (tk <= last_tok) : (tk += 1) {
        if (tree.tokenTag(tk) == .identifier and std.mem.eql(u8, tree.tokenSlice(tk), old_ident)) {
            if (tk == 0 or tree.tokenTag(tk - 1) != .period) {
                const ts = tree.tokenStart(tk);
                const te = ts + tree.tokenSlice(tk).len;
                if (ts >= cur_b and te <= end_b) {
                    try out.appendSlice(a, src[cur_b..ts]);
                    try out.appendSlice(a, new_ident);
                    cur_b = te;
                }
            }
        }
    }
    if (cur_b < end_b) try out.appendSlice(a, src[cur_b..end_b]);
    return out.toOwnedSlice(a);
}

fn c25UnwrapPlainCompoundBlocksOnce(gpa: Allocator, src_z: [:0]const u8) !?[:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return null;

    const fn_buckets = try buildSortedFnNodeBuckets(a, &tree);
    var edits: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var claimed: std.ArrayListUnmanaged(Span) = .empty;
    var rename_seq: usize = 0;

    for (fn_buckets) |fbk| {
        _, const fbody = tree.nodeData(fbk.decl).node_and_node;
        const fbf = tree.firstToken(fbody);
        const fbl = tree.lastToken(fbody);

        for (fbk.nodes.items) |parent_blk| {
            var psbuf: [2]Ast.Node.Index = undefined;
            const pstmts = switch (tree.nodeTag(parent_blk)) {
                .block, .block_semicolon, .block_two, .block_two_semicolon => tree.blockStatements(&psbuf, parent_blk),
                else => null,
            } orelse continue;

            for (pstmts) |child_st| {
                var csbuf: [2]Ast.Node.Index = undefined;
                const cstmts = switch (tree.nodeTag(child_st)) {
                    .block, .block_semicolon, .block_two, .block_two_semicolon => tree.blockStatements(&csbuf, child_st),
                    else => null,
                } orelse continue;

                const cf = tree.firstToken(child_st);
                const cl = tree.lastToken(child_st);
                // Must be an unlabeled plain `{ ... }` compound block statement!
                if (tree.tokenTag(cf) != .l_brace or tree.tokenTag(cl) != .r_brace) continue;
                if (cf > 0) {
                    const prev_tag = tree.tokenTag(cf - 1);
                    if (prev_tag != .semicolon and prev_tag != .l_brace and prev_tag != .r_brace) continue;
                }
                const b_sp = nodeSpan(&tree, child_st);
                var overlaps = false;
                for (claimed.items) |sp_c| {
                    if (b_sp.start < sp_c.end and sp_c.start < b_sp.end) {
                        overlaps = true;
                        break;
                    }
                }
                if (overlaps) continue;

                if (cstmts.len == 0) {
                    try edits.append(a, .{ .start = b_sp.start, .end = c25StmtEndWithSemi(&tree, child_st), .replacement = "" });
                    try claimed.append(a, b_sp);
                    continue;
                }

                // Never unwrap if `defer`, `errdefer`, or nested `struct`/`union`/`enum` container decl is inside `child_st`
                var unsafe_inner = false;
                var tk = cf + 1;
                while (tk < cl) : (tk += 1) {
                    const ttag = tree.tokenTag(tk);
                    if (ttag == .keyword_defer or ttag == .keyword_errdefer or
                        ttag == .keyword_struct or ttag == .keyword_union or ttag == .keyword_enum)
                    {
                        unsafe_inner = true;
                        break;
                    }
                }
                if (unsafe_inner) continue;

                // Collect top-level local declarations in `cstmts` that collide with any token outside `child_st` in `fbk`
                var rename_map: std.StringHashMapUnmanaged([]const u8) = .empty;
                var shadow_abort = false;
                for (cstmts) |ist| {
                    if (tree.fullVarDecl(ist)) |ivd| {
                        const ntk = ivd.ast.mut_token + 1;
                        if (tree.tokenTag(ntk) != .identifier) {
                            shadow_abort = true;
                            break;
                        }
                        const vnm = tree.tokenSlice(ntk);
                        // Check if an inner nested declaration inside `child_st` also declares `vnm`
                        var decl_cnt_in_child: usize = 0;
                        for (fbk.nodes.items) |sub_n| {
                            const snf = tree.firstToken(sub_n);
                            if (snf < cf or tree.lastToken(sub_n) > cl) continue;
                            if (tree.fullVarDecl(sub_n)) |svd| {
                                const snt = svd.ast.mut_token + 1;
                                if (tree.tokenTag(snt) == .identifier and std.mem.eql(u8, tree.tokenSlice(snt), vnm)) {
                                    decl_cnt_in_child += 1;
                                }
                            }
                        }
                        if (decl_cnt_in_child > 1) {
                            shadow_abort = true;
                            break;
                        }
                        const used_before = if (cf > fbf) c25HasNonFieldIdentInTokens(&tree, fbf, cf - 1, vnm) else false;
                        const used_after = if (cl < fbl) c25HasNonFieldIdentInTokens(&tree, cl + 1, fbl, vnm) else false;
                        // Also check parameter names of `fbk.decl`
                        const fproto_n, _ = tree.nodeData(fbk.decl).node_and_node;
                        const used_in_proto = c25HasNonFieldIdentInTokens(&tree, tree.firstToken(fproto_n), tree.lastToken(fproto_n), vnm);
                        if (used_before or used_after or used_in_proto) {
                            rename_seq += 1;
                            var cand_nm = try std.fmt.allocPrint(a, "{s}_b{d}", .{ vnm, rename_seq });
                            while (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(fbk.decl), fbl, cand_nm)) {
                                rename_seq += 1;
                                cand_nm = try std.fmt.allocPrint(a, "{s}_b{d}", .{ vnm, rename_seq });
                            }
                            try rename_map.put(a, vnm, cand_nm);
                        }
                    }
                }
                if (shadow_abort) continue;

                const inner_start: usize = @as(usize, tree.tokenStart(cf)) + 1;
                const inner_end: usize = tree.tokenStart(cl);
                var new_inner: std.ArrayListUnmanaged(u8) = .empty;
                var cur_b = inner_start;
                var itk = cf + 1;
                while (itk < cl) : (itk += 1) {
                    if (tree.tokenTag(itk) == .identifier and (itk == 0 or tree.tokenTag(itk - 1) != .period)) {
                        if (rename_map.get(tree.tokenSlice(itk))) |r_nm| {
                            const ts = tree.tokenStart(itk);
                            const te = ts + tree.tokenSlice(itk).len;
                            if (ts >= cur_b and te <= inner_end) {
                                try new_inner.appendSlice(a, src_z[cur_b..ts]);
                                try new_inner.appendSlice(a, r_nm);
                                cur_b = te;
                            }
                        }
                    }
                }
                if (cur_b < inner_end) try new_inner.appendSlice(a, src_z[cur_b..inner_end]);

                try edits.append(a, .{
                    .start = b_sp.start,
                    .end = c25StmtEndWithSemi(&tree, child_st),
                    .replacement = try new_inner.toOwnedSlice(a),
                });
                try claimed.append(a, .{ .start = b_sp.start, .end = c25StmtEndWithSemi(&tree, child_st) });
            }
        }
    }

    if (edits.items.len == 0) return null;
    std.mem.sort(SpanEdit, edits.items, {}, spanEditLessThan);
    const disj = try filterDisjointSpanEdits(a, edits.items);
    if (disj.len == 0) return null;
    return try renderWithSpanEdits(gpa, src_z, &.{}, disj);
}

fn c25SinkSplitUndefinedVarsOnce(gpa: Allocator, src_z: [:0]const u8) !?[:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return null;

    const ro_param_map = try c25BuildRoParamMap(a, &tree);
    const fn_buckets = try buildSortedFnNodeBuckets(a, &tree);

    var edits: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var claimed: std.ArrayListUnmanaged(Span) = .empty;

    const spansOverlap = struct {
        fn chk(list: []const Span, s: usize, e: usize) bool {
            for (list) |it| {
                if (s < it.end and it.start < e) return true;
            }
            return false;
        }
    }.chk;

    for (fn_buckets) |fbk| {
        for (fbk.nodes.items) |blk_n| {
            var sbuf: [2]Ast.Node.Index = undefined;
            const stmts = switch (tree.nodeTag(blk_n)) {
                .block, .block_semicolon, .block_two, .block_two_semicolon => tree.blockStatements(&sbuf, blk_n),
                else => null,
            } orelse continue;
            if (stmts.len == 0) continue;
            const blk_last = tree.lastToken(blk_n);

            for (stmts, 0..) |st, si| {
                const vd = tree.fullVarDecl(st) orelse continue;
                if (tree.tokenTag(vd.ast.mut_token) != .keyword_var) continue;
                const ty_n = vd.ast.type_node.unwrap() orelse continue;
                const init_n = vd.ast.init_node.unwrap() orelse continue;
                const u_init = unwrapGrouped(&tree, init_n);
                if (tree.nodeTag(u_init) != .identifier or !std.mem.eql(u8, tree.getNodeSource(u_init), "undefined")) continue;

                const name_tok = vd.ast.mut_token + 1;
                if (tree.tokenTag(name_tok) != .identifier) continue;
                const x_nm = tree.tokenSlice(name_tok);
                if (std.mem.startsWith(u8, x_nm, "__c2z_")) continue;

                const t_src = std.mem.trim(u8, tree.getNodeSource(ty_n), " \t\r\n");
                const is_ptr_ty = std.mem.startsWith(u8, t_src, "[*") or std.mem.startsWith(u8, t_src, "*") or
                    std.mem.startsWith(u8, t_src, "?*") or std.mem.startsWith(u8, t_src, "?[*") or
                    std.mem.startsWith(u8, t_src, "[]") or std.mem.startsWith(u8, t_src, "?[]");

                const vd_s = tokenSpan(&tree, tree.firstToken(st)).start;
                const vd_e = c25StmtEndWithSemi(&tree, st);
                if (spansOverlap(claimed.items, vd_s, vd_e)) continue;

                // Ensure `x_nm` is not shadowed inside `blk_n`, and no identifier in `ty_n` is redeclared later
                var redecl_conflict = false;
                for (fbk.nodes.items) |sub_v| {
                    if (sub_v == st) continue;
                    const svf = tree.firstToken(sub_v);
                    if (svf < tree.firstToken(st) or tree.lastToken(sub_v) > blk_last) continue;
                    if (tree.fullVarDecl(sub_v)) |svd| {
                        const snt = svd.ast.mut_token + 1;
                        if (tree.tokenTag(snt) == .identifier) {
                            const snm = tree.tokenSlice(snt);
                            if (std.mem.eql(u8, snm, x_nm) or
                                c25HasNonFieldIdentInTokens(&tree, tree.firstToken(ty_n), tree.lastToken(ty_n), snm))
                            {
                                redecl_conflict = true;
                                break;
                            }
                        }
                    }
                }
                if (redecl_conflict) continue;

                var disc_spans: std.ArrayListUnmanaged(Span) = .empty;
                var first_ref_j: ?usize = null;
                var disc_overlap = false;
                var j: usize = si + 1;
                while (j < stmts.len) : (j += 1) {
                    if (c25IsDiscardAddrStmt(&tree, stmts[j], x_nm)) {
                        const ds = tokenSpan(&tree, tree.firstToken(stmts[j])).start;
                        const de = c25StmtEndWithSemi(&tree, stmts[j]);
                        if (spansOverlap(claimed.items, ds, de)) {
                            disc_overlap = true;
                            break;
                        }
                        try disc_spans.append(a, .{ .start = ds, .end = de });
                        continue;
                    }
                    if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(stmts[j]), tree.lastToken(stmts[j]), x_nm)) {
                        first_ref_j = j;
                        break;
                    }
                }
                if (disc_overlap) continue;

                // Dead `var x: T = undefined;` (only `_ = &x;` references)
                if (first_ref_j == null) {
                    try edits.append(a, .{ .start = vd_s, .end = vd_e, .replacement = "" });
                    try claimed.append(a, .{ .start = vd_s, .end = vd_e });
                    for (disc_spans.items) |dsp| {
                        try edits.append(a, .{ .start = dsp.start, .end = dsp.end, .replacement = "" });
                        try claimed.append(a, dsp);
                    }
                    continue;
                }

                const mj = first_ref_j.?;
                // Also gather any trailing `_ = &x;` discards after `mj` if we end up demoting or deleting
                const target_st = stmts[mj];
                const ts_s = tokenSpan(&tree, tree.firstToken(target_st)).start;
                const ts_e = c25StmtEndWithSemi(&tree, target_st);

                // Case C1: `x = rhs;` (at any distance `mj > si`!)
                if (tree.nodeTag(target_st) == .assign and !spansOverlap(claimed.items, ts_s, ts_e)) {
                    const al, const ar = tree.nodeData(target_st).node_and_node;
                    const ual = unwrapGrouped(&tree, al);
                    if (tree.nodeTag(ual) == .identifier and std.mem.eql(u8, tree.getNodeSource(ual), x_nm) and
                        !c25HasNonFieldIdentInTokens(&tree, tree.firstToken(ar), tree.lastToken(ar), x_nm))
                    {
                        // Collect any `_ = &x;` after `mj` too
                        var post_disc: std.ArrayListUnmanaged(Span) = .empty;
                        var post_disc_ov = false;
                        var k_d: usize = mj + 1;
                        while (k_d < stmts.len) : (k_d += 1) {
                            if (c25IsDiscardAddrStmt(&tree, stmts[k_d], x_nm)) {
                                const pds = tokenSpan(&tree, tree.firstToken(stmts[k_d])).start;
                                const pde = c25StmtEndWithSemi(&tree, stmts[k_d]);
                                if (spansOverlap(claimed.items, pds, pde)) {
                                    post_disc_ov = true;
                                    break;
                                }
                                try post_disc.append(a, .{ .start = pds, .end = pde });
                            }
                        }
                        if (post_disc_ov) continue;

                        // Check if `x_nm` is used anywhere after `mj` (excluding `post_disc`)
                        var used_after = false;
                        var k_u: usize = mj + 1;
                        while (k_u < stmts.len) : (k_u += 1) {
                            if (c25IsDiscardAddrStmt(&tree, stmts[k_u], x_nm)) continue;
                            if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(stmts[k_u]), tree.lastToken(stmts[k_u]), x_nm)) {
                                used_after = true;
                                break;
                            }
                        }
                        const rhs_s = std.mem.trim(u8, tree.getNodeSource(ar), " \t\r\n");
                        const repl_str = if (!used_after)
                            try std.fmt.allocPrint(a, "_ = @as({s}, {s});", .{ t_src, rhs_s })
                        else blk_kw: {
                            const mut_after = c25IsMutatedOrAddressedInRange(
                                &tree,
                                fbk.nodes.items,
                                &ro_param_map,
                                is_ptr_ty,
                                tree.firstToken(stmts[mj + 1]),
                                blk_last,
                                x_nm,
                            );
                            const kw = if (mut_after) "var" else "const";
                            break :blk_kw try std.fmt.allocPrint(a, "{s} {s}: {s} = {s};", .{ kw, x_nm, t_src, rhs_s });
                        };

                        try edits.append(a, .{ .start = vd_s, .end = vd_e, .replacement = "" });
                        try claimed.append(a, .{ .start = vd_s, .end = vd_e });
                        for (disc_spans.items) |dsp| {
                            try edits.append(a, .{ .start = dsp.start, .end = dsp.end, .replacement = "" });
                            try claimed.append(a, dsp);
                        }
                        if (!used_after or std.mem.startsWith(u8, repl_str, "const ")) {
                            for (post_disc.items) |pdsp| {
                                try edits.append(a, .{ .start = pdsp.start, .end = pdsp.end, .replacement = "" });
                                try claimed.append(a, pdsp);
                            }
                        }
                        try edits.append(a, .{ .start = ts_s, .end = ts_e, .replacement = repl_str });
                        try claimed.append(a, .{ .start = ts_s, .end = ts_e });
                        continue;
                    }
                }

                // Case C2: `if (cond) { x = a; } else { x = b; }` at distance `mj > si`
                if (tree.fullIf(target_st)) |fi_u| {
                    if (fi_u.ast.else_expr.unwrap()) |else_n| {
                        if (!spansOverlap(claimed.items, ts_s, ts_e) and
                            !c25HasNonFieldIdentInTokens(&tree, tree.firstToken(fi_u.ast.cond_expr), tree.lastToken(fi_u.ast.cond_expr), x_nm))
                        {
                            const getBranchAssignRhs = struct {
                                fn get(t: *const Ast, br: Ast.Node.Index, nm: []const u8) ?Ast.Node.Index {
                                    var sn = br;
                                    var bsb: [2]Ast.Node.Index = undefined;
                                    switch (t.nodeTag(br)) {
                                        .block, .block_semicolon, .block_two, .block_two_semicolon => {
                                            const bs = t.blockStatements(&bsb, br) orelse return null;
                                            if (bs.len != 1) return null;
                                            sn = bs[0];
                                        },
                                        else => {},
                                    }
                                    if (t.nodeTag(sn) != .assign) return null;
                                    const bal, const bar = t.nodeData(sn).node_and_node;
                                    const ubal = unwrapGrouped(t, bal);
                                    if (t.nodeTag(ubal) != .identifier or !std.mem.eql(u8, t.getNodeSource(ubal), nm)) return null;
                                    if (c25HasNonFieldIdentInTokens(t, t.firstToken(bar), t.lastToken(bar), nm)) return null;
                                    return bar;
                                }
                            }.get;
                            if (getBranchAssignRhs(&tree, fi_u.ast.then_expr, x_nm)) |trhs| {
                                if (getBranchAssignRhs(&tree, else_n, x_nm)) |erhs| {
                                    var used_after_if = false;
                                    var ku2: usize = mj + 1;
                                    while (ku2 < stmts.len) : (ku2 += 1) {
                                        if (c25IsDiscardAddrStmt(&tree, stmts[ku2], x_nm)) continue;
                                        if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(stmts[ku2]), tree.lastToken(stmts[ku2]), x_nm)) {
                                            used_after_if = true;
                                            break;
                                        }
                                    }
                                    if (used_after_if) {
                                        const mut_after_if = c25IsMutatedOrAddressedInRange(
                                            &tree,
                                            fbk.nodes.items,
                                            &ro_param_map,
                                            is_ptr_ty,
                                            tree.firstToken(stmts[mj + 1]),
                                            blk_last,
                                            x_nm,
                                        );
                                        const kw_if = if (mut_after_if) "var" else "const";
                                        const cond_s = std.mem.trim(u8, tree.getNodeSource(fi_u.ast.cond_expr), " \t\r\n");
                                        const tr_s = std.mem.trim(u8, tree.getNodeSource(trhs), " \t\r\n");
                                        const er_s = std.mem.trim(u8, tree.getNodeSource(erhs), " \t\r\n");
                                        try edits.append(a, .{ .start = vd_s, .end = vd_e, .replacement = "" });
                                        try claimed.append(a, .{ .start = vd_s, .end = vd_e });
                                        for (disc_spans.items) |dsp| {
                                            try edits.append(a, .{ .start = dsp.start, .end = dsp.end, .replacement = "" });
                                            try claimed.append(a, dsp);
                                        }
                                        try edits.append(a, .{
                                            .start = ts_s,
                                            .end = ts_e,
                                            .replacement = try std.fmt.allocPrint(a, "{s} {s}: {s} = if ({s}) ({s}) else ({s});", .{ kw_if, x_nm, t_src, cond_s, tr_s, er_s }),
                                        });
                                        try claimed.append(a, .{ .start = ts_s, .end = ts_e });
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }

                // Case C3: Disjoint multi-block scratch sinking (`if`/`else`/`while` child blocks each overwriting `x` before reading)
                const SinkRec = struct {
                    fn collect(
                        alloc_s: Allocator,
                        t: *const Ast,
                        fn_nds: []const Ast.Node.Index,
                        ro_map: *const std.StringHashMapUnmanaged(u64),
                        cl_list: []const Span,
                        out_eds: *std.ArrayListUnmanaged(SpanEdit),
                        out_sps: *std.ArrayListUnmanaged(Span),
                        node_s: Ast.Node.Index,
                        nm: []const u8,
                        ty_str: []const u8,
                        ptr_ty: bool,
                        require_block: bool,
                        depth: usize,
                    ) !bool {
                        if (depth > 12) return false;
                        const nf = t.firstToken(node_s);
                        const nl = t.lastToken(node_s);
                        if (!c25HasNonFieldIdentInTokens(t, nf, nl, nm)) return true;

                        var bsbuf: [2]Ast.Node.Index = undefined;
                        if (switch (t.nodeTag(node_s)) {
                            .block, .block_semicolon, .block_two, .block_two_semicolon => t.blockStatements(&bsbuf, node_s),
                            else => null,
                        }) |bstmts| {
                            var first_ci: ?usize = null;
                            for (bstmts, 0..) |bst, bci| {
                                if (c25IsDiscardAddrStmt(t, bst, nm)) return false;
                                if (c25HasNonFieldIdentInTokens(t, t.firstToken(bst), t.lastToken(bst), nm)) {
                                    first_ci = bci;
                                    break;
                                }
                            }
                            const ci = first_ci orelse return true;
                            const first_st = bstmts[ci];
                            if (t.nodeTag(first_st) == .assign) {
                                const bal, const bar = t.nodeData(first_st).node_and_node;
                                const ubal = unwrapGrouped(t, bal);
                                if (t.nodeTag(ubal) == .identifier and std.mem.eql(u8, t.getNodeSource(ubal), nm) and
                                    !c25HasNonFieldIdentInTokens(t, t.firstToken(bar), t.lastToken(bar), nm))
                                {
                                    const as_s = tokenSpan(t, t.firstToken(first_st)).start;
                                    const as_e = c25StmtEndWithSemi(t, first_st);
                                    for (cl_list) |csp| {
                                        if (as_s < csp.end and csp.start < as_e) return false;
                                    }
                                    for (out_sps.items) |osp| {
                                        if (as_s < osp.end and osp.start < as_e) return false;
                                    }
                                    const used_rest = if (ci + 1 < bstmts.len)
                                        c25HasNonFieldIdentInTokens(t, t.firstToken(bstmts[ci + 1]), nl, nm)
                                    else
                                        false;
                                    const rhs_txt = std.mem.trim(u8, t.getNodeSource(bar), " \t\r\n");
                                    const rep_s = if (!used_rest)
                                        try std.fmt.allocPrint(alloc_s, "_ = @as({s}, {s});", .{ ty_str, rhs_txt })
                                    else blk_ckw: {
                                        const mut_rest = c25IsMutatedOrAddressedInRange(t, fn_nds, ro_map, ptr_ty, t.firstToken(bstmts[ci + 1]), nl, nm);
                                        break :blk_ckw try std.fmt.allocPrint(alloc_s, "{s} {s}: {s} = {s};", .{ if (mut_rest) "var" else "const", nm, ty_str, rhs_txt });
                                    };
                                    try out_eds.append(alloc_s, .{ .start = as_s, .end = as_e, .replacement = rep_s });
                                    try out_sps.append(alloc_s, .{ .start = as_s, .end = as_e });
                                    return true;
                                }
                            }
                            for (bstmts[ci..]) |rem_st| {
                                if (!try collect(alloc_s, t, fn_nds, ro_map, cl_list, out_eds, out_sps, rem_st, nm, ty_str, ptr_ty, true, depth + 1)) return false;
                            }
                            return true;
                        }
                        if (require_block) {
                            if (t.fullIf(node_s)) |fi_c| {
                                if (fi_c.payload_token != null or fi_c.error_token != null) return false;
                                if (c25HasNonFieldIdentInTokens(t, t.firstToken(fi_c.ast.cond_expr), t.lastToken(fi_c.ast.cond_expr), nm)) return false;
                                const th_is_blk = switch (t.nodeTag(fi_c.ast.then_expr)) {
                                    .block, .block_semicolon, .block_two, .block_two_semicolon => true,
                                    else => false,
                                };
                                if (c25HasNonFieldIdentInTokens(t, t.firstToken(fi_c.ast.then_expr), t.lastToken(fi_c.ast.then_expr), nm) and !th_is_blk) return false;
                                if (!try collect(alloc_s, t, fn_nds, ro_map, cl_list, out_eds, out_sps, fi_c.ast.then_expr, nm, ty_str, ptr_ty, true, depth + 1)) return false;
                                if (fi_c.ast.else_expr.unwrap()) |el_c| {
                                    const el_is_blk_or_if = switch (t.nodeTag(el_c)) {
                                        .block, .block_semicolon, .block_two, .block_two_semicolon => true,
                                        else => t.fullIf(el_c) != null,
                                    };
                                    if (c25HasNonFieldIdentInTokens(t, t.firstToken(el_c), t.lastToken(el_c), nm) and !el_is_blk_or_if) return false;
                                    if (!try collect(alloc_s, t, fn_nds, ro_map, cl_list, out_eds, out_sps, el_c, nm, ty_str, ptr_ty, true, depth + 1)) return false;
                                }
                                return true;
                            }
                            if (t.fullWhile(node_s)) |fw_c| {
                                if (fw_c.payload_token != null or fw_c.error_token != null or fw_c.ast.else_expr != .none) return false;
                                if (c25HasNonFieldIdentInTokens(t, t.firstToken(fw_c.ast.cond_expr), t.lastToken(fw_c.ast.cond_expr), nm)) return false;
                                if (fw_c.ast.cont_expr.unwrap()) |ce_c| {
                                    if (c25HasNonFieldIdentInTokens(t, t.firstToken(ce_c), t.lastToken(ce_c), nm)) return false;
                                }
                                const wb_is_blk = switch (t.nodeTag(fw_c.ast.then_expr)) {
                                    .block, .block_semicolon, .block_two, .block_two_semicolon => true,
                                    else => false,
                                };
                                if (!wb_is_blk) return false;
                                return try collect(alloc_s, t, fn_nds, ro_map, cl_list, out_eds, out_sps, fw_c.ast.then_expr, nm, ty_str, ptr_ty, true, depth + 1);
                            }
                        }
                        return false;
                    }
                };

                var sub_eds: std.ArrayListUnmanaged(SpanEdit) = .empty;
                var sub_sps: std.ArrayListUnmanaged(Span) = .empty;
                var all_disj_ok = true;
                var k_s: usize = mj;
                while (k_s < stmts.len) : (k_s += 1) {
                    if (c25IsDiscardAddrStmt(&tree, stmts[k_s], x_nm)) {
                        const pds2 = tokenSpan(&tree, tree.firstToken(stmts[k_s])).start;
                        const pde2 = c25StmtEndWithSemi(&tree, stmts[k_s]);
                        if (spansOverlap(claimed.items, pds2, pde2)) {
                            all_disj_ok = false;
                            break;
                        }
                        try sub_eds.append(a, .{ .start = pds2, .end = pde2, .replacement = "" });
                        try sub_sps.append(a, .{ .start = pds2, .end = pde2 });
                        continue;
                    }
                    if (!try SinkRec.collect(a, &tree, fbk.nodes.items, &ro_param_map, claimed.items, &sub_eds, &sub_sps, stmts[k_s], x_nm, t_src, is_ptr_ty, true, 0)) {
                        all_disj_ok = false;
                        break;
                    }
                }
                if (all_disj_ok and sub_eds.items.len > 0) {
                    try edits.append(a, .{ .start = vd_s, .end = vd_e, .replacement = "" });
                    try claimed.append(a, .{ .start = vd_s, .end = vd_e });
                    for (disc_spans.items) |dsp| {
                        try edits.append(a, .{ .start = dsp.start, .end = dsp.end, .replacement = "" });
                        try claimed.append(a, dsp);
                    }
                    try edits.appendSlice(a, sub_eds.items);
                    try claimed.appendSlice(a, sub_sps.items);
                }
            }
        }
    }

    if (edits.items.len == 0) return null;
    std.mem.sort(SpanEdit, edits.items, {}, spanEditLessThan);
    const disj = try filterDisjointSpanEdits(a, edits.items);
    if (disj.len == 0) return null;
    return try renderWithSpanEdits(gpa, src_z, &.{}, disj);
}

fn c25PromoteStraightLineVarSsaChainsOnce(gpa: Allocator, src_z: [:0]const u8) !?[:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return null;

    const fn_buckets = try buildSortedFnNodeBuckets(a, &tree);
    var edits: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var claimed_spans: std.ArrayListUnmanaged(Span) = .empty;
    var ssa_seq: usize = 0;

    const assignOpSym = struct {
        fn get(tag: Ast.Node.Tag) ?[]const u8 {
            return switch (tag) {
                .assign => "",
                .assign_add => "+",
                .assign_sub => "-",
                .assign_mul => "*",
                .assign_div => "/",
                .assign_mod => "%",
                .assign_bit_and => "&",
                .assign_bit_or => "|",
                .assign_bit_xor => "^",
                .assign_add_wrap => "+%",
                .assign_sub_wrap => "-%",
                .assign_mul_wrap => "*%",
                .assign_shl => "<<",
                .assign_shr => ">>",
                else => null,
            };
        }
    }.get;

    for (fn_buckets) |fbk| {
        const fn_first = tree.firstToken(fbk.decl);
        const fn_last = tree.lastToken(fbk.decl);
        var fn_param_map: std.StringHashMapUnmanaged([]const u8) = .empty;
        {
            const fproto_p, _ = tree.nodeData(fbk.decl).node_and_node;
            var fbp_s: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&fbp_s, fproto_p)) |fp_s| {
                var pit_s = fp_s.iterate(&tree);
                while (pit_s.next()) |pms| {
                    if (pms.name_token) |pnts| {
                        if (pms.type_expr) |ptes| {
                            try fn_param_map.put(a, tree.tokenSlice(pnts), std.mem.trim(u8, tree.getNodeSource(ptes), " \t\r\n"));
                        }
                    }
                }
            }
        }
        for (fbk.nodes.items) |blk_n| {
            var sbuf: [2]Ast.Node.Index = undefined;
            const stmts = switch (tree.nodeTag(blk_n)) {
                .block, .block_semicolon, .block_two, .block_two_semicolon => tree.blockStatements(&sbuf, blk_n),
                else => null,
            } orelse continue;
            if (stmts.len < 3) continue;

            const bf = tree.firstToken(blk_n);
            const bl = tree.lastToken(blk_n);
            // Skip blocks containing `defer` or `errdefer` so execution order of reads is strictly lexical
            var has_defer = false;
            var dtk = bf;
            while (dtk <= bl) : (dtk += 1) {
                const dtg = tree.tokenTag(dtk);
                if (dtg == .keyword_defer or dtg == .keyword_errdefer) {
                    has_defer = true;
                    break;
                }
            }
            if (has_defer) continue;

            for (stmts, 0..) |st, si| {
                const vd = tree.fullVarDecl(st) orelse continue;
                if (tree.tokenTag(vd.ast.mut_token) != .keyword_var) continue;
                const init_n = vd.ast.init_node.unwrap() orelse continue;
                const u_init = unwrapGrouped(&tree, init_n);
                if (tree.nodeTag(u_init) == .identifier and std.mem.eql(u8, tree.getNodeSource(u_init), "undefined")) continue;

                const name_tok = vd.ast.mut_token + 1;
                if (tree.tokenTag(name_tok) != .identifier) continue;
                const x_nm = tree.tokenSlice(name_tok);
                if (std.mem.startsWith(u8, x_nm, "__c2z_")) continue;

                const t_src: []const u8 = if (vd.ast.type_node.unwrap()) |ty_n|
                    std.mem.trim(u8, tree.getNodeSource(ty_n), " \t\r\n")
                else if (tree.nodeTag(u_init) == .identifier)
                    (fn_param_map.get(tree.getNodeSource(u_init)) orelse continue)
                else
                    continue;
                // Skip fixed-size arrays `[N]T` or anonymous `struct`/`union` declarations
                if (std.mem.startsWith(u8, t_src, "[") and !std.mem.startsWith(u8, t_src, "[*") and !std.mem.startsWith(u8, t_src, "[]")) continue;
                if (std.mem.indexOf(u8, t_src, "struct {") != null or std.mem.indexOf(u8, t_src, "struct{") != null or std.mem.indexOf(u8, t_src, "union {") != null or std.mem.indexOf(u8, t_src, "union{") != null) continue;

                // Ensure `x_nm` is not shadowed inside `blk_n`
                var decl_cnt: usize = 0;
                for (fbk.nodes.items) |sub_n| {
                    const snf = tree.firstToken(sub_n);
                    if (snf < bf or tree.lastToken(sub_n) > bl) continue;
                    if (tree.fullVarDecl(sub_n)) |svd| {
                        const snt = svd.ast.mut_token + 1;
                        if (tree.tokenTag(snt) == .identifier and std.mem.eql(u8, tree.tokenSlice(snt), x_nm)) decl_cnt += 1;
                    }
                }
                if (decl_cnt != 1) continue;

                if (si + 2 >= stmts.len) continue;
                const after_decl_tok = tree.firstToken(stmts[si + 1]);

                // Collect all top-level scalar assignments to `x_nm` in `stmts[si+1 ..]`
                var mut_indices_list: std.ArrayListUnmanaged(usize) = .empty;
                var mut_nodes_list: std.ArrayListUnmanaged(Ast.Node.Index) = .empty;
                var chain_ok = true;

                var mj: usize = si + 1;
                while (mj < stmts.len) : (mj += 1) {
                    const mst = stmts[mj];
                    if (assignOpSym(tree.nodeTag(mst))) |_| {
                        const al, _ = tree.nodeData(mst).node_and_node;
                        const ual = unwrapGrouped(&tree, al);
                        if (tree.nodeTag(ual) == .identifier and std.mem.eql(u8, tree.getNodeSource(ual), x_nm)) {
                            try mut_indices_list.append(a, mj);
                            try mut_nodes_list.append(a, mst);
                        }
                    }
                }
                const mut_indices = mut_indices_list.items;
                const mut_nodes = mut_nodes_list.items;
                const mut_cnt = mut_indices.len;
                if (!chain_ok or mut_cnt == 0) continue;

                // Verify ZERO other mutations, ZERO `&x_nm`, ZERO `x_nm.f =` / `x_nm[i] =` anywhere in `after_decl_tok .. bl`!
                for (fbk.nodes.items) |nd| {
                    const nf = tree.firstToken(nd);
                    const nl = tree.lastToken(nd);
                    if (nl < after_decl_tok or nf > bl) continue;
                    var is_registered_top_mut = false;
                    for (mut_nodes) |mn_ok| {
                        if (nd == mn_ok) {
                            is_registered_top_mut = true;
                            break;
                        }
                    }
                    if (is_registered_top_mut) continue;

                    switch (tree.nodeTag(nd)) {
                        .address_of => {
                            const sub_a = tree.nodeData(nd).node;
                            if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(sub_a), tree.lastToken(sub_a), x_nm)) {
                                chain_ok = false;
                                break;
                            }
                        },
                        .assign,
                        .assign_mul,
                        .assign_div,
                        .assign_mod,
                        .assign_add,
                        .assign_sub,
                        .assign_shl,
                        .assign_shl_sat,
                        .assign_shr,
                        .assign_bit_and,
                        .assign_bit_xor,
                        .assign_bit_or,
                        .assign_mul_wrap,
                        .assign_add_wrap,
                        .assign_sub_wrap,
                        .assign_mul_sat,
                        .assign_add_sat,
                        .assign_sub_sat,
                        => {
                            const lhs_m, _ = tree.nodeData(nd).node_and_node;
                            var cur_l = unwrapGrouped(&tree, lhs_m);
                            var via_deref_l = false;
                            while (true) {
                                switch (tree.nodeTag(cur_l)) {
                                    .identifier => {
                                        if (std.mem.eql(u8, tree.getNodeSource(cur_l), x_nm) and !via_deref_l) {
                                            chain_ok = false;
                                        }
                                        break;
                                    },
                                    .deref => {
                                        via_deref_l = true;
                                        cur_l = unwrapGrouped(&tree, tree.nodeData(cur_l).node);
                                    },
                                    .field_access => cur_l = unwrapGrouped(&tree, tree.nodeData(cur_l).node_and_token[0]),
                                    .array_access => {
                                        if (std.mem.startsWith(u8, t_src, "[*") or std.mem.startsWith(u8, t_src, "[]")) {
                                            via_deref_l = true;
                                        }
                                        cur_l = unwrapGrouped(&tree, tree.nodeData(cur_l).node_and_node[0]);
                                    },
                                    .unwrap_optional => cur_l = unwrapGrouped(&tree, tree.nodeData(cur_l).node_and_token[0]),
                                    else => break,
                                }
                            }
                            if (!chain_ok) break;
                        },
                        else => {},
                    }
                }
                if (!chain_ok) continue;

                // Ensure `x_nm` is read at least once in every interval `(m_r, m_{r+1}]` and after `m_{mut_cnt - 1}`!
                const last_mi = mut_indices[mut_cnt - 1];
                if (last_mi + 1 >= stmts.len) continue;
                if (!c25HasNonFieldIdentInTokens(&tree, tree.firstToken(stmts[last_mi + 1]), bl, x_nm)) continue;

                var dead_init0 = false;
                for (0..mut_cnt) |ri| {
                    const prev_si = if (ri == 0) si else mut_indices[ri - 1];
                    const next_si = mut_indices[ri];
                    const next_st = stmts[next_si];
                    const op_sym = assignOpSym(tree.nodeTag(next_st)).?;
                    _, const next_rhs = tree.nodeData(next_st).node_and_node;
                    const read_in_mid = if (prev_si + 1 < next_si)
                        c25HasNonFieldIdentInTokens(&tree, tree.firstToken(stmts[prev_si + 1]), tree.lastToken(stmts[next_si - 1]), x_nm)
                    else
                        false;
                    const read_in_next = op_sym.len > 0 or
                        c25HasNonFieldIdentInTokens(&tree, tree.firstToken(next_rhs), tree.lastToken(next_rhs), x_nm);
                    if (!read_in_mid and !read_in_next) {
                        if (ri == 0 and (isNonNegLiteral(&tree, u_init) or tree.nodeTag(u_init) == .identifier or
                            (tree.nodeTag(u_init) == .negation and isNonNegLiteral(&tree, tree.nodeData(u_init).node))))
                        {
                            dead_init0 = true;
                        } else {
                            chain_ok = false;
                            break;
                        }
                    }
                }
                if (!chain_ok) continue;

                // Stage edits for `x_nm` into `var_eds` & `var_sps` first, verifying zero overlap with `claimed_spans`!
                var var_eds: std.ArrayListUnmanaged(SpanEdit) = .empty;
                var var_sps: std.ArrayListUnmanaged(Span) = .empty;

                var ver_names = try a.alloc([]const u8, mut_cnt);
                for (0..mut_cnt) |ri| {
                    ssa_seq += 1;
                    var vcand = try std.fmt.allocPrint(a, "{s}_s{d}", .{ x_nm, ri });
                    if (c25HasNonFieldIdentInTokens(&tree, fn_first, fn_last, vcand)) {
                        vcand = try std.fmt.allocPrint(a, "c2z_s{d}_{d}_{s}", .{ ssa_seq, ri, x_nm });
                    }
                    ver_names[ri] = vcand;
                }

                const vd_s = tokenSpan(&tree, tree.firstToken(st)).start;
                const vd_e = c25StmtEndWithSemi(&tree, st);
                if (dead_init0) {
                    try var_eds.append(a, .{ .start = vd_s, .end = vd_e, .replacement = "" });
                } else {
                    const init0_s = std.mem.trim(u8, tree.getNodeSource(init_n), " \t\r\n");
                    try var_eds.append(a, .{
                        .start = vd_s,
                        .end = vd_e,
                        .replacement = try std.fmt.allocPrint(a, "const {s}: {s} = {s};", .{ ver_names[0], t_src, init0_s }),
                    });
                }
                try var_sps.append(a, .{ .start = vd_s, .end = vd_e });

                for (0..mut_cnt) |ri| {
                    const prev_si = if (ri == 0) si else mut_indices[ri - 1];
                    const cur_mi = mut_indices[ri];
                    const in_ver = ver_names[ri];
                    const out_ver = if (ri + 1 < mut_cnt) ver_names[ri + 1] else x_nm;

                    if (!(ri == 0 and dead_init0) and prev_si + 1 < cur_mi) {
                        const mid_f = tree.firstToken(stmts[prev_si + 1]);
                        const mid_l = tree.lastToken(stmts[cur_mi - 1]);
                        var mtk = mid_f;
                        while (mtk <= mid_l) : (mtk += 1) {
                            if (tree.tokenTag(mtk) == .identifier and std.mem.eql(u8, tree.tokenSlice(mtk), x_nm)) {
                                if (mtk == 0 or tree.tokenTag(mtk - 1) != .period) {
                                    const ts = tokenSpan(&tree, mtk);
                                    try var_eds.append(a, .{ .start = ts.start, .end = ts.end, .replacement = in_ver });
                                    try var_sps.append(a, ts);
                                }
                            }
                        }
                    }

                    const mst = stmts[cur_mi];
                    const op_sym = assignOpSym(tree.nodeTag(mst)).?;
                    _, const mrhs = tree.nodeData(mst).node_and_node;
                    const subst_rhs = if (ri == 0 and dead_init0)
                        std.mem.trim(u8, tree.getNodeSource(mrhs), " \t\r\n")
                    else
                        try c25ReplaceIdentInSliceAlloc(a, &tree, src_z, tree.firstToken(mrhs), tree.lastToken(mrhs), x_nm, in_ver);
                    const ms_s = tokenSpan(&tree, tree.firstToken(mst)).start;
                    const ms_e = c25StmtEndWithSemi(&tree, mst);
                    const full_rhs = if (op_sym.len == 0)
                        subst_rhs
                    else
                        try std.fmt.allocPrint(a, "{s} {s} ({s})", .{ in_ver, op_sym, subst_rhs });
                    try var_eds.append(a, .{
                        .start = ms_s,
                        .end = ms_e,
                        .replacement = try std.fmt.allocPrint(a, "const {s}: {s} = {s};", .{ out_ver, t_src, full_rhs }),
                    });
                    try var_sps.append(a, .{ .start = ms_s, .end = ms_e });
                }

                var has_ov = false;
                outer_ov: for (var_sps.items) |vsp| {
                    for (claimed_spans.items) |csp| {
                        if (vsp.start < csp.end and csp.start < vsp.end) {
                            has_ov = true;
                            break :outer_ov;
                        }
                    }
                }
                if (has_ov) continue;
                try edits.appendSlice(a, var_eds.items);
                try claimed_spans.appendSlice(a, var_sps.items);
            }
        }
    }

    if (edits.items.len == 0) return null;
    std.mem.sort(SpanEdit, edits.items, {}, spanEditLessThan);
    const disj = try filterDisjointSpanEdits(a, edits.items);
    if (disj.len == 0) return null;
    return try renderWithSpanEdits(gpa, src_z, &.{}, disj);
}


fn c25LiftPureBranchAssignsAndDeadTailMutOnce(gpa: Allocator, src_z: [:0]const u8) !?[:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return null;

    const fn_buckets = try buildSortedFnNodeBuckets(a, &tree);
    var edits: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var claimed: std.ArrayListUnmanaged(Span) = .empty;
    var loc_seq: usize = 0;

    const spansOverlap = struct {
        fn chk(list: []const Span, s: usize, e: usize) bool {
            for (list) |it| {
                if (s < it.end and it.start < e) return true;
            }
            return false;
        }
    }.chk;

    const assignOpSym = struct {
        fn get(tag: Ast.Node.Tag) ?[]const u8 {
            return switch (tag) {
                .assign => "",
                .assign_add => "+",
                .assign_sub => "-",
                .assign_mul => "*",
                .assign_div => "/",
                .assign_mod => "%",
                .assign_bit_and => "&",
                .assign_bit_or => "|",
                .assign_bit_xor => "^",
                .assign_add_wrap => "+%",
                .assign_sub_wrap => "-%",
                .assign_mul_wrap => "*%",
                .assign_shl => "<<",
                .assign_shr => ">>",
                else => null,
            };
        }
    }.get;

    const exprHasCallOrBlock = struct {
        fn bad(t: *const Ast, fn_nds: []const Ast.Node.Index, root_e: Ast.Node.Index) bool {
            const ef = t.firstToken(root_e);
            const el = t.lastToken(root_e);
            for (fn_nds) |nd| {
                const nf = t.firstToken(nd);
                if (nf < ef or t.lastToken(nd) > el) continue;
                switch (t.nodeTag(nd)) {
                    .call, .call_comma, .call_one, .call_one_comma,
                    .block, .block_semicolon, .block_two, .block_two_semicolon,
                    .@"while", .while_simple, .while_cont, .@"for", .for_simple,
                    .@"return", .@"break", .@"continue", .unreachable_literal,
                    => return true,
                    .builtin_call, .builtin_call_comma, .builtin_call_two, .builtin_call_two_comma => {
                        const bnm_chk = t.tokenSlice(t.nodeMainToken(nd));
                        if (std.mem.eql(u8, bnm_chk, "@panic") or std.mem.eql(u8, bnm_chk, "@trap") or std.mem.eql(u8, bnm_chk, "@cVaArg") or std.mem.eql(u8, bnm_chk, "@memcpy") or std.mem.eql(u8, bnm_chk, "@memset")) return true;
                    },
                    else => {},
                }
            }
            return false;
        }
    }.bad;

    for (fn_buckets) |fbk| {
        const fn_first = tree.firstToken(fbk.decl);
        const fn_last = tree.lastToken(fbk.decl);
        var fn_param_map_b: std.StringHashMapUnmanaged([]const u8) = .empty;
        {
            const fproto_b, _ = tree.nodeData(fbk.decl).node_and_node;
            var fbp_b: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&fbp_b, fproto_b)) |fp_b| {
                var pit_b = fp_b.iterate(&tree);
                while (pit_b.next()) |pmb| {
                    if (pmb.name_token) |pntb| {
                        if (pmb.type_expr) |pteb| {
                            try fn_param_map_b.put(a, tree.tokenSlice(pntb), std.mem.trim(u8, tree.getNodeSource(pteb), " \t\r\n"));
                        }
                    }
                }
            }
        }

        for (fbk.nodes.items) |blk_n| {
            var sbuf: [2]Ast.Node.Index = undefined;
            const stmts = switch (tree.nodeTag(blk_n)) {
                .block, .block_semicolon, .block_two, .block_two_semicolon => tree.blockStatements(&sbuf, blk_n),
                else => null,
            } orelse continue;
            if (stmts.len < 2) continue;

            const bf = tree.firstToken(blk_n);
            const bl = tree.lastToken(blk_n);
            var has_defer = false;
            var dtk = bf;
            while (dtk <= bl) : (dtk += 1) {
                const tg = tree.tokenTag(dtk);
                if (tg == .keyword_defer or tg == .keyword_errdefer) {
                    has_defer = true;
                    break;
                }
            }
            if (has_defer) continue;

            // Collect local `var x: T` declared at top-level of `blk_n` (unshadowed, never `&x`-addressed)
            const LocalVarInfo = struct {
                decl_si: usize,
                ty_src: []const u8,
            };
            var local_vars: std.StringHashMapUnmanaged(LocalVarInfo) = .empty;
            for (stmts, 0..) |st_v, si_v| {
                const vd = tree.fullVarDecl(st_v) orelse continue;
                if (tree.tokenTag(vd.ast.mut_token) != .keyword_var) continue;
                const ntk = vd.ast.mut_token + 1;
                if (tree.tokenTag(ntk) != .identifier) continue;
                const vnm = tree.tokenSlice(ntk);
                if (std.mem.startsWith(u8, vnm, "__c2z_")) continue;
                const t_s: []const u8 = if (vd.ast.type_node.unwrap()) |ty_n|
                    std.mem.trim(u8, tree.getNodeSource(ty_n), " \t\r\n")
                else if (vd.ast.init_node.unwrap()) |in_b| blk_ib: {
                    const uib = unwrapGrouped(&tree, in_b);
                    if (tree.nodeTag(uib) == .identifier) {
                        if (fn_param_map_b.get(tree.getNodeSource(uib))) |pts_b| break :blk_ib pts_b;
                    }
                    continue;
                } else continue;
                if (std.mem.startsWith(u8, t_s, "[") and !std.mem.startsWith(u8, t_s, "[*") and !std.mem.startsWith(u8, t_s, "[]")) continue;
                if (std.mem.indexOf(u8, t_s, "struct {") != null or std.mem.indexOf(u8, t_s, "struct{") != null or std.mem.indexOf(u8, t_s, "union {") != null or std.mem.indexOf(u8, t_s, "union{") != null) continue;

                var dcnt: usize = 0;
                var addr_taken = false;
                for (fbk.nodes.items) |nd_c| {
                    const ncf = tree.firstToken(nd_c);
                    if (ncf < bf or tree.lastToken(nd_c) > bl) continue;
                    if (tree.fullVarDecl(nd_c)) |svd| {
                        const snt = svd.ast.mut_token + 1;
                        if (tree.tokenTag(snt) == .identifier and std.mem.eql(u8, tree.tokenSlice(snt), vnm)) dcnt += 1;
                    } else if (tree.nodeTag(nd_c) == .address_of) {
                        const sub_a = tree.nodeData(nd_c).node;
                        if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(sub_a), tree.lastToken(sub_a), vnm)) addr_taken = true;
                    }
                }
                if (dcnt == 1 and !addr_taken) {
                    try local_vars.put(a, vnm, .{ .decl_si = si_v + 1, .ty_src = t_s });
                }
            }
            for (fbk.nodes.items) |enc_blk| {
                const ebf = tree.firstToken(enc_blk);
                const ebl = tree.lastToken(enc_blk);
                if (!(ebf < bf and ebl >= bl)) continue;
                var esb: [2]Ast.Node.Index = undefined;
                const estmts = switch (tree.nodeTag(enc_blk)) {
                    .block, .block_semicolon, .block_two, .block_two_semicolon => tree.blockStatements(&esb, enc_blk),
                    else => null,
                } orelse continue;
                for (estmts) |est| {
                    if (tree.lastToken(est) >= bf) break;
                    const evd = tree.fullVarDecl(est) orelse continue;
                    if (tree.tokenTag(evd.ast.mut_token) != .keyword_var) continue;
                    const entk = evd.ast.mut_token + 1;
                    if (tree.tokenTag(entk) != .identifier) continue;
                    const evnm = tree.tokenSlice(entk);
                    if (local_vars.contains(evnm) or std.mem.startsWith(u8, evnm, "__c2z_")) continue;
                    const et_s: []const u8 = if (evd.ast.type_node.unwrap()) |ety_n|
                        std.mem.trim(u8, tree.getNodeSource(ety_n), " \t\r\n")
                    else if (evd.ast.init_node.unwrap()) |ein_b| blk_eib: {
                        const ueib = unwrapGrouped(&tree, ein_b);
                        if (tree.nodeTag(ueib) == .identifier) {
                            if (fn_param_map_b.get(tree.getNodeSource(ueib))) |epts| break :blk_eib epts;
                        }
                        continue;
                    } else continue;
                    if (std.mem.startsWith(u8, et_s, "[") and !std.mem.startsWith(u8, et_s, "[*") and !std.mem.startsWith(u8, et_s, "[]")) continue;
                    if (std.mem.indexOf(u8, et_s, "struct {") != null or std.mem.indexOf(u8, et_s, "struct{") != null or std.mem.indexOf(u8, et_s, "union {") != null or std.mem.indexOf(u8, et_s, "union{") != null) continue;
                    var edcnt: usize = 0;
                    var eaddr = false;
                    for (fbk.nodes.items) |nd_ec| {
                        const necf = tree.firstToken(nd_ec);
                        if (necf < ebf or tree.lastToken(nd_ec) > ebl) continue;
                        if (tree.fullVarDecl(nd_ec)) |esvd| {
                            const esnt = esvd.ast.mut_token + 1;
                            if (tree.tokenTag(esnt) == .identifier and std.mem.eql(u8, tree.tokenSlice(esnt), evnm)) edcnt += 1;
                        } else if (tree.nodeTag(nd_ec) == .address_of) {
                            const esa = tree.nodeData(nd_ec).node;
                            if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(esa), tree.lastToken(esa), evnm)) eaddr = true;
                        }
                    }
                    if (edcnt == 1 and !eaddr) {
                        try local_vars.put(a, evnm, .{ .decl_si = 0, .ty_src = et_s });
                    }
                }
            }
            if (local_vars.count() == 0) continue;

            for (stmts, 0..) |st, si| {
                const st_s = tokenSpan(&tree, tree.firstToken(st)).start;
                const st_e = c25StmtEndWithSemi(&tree, st);
                if (spansOverlap(claimed.items, st_s, st_e)) continue;

                // Pattern 1 & 1B (Cycle 26): Symbolic single-branch & multi-branch `if (cond) { ... } [else ...]` simultaneous SSA lifting!
                if (tree.fullIf(st)) |fif| {
                    if (fif.payload_token == null and fif.error_token == null and !exprHasCallOrBlock(&tree, fbk.nodes.items, fif.ast.cond_expr)) {
                        const BranchEval = struct {
                            vars: [][]const u8,
                            map: std.StringHashMapUnmanaged([]const u8),

                            fn substExpr(
                                alloc_se: Allocator,
                                t_se: *const Ast,
                                src_se: []const u8,
                                expr_se: Ast.Node.Index,
                                env_se: *const std.StringHashMapUnmanaged([]const u8),
                            ) ![]const u8 {
                                if (env_se.count() == 0) return std.mem.trim(u8, t_se.getNodeSource(expr_se), " \t\r\n");
                                const ef = t_se.firstToken(expr_se);
                                const el = t_se.lastToken(expr_se);
                                const sb = tokenSpan(t_se, ef).start;
                                const eb = nodeSpan(t_se, expr_se).end;
                                var out_b: std.ArrayListUnmanaged(u8) = .empty;
                                var cur_p = sb;
                                var tk = ef;
                                while (tk <= el) : (tk += 1) {
                                    if (t_se.tokenTag(tk) == .identifier and (tk == 0 or t_se.tokenTag(tk - 1) != .period)) {
                                        if (env_se.get(t_se.tokenSlice(tk))) |rep_v| {
                                            const tsp = tokenSpan(t_se, tk);
                                            if (tsp.start >= cur_p and tsp.end <= eb) {
                                                try out_b.appendSlice(alloc_se, src_se[cur_p..tsp.start]);
                                                try out_b.appendSlice(alloc_se, "(");
                                                try out_b.appendSlice(alloc_se, rep_v);
                                                try out_b.appendSlice(alloc_se, ")");
                                                cur_p = tsp.end;
                                            }
                                        }
                                    }
                                }
                                if (cur_p < eb) try out_b.appendSlice(alloc_se, src_se[cur_p..eb]);
                                return std.mem.trim(u8, try out_b.toOwnedSlice(alloc_se), " \t\r\n");
                            }

                            fn hasUntypedResultBuiltin(s_in: []const u8) bool {
                                const s = std.mem.trimStart(u8, s_in, " \t\r\n(");
                                return std.mem.startsWith(u8, s, "@floatFromInt(") or
                                    std.mem.startsWith(u8, s, "@intFromFloat(") or
                                    std.mem.startsWith(u8, s, "@floatCast(") or
                                    std.mem.startsWith(u8, s, "@intCast(") or
                                    std.mem.startsWith(u8, s, "@truncate(") or
                                    std.mem.startsWith(u8, s, "@bitCast(");
                            }

                            fn evalNode(
                                alloc_ev: Allocator,
                                t_ev: *const Ast,
                                src_ev: []const u8,
                                fn_nds_ev: []const Ast.Node.Index,
                                lvars_ev: *const std.StringHashMapUnmanaged(LocalVarInfo),
                                cur_si: usize,
                                br_n: Ast.Node.Index,
                                depth: usize,
                            ) !?@This() {
                                if (depth > 3) return null;
                                if (t_ev.fullIf(br_n)) |sub_if| {
                                    if (sub_if.payload_token != null or sub_if.error_token != null) return null;
                                    if (exprHasCallOrBlock(t_ev, fn_nds_ev, sub_if.ast.cond_expr)) return null;
                                    const sub_cond = std.mem.trim(u8, t_ev.getNodeSource(sub_if.ast.cond_expr), " \t\r\n");
                                    if (sub_cond.len > 160) return null;
                                    const th_ev = (try evalNode(alloc_ev, t_ev, src_ev, fn_nds_ev, lvars_ev, cur_si, sub_if.ast.then_expr, depth + 1)) orelse return null;
                                    var el_map: std.StringHashMapUnmanaged([]const u8) = .empty;
                                    var all_vs: std.ArrayListUnmanaged([]const u8) = .empty;
                                    for (th_ev.vars) |tv| try all_vs.append(alloc_ev, tv);
                                    if (sub_if.ast.else_expr.unwrap()) |el_n| {
                                        const el_res = (try evalNode(alloc_ev, t_ev, src_ev, fn_nds_ev, lvars_ev, cur_si, el_n, depth + 1)) orelse return null;
                                        el_map = el_res.map;
                                        for (el_res.vars) |ev_nm| {
                                            var seen = false;
                                            for (all_vs.items) |av| {
                                                if (std.mem.eql(u8, av, ev_nm)) seen = true;
                                            }
                                            if (!seen) try all_vs.append(alloc_ev, ev_nm);
                                        }
                                    }
                                    if (all_vs.items.len == 0 or all_vs.items.len > 8) return null;
                                    var out_m: std.StringHashMapUnmanaged([]const u8) = .empty;
                                    for (all_vs.items) |v_k| {
                                        const tv_s = th_ev.map.get(v_k) orelse v_k;
                                        const ev_s = el_map.get(v_k) orelse v_k;
                                        const comb = try std.fmt.allocPrint(alloc_ev, "if ({s}) ({s}) else ({s})", .{ sub_cond, tv_s, ev_s });
                                        if (comb.len > 260) return null;
                                        try out_m.put(alloc_ev, v_k, comb);
                                    }
                                    return .{ .vars = try all_vs.toOwnedSlice(alloc_ev), .map = out_m };
                                }

                                var bsb: [2]Ast.Node.Index = undefined;
                                const br_stmts: []const Ast.Node.Index = switch (t_ev.nodeTag(br_n)) {
                                    .block, .block_semicolon, .block_two, .block_two_semicolon => t_ev.blockStatements(&bsb, br_n) orelse return null,
                                    else => (&bsb)[0..blk_s1: {
                                        bsb[0] = br_n;
                                        break :blk_s1 1;
                                    }],
                                };
                                if (br_stmts.len == 0) return .{ .vars = &.{}, .map = .empty };
                                if (br_stmts.len > 10) return null;

                                var sym_env: std.StringHashMapUnmanaged([]const u8) = .empty;
                                var out_map: std.StringHashMapUnmanaged([]const u8) = .empty;
                                var mod_list: std.ArrayListUnmanaged([]const u8) = .empty;

                                for (br_stmts) |bst| {
                                    if (t_ev.fullVarDecl(bst)) |bvd| {
                                        if (t_ev.tokenTag(bvd.ast.mut_token) != .keyword_const) return null;
                                        const bnt = bvd.ast.mut_token + 1;
                                        if (t_ev.tokenTag(bnt) != .identifier) return null;
                                        const tmp_nm = t_ev.tokenSlice(bnt);
                                        if (lvars_ev.contains(tmp_nm)) return null;
                                        const bin_n = bvd.ast.init_node.unwrap() orelse return null;
                                        if (exprHasCallOrBlock(t_ev, fn_nds_ev, bin_n)) return null;
                                        const raw_in_s = std.mem.trim(u8, t_ev.getNodeSource(bin_n), " \t\r\n");
                                        if (std.mem.indexOfScalar(u8, raw_in_s, '@') != null) return null;
                                        const sub_in = try substExpr(alloc_ev, t_ev, src_ev, bin_n, &sym_env);
                                        if (sub_in.len > 180) return null;
                                        try sym_env.put(alloc_ev, tmp_nm, sub_in);
                                        continue;
                                    }
                                    const bop = assignOpSym(t_ev.nodeTag(bst)) orelse return null;
                                    const bal, const bar = t_ev.nodeData(bst).node_and_node;
                                    const ubal = unwrapGrouped(t_ev, bal);
                                    if (t_ev.nodeTag(ubal) != .identifier) return null;
                                    const v_nm = t_ev.getNodeSource(ubal);
                                    const lvi_b = lvars_ev.get(v_nm) orelse return null;
                                    if (lvi_b.decl_si >= cur_si + 1) return null;
                                    if (exprHasCallOrBlock(t_ev, fn_nds_ev, bar)) return null;
                                    const raw_bar_s = std.mem.trim(u8, t_ev.getNodeSource(bar), " \t\r\n");
                                    if (bop.len > 0 and hasUntypedResultBuiltin(raw_bar_s)) return null;
                                    const sub_rhs = try substExpr(alloc_ev, t_ev, src_ev, bar, &sym_env);
                                    const prev_v = sym_env.get(v_nm) orelse v_nm;
                                    const next_v = if (bop.len == 0)
                                        sub_rhs
                                    else
                                        try std.fmt.allocPrint(alloc_ev, "({s}) {s} ({s})", .{ prev_v, bop, sub_rhs });
                                    if (next_v.len > 220) return null;
                                    try sym_env.put(alloc_ev, v_nm, next_v);
                                    try out_map.put(alloc_ev, v_nm, next_v);
                                    var seen_m = false;
                                    for (mod_list.items) |mv| {
                                        if (std.mem.eql(u8, mv, v_nm)) seen_m = true;
                                    }
                                    if (!seen_m) try mod_list.append(alloc_ev, v_nm);
                                }
                                if (mod_list.items.len > 8) return null;
                                return .{ .vars = try mod_list.toOwnedSlice(alloc_ev), .map = out_map };
                            }
                        };

                        if (try BranchEval.evalNode(a, &tree, src_z, fbk.nodes.items, &local_vars, si, st, 0)) |res_if| {
                            if (res_if.vars.len == 1) {
                                const v0 = res_if.vars[0];
                                const e0 = res_if.map.get(v0).?;
                                try edits.append(a, .{
                                    .start = st_s,
                                    .end = st_e,
                                    .replacement = try std.fmt.allocPrint(a, "{s} = {s};", .{ v0, e0 }),
                                });
                                try claimed.append(a, .{ .start = st_s, .end = st_e });
                                continue;
                            } else if (res_if.vars.len >= 2) {
                                var br_buf: std.ArrayListUnmanaged(u8) = .empty;
                                var tmp_snaps = try a.alloc([]const u8, res_if.vars.len);
                                for (res_if.vars, 0..) |vk, vi| {
                                    loc_seq += 1;
                                    var snap_nm = try std.fmt.allocPrint(a, "c2z_br{d}_{d}", .{ loc_seq, vi });
                                    while (c25HasNonFieldIdentInTokens(&tree, fn_first, fn_last, snap_nm)) {
                                        loc_seq += 1;
                                        snap_nm = try std.fmt.allocPrint(a, "c2z_br{d}_{d}", .{ loc_seq, vi });
                                    }
                                    tmp_snaps[vi] = snap_nm;
                                    const v_ty = local_vars.get(vk).?.ty_src;
                                    const v_ex = res_if.map.get(vk).?;
                                    try br_buf.appendSlice(a, try std.fmt.allocPrint(a, "const {s}: {s} = {s};\n", .{ snap_nm, v_ty, v_ex }));
                                }
                                for (res_if.vars, 0..) |vk, vi| {
                                    try br_buf.appendSlice(a, try std.fmt.allocPrint(a, "{s} = {s};\n", .{ vk, tmp_snaps[vi] }));
                                }
                                try edits.append(a, .{
                                    .start = st_s,
                                    .end = st_e,
                                    .replacement = try br_buf.toOwnedSlice(a),
                                });
                                try claimed.append(a, .{ .start = st_s, .end = st_e });
                                continue;
                            }
                        }
                    }
                }

                // Pattern 2 & 3: Match either direct `switch (...)` OR Aro's `blk: { switch (...) { ... break :blk; } }`!
                var sw_node_opt: ?Ast.Node.Index = if (tree.fullSwitch(st) != null) st else null;
                var outer_lbl_opt: ?[]const u8 = null;
                if (sw_node_opt == null) {
                    var lbs: [2]Ast.Node.Index = undefined;
                    if (switch (tree.nodeTag(st)) {
                        .block, .block_semicolon, .block_two, .block_two_semicolon => tree.blockStatements(&lbs, st),
                        else => null,
                    }) |lstmts| {
                        const st_ft = tree.firstToken(st);
                        if (lstmts.len == 1 and tree.tokenTag(st_ft) == .identifier and tree.tokenTag(st_ft + 1) == .colon and
                            tree.fullSwitch(lstmts[0]) != null)
                        {
                            sw_node_opt = lstmts[0];
                            outer_lbl_opt = tree.tokenSlice(st_ft);
                        }
                    }
                }
                if (if (sw_node_opt) |swn| tree.fullSwitch(swn) else null) |fsw| {
                    if (fsw.label_token != null) continue;
                    const usw_cond = unwrapGrouped(&tree, fsw.ast.condition);
                    const cond_pure = (tree.nodeTag(usw_cond) == .identifier or tree.nodeTag(usw_cond) == .field_access) and
                        !exprHasCallOrBlock(&tree, fbk.nodes.items, usw_cond);
                    if (cond_pure and fsw.ast.cases.len >= 2 and fsw.ast.cases.len <= 8) blk_pure_sw: {
                        const sw_cond_s = std.mem.trim(u8, tree.getNodeSource(fsw.ast.condition), " \t\r\n");
                        var var_order: std.ArrayListUnmanaged([]const u8) = .empty;
                        const ProngAssign = struct { v: []const u8, rhs: []const u8 };
                        var prong_assigns = try a.alloc([]ProngAssign, fsw.ast.cases.len);

                        for (fsw.ast.cases, 0..) |pnode, pidx| {
                            const fsc = tree.fullSwitchCase(pnode) orelse break :blk_pure_sw;
                            if (fsc.payload_token != null) break :blk_pure_sw;
                            const tgt = fsc.ast.target_expr;
                            var p_list: std.ArrayListUnmanaged(ProngAssign) = .empty;
                            var bs_p: [2]Ast.Node.Index = undefined;
                            const raw_p_stmts: []const Ast.Node.Index = switch (tree.nodeTag(tgt)) {
                                .block, .block_semicolon, .block_two, .block_two_semicolon => tree.blockStatements(&bs_p, tgt) orelse break :blk_pure_sw,
                                else => (&bs_p)[0..blk_one: {
                                    bs_p[0] = tgt;
                                    break :blk_one 1;
                                }],
                            };
                            var p_stmts = raw_p_stmts;
                            if (outer_lbl_opt) |olbl| {
                                if (p_stmts.len == 0) break :blk_pure_sw;
                                const last_ps = p_stmts[p_stmts.len - 1];
                                if (tree.nodeTag(last_ps) != .@"break") break :blk_pure_sw;
                                const brk_lbl_tok, const brk_val = tree.nodeData(last_ps).opt_token_and_opt_node;
                                if (brk_val != .none) break :blk_pure_sw;
                                if (brk_lbl_tok.unwrap()) |blt| {
                                    if (!std.mem.eql(u8, tree.tokenSlice(blt), olbl)) break :blk_pure_sw;
                                } else break :blk_pure_sw;
                                p_stmts = p_stmts[0 .. p_stmts.len - 1];
                            }
                            if (p_stmts.len > 6) break :blk_pure_sw;

                            for (p_stmts) |pst| {
                                const pop = assignOpSym(tree.nodeTag(pst)) orelse break :blk_pure_sw;
                                const pal, const par = tree.nodeData(pst).node_and_node;
                                const upal = unwrapGrouped(&tree, pal);
                                if (tree.nodeTag(upal) != .identifier) break :blk_pure_sw;
                                const pv = tree.getNodeSource(upal);
                                const lvi_p = local_vars.get(pv) orelse break :blk_pure_sw;
                                if (lvi_p.decl_si >= si + 1) break :blk_pure_sw;
                                if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(fsw.ast.condition), tree.lastToken(fsw.ast.condition), pv)) break :blk_pure_sw;
                                if (exprHasCallOrBlock(&tree, fbk.nodes.items, par)) break :blk_pure_sw;
                                // Ensure `par` doesn't read any variable already assigned earlier in this same prong!
                                for (p_list.items) |earlier| {
                                    if (std.mem.eql(u8, earlier.v, pv) or
                                        c25HasNonFieldIdentInTokens(&tree, tree.firstToken(par), tree.lastToken(par), earlier.v))
                                    {
                                        break :blk_pure_sw;
                                    }
                                }
                                const par_s = std.mem.trim(u8, tree.getNodeSource(par), " \t\r\n");
                                const full_p_rhs = if (pop.len == 0) par_s else try std.fmt.allocPrint(a, "{s} {s} ({s})", .{ pv, pop, par_s });
                                try p_list.append(a, .{ .v = pv, .rhs = full_p_rhs });

                                var seen_v = false;
                                for (var_order.items) |ev| {
                                    if (std.mem.eql(u8, ev, pv)) seen_v = true;
                                }
                                if (!seen_v) try var_order.append(a, pv);
                            }
                            prong_assigns[pidx] = try p_list.toOwnedSlice(a);
                        }

                        if (var_order.items.len >= 1 and var_order.items.len <= 6) {
                            var sw_buf: std.ArrayListUnmanaged(u8) = .empty;
                            for (var_order.items) |v_target| {
                                try sw_buf.appendSlice(a, try std.fmt.allocPrint(a, "{s} = switch ({s}) {{ ", .{ v_target, sw_cond_s }));
                                for (fsw.ast.cases, 0..) |pnode, pidx| {
                                    const fsc = tree.fullSwitchCase(pnode).?;
                                    if (pidx > 0) try sw_buf.appendSlice(a, ", ");
                                    if (fsc.ast.values.len == 0) {
                                        try sw_buf.appendSlice(a, "else");
                                    } else {
                                        for (fsc.ast.values, 0..) |cv, cvi| {
                                            if (cvi > 0) try sw_buf.appendSlice(a, ", ");
                                            try sw_buf.appendSlice(a, std.mem.trim(u8, tree.getNodeSource(cv), " \t\r\n"));
                                        }
                                    }
                                    var matched_rhs: []const u8 = v_target;
                                    for (prong_assigns[pidx]) |pa_it| {
                                        if (std.mem.eql(u8, pa_it.v, v_target)) {
                                            matched_rhs = pa_it.rhs;
                                            break;
                                        }
                                    }
                                    try sw_buf.appendSlice(a, try std.fmt.allocPrint(a, " => ({s})", .{matched_rhs}));
                                }
                                try sw_buf.appendSlice(a, " };\n");
                            }
                            try edits.append(a, .{
                                .start = st_s,
                                .end = st_e,
                                .replacement = try sw_buf.toOwnedSlice(a),
                            });
                            try claimed.append(a, .{ .start = st_s, .end = st_e });
                            continue;
                        }
                    }

                    // Pattern 3: Dead-after-`switch` local `var` arm-localization (`TGL_BLEND_SWITCH_CASE` `sr, sg, sb`!)
                    // If `x` is declared in `blk_n` before `st` (`switch`), mutated inside one or more block arms of `st`,
                    // and NEVER referenced in `stmts[si + 1 ..]` after `st`, rebind `var x_loc: T = x;` inside each mutating arm!
                    var dead_mut_vars: std.ArrayListUnmanaged([]const u8) = .empty;
                    var lvit = local_vars.iterator();
                    while (lvit.next()) |lve| {
                        const cand_v = lve.key_ptr.*;
                        if (lve.value_ptr.decl_si == 0 or lve.value_ptr.decl_si >= si + 1) continue;
                        if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(fsw.ast.condition), tree.lastToken(fsw.ast.condition), cand_v)) continue;
                        const used_after_sw = if (si + 1 < stmts.len)
                            c25HasNonFieldIdentInTokens(&tree, tree.firstToken(stmts[si + 1]), bl, cand_v)
                        else
                            false;
                        if (used_after_sw) continue;
                        // Check if `cand_v` is mutated inside `st`
                        var mut_in_sw = false;
                        for (fbk.nodes.items) |nd_m| {
                            const nmf = tree.firstToken(nd_m);
                            if (nmf < tree.firstToken(st) or tree.lastToken(nd_m) > tree.lastToken(st)) continue;
                            if (assignOpSym(tree.nodeTag(nd_m)) != null) {
                                const al_m, _ = tree.nodeData(nd_m).node_and_node;
                                if (tree.nodeTag(unwrapGrouped(&tree, al_m)) == .identifier and
                                    std.mem.eql(u8, tree.getNodeSource(unwrapGrouped(&tree, al_m)), cand_v))
                                {
                                    mut_in_sw = true;
                                    break;
                                }
                            }
                        }
                        if (mut_in_sw) try dead_mut_vars.append(a, cand_v);
                    }

                    if (dead_mut_vars.items.len > 0) {
                        var arm_eds: std.ArrayListUnmanaged(SpanEdit) = .empty;
                        var arm_sps: std.ArrayListUnmanaged(Span) = .empty;
                        var all_arms_blocks = true;

                        for (fsw.ast.cases) |pnode| {
                            const fsc = tree.fullSwitchCase(pnode) orelse {
                                all_arms_blocks = false;
                                break;
                            };
                            const tgt = fsc.ast.target_expr;
                            const is_blk_tgt = switch (tree.nodeTag(tgt)) {
                                .block, .block_semicolon, .block_two, .block_two_semicolon => true,
                                else => false,
                            };
                            const tf = tree.firstToken(tgt);
                            const tl = tree.lastToken(tgt);

                            var vars_in_arm: std.ArrayListUnmanaged([]const u8) = .empty;
                            for (dead_mut_vars.items) |dv| {
                                if (c25HasNonFieldIdentInTokens(&tree, tf, tl, dv)) {
                                    if (!is_blk_tgt or tree.tokenTag(tf) != .l_brace) {
                                        all_arms_blocks = false;
                                        break;
                                    }
                                    try vars_in_arm.append(a, dv);
                                }
                            }
                            if (!all_arms_blocks) break;
                            if (vars_in_arm.items.len == 0) continue;

                            var map_arm: std.StringHashMapUnmanaged([]const u8) = .empty;
                            var pre_decls: std.ArrayListUnmanaged(u8) = .empty;
                            for (vars_in_arm.items) |dv| {
                                loc_seq += 1;
                                var fresh_nm = try std.fmt.allocPrint(a, "{s}_l{d}", .{ dv, loc_seq });
                                while (c25HasNonFieldIdentInTokens(&tree, fn_first, fn_last, fresh_nm)) {
                                    loc_seq += 1;
                                    fresh_nm = try std.fmt.allocPrint(a, "{s}_l{d}", .{ dv, loc_seq });
                                }
                                try map_arm.put(a, dv, fresh_nm);
                                const vty = local_vars.get(dv).?.ty_src;
                                try pre_decls.appendSlice(a, try std.fmt.allocPrint(a, "\nvar {s}: {s} = {s};\n", .{ fresh_nm, vty, dv }));
                            }
                            const ins_pos: usize = @as(usize, tree.tokenStart(tf)) + 1;
                            try arm_eds.append(a, .{ .start = ins_pos, .end = ins_pos, .replacement = try pre_decls.toOwnedSlice(a) });
                            try arm_sps.append(a, .{ .start = ins_pos, .end = ins_pos });

                            var atk = tf + 1;
                            while (atk < tl) : (atk += 1) {
                                if (tree.tokenTag(atk) == .identifier and (atk == 0 or tree.tokenTag(atk - 1) != .period)) {
                                    if (map_arm.get(tree.tokenSlice(atk))) |r_dv| {
                                        const tsp = tokenSpan(&tree, atk);
                                        try arm_eds.append(a, .{ .start = tsp.start, .end = tsp.end, .replacement = r_dv });
                                        try arm_sps.append(a, tsp);
                                    }
                                }
                            }
                        }

                        if (all_arms_blocks and arm_eds.items.len > 0 and !spansOverlap(claimed.items, st_s, st_e)) {
                            try edits.appendSlice(a, arm_eds.items);
                            try claimed.append(a, .{ .start = st_s, .end = st_e });
                        }
                    }
                }
            }
        }
    }

    if (edits.items.len == 0) return null;
    std.mem.sort(SpanEdit, edits.items, {}, spanEditLessThan);
    const disj = try filterDisjointSpanEdits(a, edits.items);
    if (disj.len == 0) return null;
    return try renderWithSpanEdits(gpa, src_z, &.{}, disj);
}

fn c26FoldUnionTypePunsAndCanonicalizeLoopsOnce(gpa: Allocator, src_z: [:0]const u8) !?[:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return null;

    var raw_aliases: std.StringHashMapUnmanaged([]const u8) = .empty;
    for (tree.rootDecls()) |rd| {
        if (tree.fullVarDecl(rd)) |rvd| {
            const ntk = rvd.ast.mut_token + 1;
            if (tree.tokenTag(ntk) == .identifier and tree.tokenTag(rvd.ast.mut_token) == .keyword_const and rvd.ast.type_node == .none) {
                if (rvd.ast.init_node.unwrap()) |in_n| {
                    try raw_aliases.put(a, tree.tokenSlice(ntk), std.mem.trim(u8, tree.getNodeSource(in_n), " \t\r\n"));
                }
            }
        }
    }

    const fn_buckets = try buildSortedFnNodeBuckets(a, &tree);
    var edits: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var claimed: std.ArrayListUnmanaged(Span) = .empty;
    var need_loop_bound = false;
    var need_trunc_int = false;
    var for_seq: usize = 0;

    const spansOverlap = struct {
        fn chk(list: []const Span, s: usize, e: usize) bool {
            for (list) |it| {
                if (s < it.end and it.start < e) return true;
            }
            return false;
        }
    }.chk;

    const isScalarIntOrAlias = struct {
        fn ok(raw_t: []const u8, aliases: *const std.StringHashMapUnmanaged([]const u8)) bool {
            const nt = c25NormTypeStr(raw_t, aliases);
            if (classifyScalarType(nt) != null) return true;
            if (std.mem.eql(u8, nt, "c_long") or std.mem.eql(u8, nt, "c_ulong") or std.mem.eql(u8, nt, "isize") or std.mem.eql(u8, nt, "usize")) return true;
            return false;
        }
    }.ok;

    for (fn_buckets) |fbk| {
        const fn_first = tree.firstToken(fbk.decl);
        const fn_last = tree.lastToken(fbk.decl);
        var ro_ptr_params: std.StringHashMapUnmanaged(void) = .empty;
        {
            const fproto_lp, _ = tree.nodeData(fbk.decl).node_and_node;
            var fbp_lp: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&fbp_lp, fproto_lp)) |fp_lp| {
                var pit_lp = fp_lp.iterate(&tree);
                while (pit_lp.next()) |pmlp| {
                    if (pmlp.name_token) |pntlp| {
                        if (pmlp.type_expr) |ptelp| {
                            const pts_lp = c25NormTypeStr(tree.getNodeSource(ptelp), &raw_aliases);
                            if (std.mem.startsWith(u8, pts_lp, "[*c]const ") or std.mem.startsWith(u8, pts_lp, "*const ") or std.mem.startsWith(u8, pts_lp, "?*const ")) {
                                try ro_ptr_params.put(a, tree.tokenSlice(pntlp), {});
                            }
                        }
                    }
                }
            }
        }

        for (fbk.nodes.items) |blk_n| {
            var sbuf: [2]Ast.Node.Index = undefined;
            const stmts = switch (tree.nodeTag(blk_n)) {
                .block, .block_semicolon, .block_two, .block_two_semicolon => tree.blockStatements(&sbuf, blk_n),
                else => null,
            } orelse continue;
            if (stmts.len < 2) continue;
            const bf = tree.firstToken(blk_n);
            const bl = tree.lastToken(blk_n);

            var blk_int_vars: std.StringHashMapUnmanaged(usize) = .empty;
            var local_union_names: std.StringHashMapUnmanaged(void) = .empty;
            for (fbk.nodes.items) |nd_lu| {
                const nluf = tree.firstToken(nd_lu);
                if (nluf < fn_first or tree.lastToken(nd_lu) > fn_last) continue;
                if (tree.fullVarDecl(nd_lu)) |vd_lu| {
                    const ntlu = vd_lu.ast.mut_token + 1;
                    if (tree.tokenTag(ntlu) == .identifier and tree.tokenTag(vd_lu.ast.mut_token) == .keyword_const) {
                        if (vd_lu.ast.init_node.unwrap()) |in_lu| {
                            const s_lu = std.mem.trim(u8, tree.getNodeSource(in_lu), " \t\r\n");
                            if (std.mem.startsWith(u8, s_lu, "extern union") or std.mem.startsWith(u8, s_lu, "union")) {
                                try local_union_names.put(a, tree.tokenSlice(ntlu), {});
                            }
                        }
                    }
                }
            }
            for (stmts, 0..) |st_v, si_v| {
                if (tree.fullVarDecl(st_v)) |vd_v| {
                    if (tree.tokenTag(vd_v.ast.mut_token) == .keyword_var) {
                        const ntv = vd_v.ast.mut_token + 1;
                        if (tree.tokenTag(ntv) == .identifier) {
                            const vnm_v = tree.tokenSlice(ntv);
                            if (vd_v.ast.type_node.unwrap()) |tn_v| {
                                if (isScalarIntOrAlias(tree.getNodeSource(tn_v), &raw_aliases)) {
                                    try blk_int_vars.put(a, vnm_v, si_v);
                                }
                            }
                        }
                    }
                }
            }

            var si: usize = 0;
            while (si < stmts.len) : (si += 1) {
                const st = stmts[si];
                const st_s = tokenSpan(&tree, tree.firstToken(st)).start;
                const st_e = c25StmtEndWithSemi(&tree, st);
                if (spansOverlap(claimed.items, st_s, st_e)) continue;

                // A. Union type-pun fold: `var u: UnionT = undefined; u.field = rhs;` -> `const u: UnionT = .{ .field = rhs };`
                if (si + 1 < stmts.len) {
                    if (tree.fullVarDecl(st)) |vd_u| {
                        if (tree.tokenTag(vd_u.ast.mut_token) == .keyword_var) {
                            const ntu = vd_u.ast.mut_token + 1;
                            if (tree.tokenTag(ntu) == .identifier) {
                                const unm = tree.tokenSlice(ntu);
                                if (vd_u.ast.type_node.unwrap()) |tn_u| {
                                    if (vd_u.ast.init_node.unwrap()) |in_u| {
                                        const uin = unwrapGrouped(&tree, in_u);
                                        if (tree.nodeTag(uin) == .identifier and std.mem.eql(u8, tree.getNodeSource(uin), "undefined")) {
                                            const nx_st = stmts[si + 1];
                                            const nx_s = tokenSpan(&tree, tree.firstToken(nx_st)).start;
                                            const nx_e = c25StmtEndWithSemi(&tree, nx_st);
                                            if (!spansOverlap(claimed.items, nx_s, nx_e) and tree.nodeTag(nx_st) == .assign) {
                                                const al_u, const ar_u = tree.nodeData(nx_st).node_and_node;
                                                const ual_u = unwrapGrouped(&tree, al_u);
                                                if (tree.nodeTag(ual_u) == .field_access) {
                                                    const base_u, const ftok_u = tree.nodeData(ual_u).node_and_token;
                                                    const ubase_u = unwrapGrouped(&tree, base_u);
                                                    if (tree.nodeTag(ubase_u) == .identifier and std.mem.eql(u8, tree.getNodeSource(ubase_u), unm) and
                                                        !c25HasNonFieldIdentInTokens(&tree, tree.firstToken(ar_u), tree.lastToken(ar_u), unm))
                                                    {
                                                        var u_safe = true;
                                                        for (fbk.nodes.items) |nd_uc| {
                                                            const nuf = tree.firstToken(nd_uc);
                                                            if (nuf < bf or tree.lastToken(nd_uc) > bl) continue;
                                                            if (nd_uc == nx_st or nd_uc == st) continue;
                                                            if (tree.nodeTag(nd_uc) == .address_of) {
                                                                const sa = tree.nodeData(nd_uc).node;
                                                                if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(sa), tree.lastToken(sa), unm)) u_safe = false;
                                                            } else switch (tree.nodeTag(nd_uc)) {
                                                                .assign, .assign_add, .assign_sub, .assign_mul, .assign_div, .assign_bit_and, .assign_bit_or, .assign_bit_xor => {
                                                                    if (nuf > tree.lastToken(nx_st)) {
                                                                        const ml, _ = tree.nodeData(nd_uc).node_and_node;
                                                                        if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(ml), tree.lastToken(ml), unm)) u_safe = false;
                                                                    }
                                                                },
                                                                else => {},
                                                            }
                                                        }
                                                        const uty_s = std.mem.trim(u8, tree.getNodeSource(tn_u), " \t\r\n");
                                                        const is_union_ty = std.mem.startsWith(u8, uty_s, "union_") or local_union_names.contains(uty_s) or
                                                            (if (raw_aliases.get(uty_s)) |ua| std.mem.startsWith(u8, ua, "union_") else false);
                                                        if (u_safe and is_union_ty) {
                                                            const fld_nm = tree.tokenSlice(ftok_u);
                                                            const rhs_us = std.mem.trim(u8, tree.getNodeSource(ar_u), " \t\r\n");
                                                            try edits.append(a, .{
                                                                .start = st_s,
                                                                .end = st_e,
                                                                .replacement = try std.fmt.allocPrint(a, "const {s}: {s} = .{{ .{s} = {s} }};", .{ unm, uty_s, fld_nm, rhs_us }),
                                                            });
                                                            try edits.append(a, .{ .start = nx_s, .end = nx_e, .replacement = "" });
                                                            try claimed.append(a, .{ .start = st_s, .end = st_e });
                                                            try claimed.append(a, .{ .start = nx_s, .end = nx_e });
                                                            si += 1;
                                                            continue;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                // B. Forward Range Loop: `var idx: IntT = 0|1; while (idx < bound) : (idx += 1) { body }` -> `for (start..bound) |...|` (`-N13`, `-N10`, `-local_vars`)
                if (si + 1 < stmts.len) {
                    if (tree.fullVarDecl(st)) |vd_i| {
                        if (tree.tokenTag(vd_i.ast.mut_token) == .keyword_var) {
                            const nti = vd_i.ast.mut_token + 1;
                            if (tree.tokenTag(nti) == .identifier) {
                                const idx_nm = tree.tokenSlice(nti);
                                if (!std.mem.startsWith(u8, idx_nm, "__c2z_")) {
                                    if (vd_i.ast.type_node.unwrap()) |tn_i| {
                                        const ity_s = std.mem.trim(u8, tree.getNodeSource(tn_i), " \t\r\n");
                                        if (isScalarIntOrAlias(ity_s, &raw_aliases)) {
                                            if (vd_i.ast.init_node.unwrap()) |in_i| {
                                                const uin_i = unwrapGrouped(&tree, in_i);
                                                const init_s = std.mem.trim(u8, tree.getNodeSource(uin_i), " \t\r\n");
                                                const start_opt: ?usize = if (std.mem.eql(u8, init_s, "0")) 0 else if (std.mem.eql(u8, init_s, "1")) 1 else null;
                                                if (start_opt) |start_v| {
                                                    const wst = stmts[si + 1];
                                                    const ws_s = tokenSpan(&tree, tree.firstToken(wst)).start;
                                                    const ws_e = c25StmtEndWithSemi(&tree, wst);
                                                    if (!spansOverlap(claimed.items, ws_s, ws_e)) {
                                                        if (tree.fullWhile(wst)) |fw| {
                                                            if (fw.label_token == null and fw.payload_token == null and fw.error_token == null and fw.ast.else_expr == .none) {
                                                                if (fw.ast.cont_expr.unwrap()) |ce_n| {
                                                                    const ucond = unwrapGrouped(&tree, fw.ast.cond_expr);
                                                                    const uce = unwrapGrouped(&tree, ce_n);
                                                                    const body_is_blk = switch (tree.nodeTag(fw.ast.then_expr)) {
                                                                        .block, .block_semicolon, .block_two, .block_two_semicolon => true,
                                                                        else => false,
                                                                    };
                                                                    if (body_is_blk and tree.tokenTag(tree.firstToken(fw.ast.then_expr)) == .l_brace and
                                                                        tree.nodeTag(ucond) == .less_than and tree.nodeTag(uce) == .assign_add)
                                                                    {
                                                                        const cl_i, const cr_i = tree.nodeData(ucond).node_and_node;
                                                                        const sl_i, const sr_i = tree.nodeData(uce).node_and_node;
                                                                        const ucl = unwrapGrouped(&tree, cl_i);
                                                                        const usl = unwrapGrouped(&tree, sl_i);
                                                                        const usr = unwrapGrouped(&tree, sr_i);
                                                                        if (tree.nodeTag(ucl) == .identifier and std.mem.eql(u8, tree.getNodeSource(ucl), idx_nm) and
                                                                            tree.nodeTag(usl) == .identifier and std.mem.eql(u8, tree.getNodeSource(usl), idx_nm) and
                                                                            tree.nodeTag(usr) == .number_literal and std.mem.eql(u8, std.mem.trim(u8, tree.getNodeSource(usr), " \t\r\n"), "1") and
                                                                            !c25HasNonFieldIdentInTokens(&tree, tree.firstToken(cr_i), tree.lastToken(cr_i), idx_nm))
                                                                        {
                                                                            const used_after_w = if (si + 2 < stmts.len)
                                                                                c25HasNonFieldIdentInTokens(&tree, tree.firstToken(stmts[si + 2]), bl, idx_nm)
                                                                            else
                                                                                false;
                                                                            if (!used_after_w) {
                                                                                const wbf = tree.firstToken(fw.ast.then_expr);
                                                                                const wbl = tree.lastToken(fw.ast.then_expr);
                                                                                var idx_ok = true;
                                                                                var decl_cnt_i: usize = 0;
                                                                                for (fbk.nodes.items) |nd_chk| {
                                                                                    const ncf = tree.firstToken(nd_chk);
                                                                                    if (ncf < bf or tree.lastToken(nd_chk) > bl) continue;
                                                                                    if (tree.fullVarDecl(nd_chk)) |svd_i| {
                                                                                        const snti = svd_i.ast.mut_token + 1;
                                                                                        if (tree.tokenTag(snti) == .identifier and std.mem.eql(u8, tree.tokenSlice(snti), idx_nm)) decl_cnt_i += 1;
                                                                                    }
                                                                                    if (ncf < wbf or tree.lastToken(nd_chk) > wbl) continue;
                                                                                    if (tree.nodeTag(nd_chk) == .address_of) {
                                                                                        const sa_i = tree.nodeData(nd_chk).node;
                                                                                        if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(sa_i), tree.lastToken(sa_i), idx_nm)) idx_ok = false;
                                                                                    } else switch (tree.nodeTag(nd_chk)) {
                                                                                        .assign, .assign_add, .assign_sub, .assign_mul, .assign_div, .assign_mod, .assign_shl, .assign_shr, .assign_bit_and, .assign_bit_or, .assign_bit_xor, .assign_add_wrap, .assign_sub_wrap, .assign_mul_wrap => {
                                                                                            const ml_i, _ = tree.nodeData(nd_chk).node_and_node;
                                                                                            const uml_i = unwrapGrouped(&tree, ml_i);
                                                                                            if (tree.nodeTag(uml_i) == .identifier and std.mem.eql(u8, tree.getNodeSource(uml_i), idx_nm)) idx_ok = false;
                                                                                        },
                                                                                        else => {},
                                                                                    }
                                                                                }
                                                                                if (decl_cnt_i != 1) idx_ok = false;

                                                                                const ucr = unwrapGrouped(&tree, cr_i);
                                                                                var range_opt: ?[]const u8 = null;
                                                                                if (idx_ok and tree.nodeTag(ucr) == .number_literal) {
                                                                                    const lits = std.mem.trim(u8, tree.getNodeSource(ucr), " \t\r\n");
                                                                                    if (std.fmt.parseInt(usize, lits, 0) catch null) |lit_b| {
                                                                                        if (lit_b >= start_v and lit_b <= 0x7fffffff) {
                                                                                            range_opt = try std.fmt.allocPrint(a, "{d}..{d}", .{ start_v, lit_b });
                                                                                        }
                                                                                    }
                                                                                } else if (idx_ok) {
                                                                                    var bound_pure = true;
                                                                                    var bound_has_mem = false;
                                                                                    var bound_idents: std.ArrayListUnmanaged([]const u8) = .empty;
                                                                                    var bound_fields: std.ArrayListUnmanaged([]const u8) = .empty;
                                                                                    const crf = tree.firstToken(cr_i);
                                                                                    const crl = tree.lastToken(cr_i);
                                                                                    for (fbk.nodes.items) |nd_b| {
                                                                                        const nbf = tree.firstToken(nd_b);
                                                                                        if (nbf < crf or tree.lastToken(nd_b) > crl) continue;
                                                                                        switch (tree.nodeTag(nd_b)) {
                                                                                            .call, .call_comma, .call_one, .call_one_comma => {
                                                                                                var cbb: [1]Ast.Node.Index = undefined;
                                                                                                if (tree.fullCall(&cbb, nd_b)) |fcb| {
                                                                                                    const fn_b = std.mem.trim(u8, tree.getNodeSource(fcb.ast.fn_expr), " \t\r\n");
                                                                                                    if (!std.mem.eql(u8, fn_b, "c2zTruncInt")) bound_pure = false;
                                                                                                } else bound_pure = false;
                                                                                            },
                                                                                            .block, .block_semicolon, .block_two, .block_two_semicolon, .@"while", .while_simple, .while_cont => bound_pure = false,
                                                                                            .deref, .array_access => bound_has_mem = true,
                                                                                            .field_access => {
                                                                                                _, const ftk_b = tree.nodeData(nd_b).node_and_token;
                                                                                                try bound_fields.append(a, tree.tokenSlice(ftk_b));
                                                                                            },
                                                                                            else => {},
                                                                                        }
                                                                                    }
                                                                                    var btk = crf;
                                                                                    while (btk <= crl) : (btk += 1) {
                                                                                        if (tree.tokenTag(btk) == .identifier and (btk == 0 or tree.tokenTag(btk - 1) != .period)) {
                                                                                            const bid = tree.tokenSlice(btk);
                                                                                            if (!std.mem.eql(u8, bid, "c2zTruncInt")) try bound_idents.append(a, bid);
                                                                                        }
                                                                                    }
                                                                                    if (bound_has_mem and bound_idents.items.len > 0) {
                                                                                        var all_ro_p = true;
                                                                                        for (bound_idents.items) |bid_r| {
                                                                                            if (!ro_ptr_params.contains(bid_r)) all_ro_p = false;
                                                                                        }
                                                                                        if (all_ro_p) bound_has_mem = false;
                                                                                    }
                                                                                    if (bound_pure) {
                                                                                        for (fbk.nodes.items) |nd_w| {
                                                                                            const nwf = tree.firstToken(nd_w);
                                                                                            if (nwf < wbf or tree.lastToken(nd_w) > wbl) continue;
                                                                                            if (tree.nodeTag(nd_w) == .address_of) {
                                                                                                const sa_w = tree.nodeData(nd_w).node;
                                                                                                for (bound_idents.items) |bid| {
                                                                                                    if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(sa_w), tree.lastToken(sa_w), bid)) bound_pure = false;
                                                                                                }
                                                                                            } else switch (tree.nodeTag(nd_w)) {
                                                                                                .call, .call_comma, .call_one, .call_one_comma => {
                                                                                                    if (bound_has_mem) {
                                                                                                        var cbw: [1]Ast.Node.Index = undefined;
                                                                                                        if (tree.fullCall(&cbw, nd_w)) |fcw| {
                                                                                                            const fn_w = std.mem.trim(u8, tree.getNodeSource(fcw.ast.fn_expr), " \t\r\n");
                                                                                                            if (!std.mem.startsWith(u8, fn_w, "c2z")) bound_pure = false;
                                                                                                        } else bound_pure = false;
                                                                                                    }
                                                                                                },
                                                                                                .assign, .assign_add, .assign_sub, .assign_mul, .assign_div, .assign_mod, .assign_shl, .assign_shr, .assign_bit_and, .assign_bit_or, .assign_bit_xor, .assign_add_wrap, .assign_sub_wrap, .assign_mul_wrap => {
                                                                                                    const ml_w, _ = tree.nodeData(nd_w).node_and_node;
                                                                                                    for (bound_idents.items) |bid| {
                                                                                                        if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(ml_w), tree.lastToken(ml_w), bid)) bound_pure = false;
                                                                                                    }
                                                                                                    if (bound_has_mem) {
                                                                                                        const uml_w = unwrapGrouped(&tree, ml_w);
                                                                                                        if (tree.nodeTag(uml_w) == .deref or tree.nodeTag(uml_w) == .array_access) bound_pure = false;
                                                                                                        if (tree.nodeTag(uml_w) == .field_access) {
                                                                                                            _, const ftk_w = tree.nodeData(uml_w).node_and_token;
                                                                                                            for (bound_fields.items) |bfld| {
                                                                                                                if (std.mem.eql(u8, tree.tokenSlice(ftk_w), bfld)) bound_pure = false;
                                                                                                            }
                                                                                                        }
                                                                                                    }
                                                                                                },
                                                                                                else => {},
                                                                                            }
                                                                                            if (!bound_pure) break;
                                                                                        }
                                                                                    }
                                                                                    if (bound_pure) {
                                                                                        need_loop_bound = true;
                                                                                        const bsrc = std.mem.trim(u8, tree.getNodeSource(cr_i), " \t\r\n");
                                                                                        range_opt = try std.fmt.allocPrint(a, "{d}..c2zLoopBound({d}, {s})", .{ start_v, start_v, bsrc });
                                                                                    }
                                                                                }

                                                                                if (range_opt) |rng_s| {
                                                                                    const lbrace_end: usize = @as(usize, tree.tokenStart(wbf)) + 1;
                                                                                    const used_in_body = if (wbf + 1 < wbl)
                                                                                        c25HasNonFieldIdentInTokens(&tree, wbf + 1, wbl - 1, idx_nm)
                                                                                    else
                                                                                        false;
                                                                                    const hdr_rep = if (!used_in_body)
                                                                                        try std.fmt.allocPrint(a, "for ({s}) |_| {{", .{rng_s})
                                                                                    else if (std.mem.eql(u8, c25NormTypeStr(ity_s, &raw_aliases), "usize"))
                                                                                        try std.fmt.allocPrint(a, "for ({s}) |{s}| {{", .{ rng_s, idx_nm })
                                                                                    else blk_cap: {
                                                                                        need_trunc_int = true;
                                                                                        for_seq += 1;
                                                                                        var cap_nm = try std.fmt.allocPrint(a, "c2z_for_{d}", .{for_seq});
                                                                                        while (c25HasNonFieldIdentInTokens(&tree, fn_first, fn_last, cap_nm)) {
                                                                                            for_seq += 1;
                                                                                            cap_nm = try std.fmt.allocPrint(a, "c2z_for_{d}", .{for_seq});
                                                                                        }
                                                                                        break :blk_cap try std.fmt.allocPrint(a, "for ({s}) |{s}| {{\nconst {s}: {s} = c2zTruncInt({s}, {s});\n", .{ rng_s, cap_nm, idx_nm, ity_s, ity_s, cap_nm });
                                                                                    };
                                                                                    try edits.append(a, .{ .start = st_s, .end = st_e, .replacement = "" });
                                                                                    try edits.append(a, .{ .start = ws_s, .end = lbrace_end, .replacement = hdr_rep });
                                                                                    try claimed.append(a, .{ .start = st_s, .end = st_e });
                                                                                    try claimed.append(a, .{ .start = ws_s, .end = ws_e });
                                                                                    si += 1;
                                                                                    continue;
                                                                                }
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                // C. Pure Countdown Loop: `while (cnt > 0) { cnt -= 1; REST }` or `while (cnt > 0) : (cnt -= 1) { REST }` -> `for (0..c2zLoopBound(0, cnt)) |_| { REST }`
                if (tree.fullWhile(st)) |fw_cd| {
                    if (fw_cd.label_token == null and fw_cd.payload_token == null and fw_cd.error_token == null and fw_cd.ast.else_expr == .none) {
                        const ucond_cd = unwrapGrouped(&tree, fw_cd.ast.cond_expr);
                        var wbs: [2]Ast.Node.Index = undefined;
                        if (tree.nodeTag(ucond_cd) == .greater_than and tree.tokenTag(tree.firstToken(fw_cd.ast.then_expr)) == .l_brace) {
                            if (switch (tree.nodeTag(fw_cd.ast.then_expr)) {
                                .block, .block_semicolon, .block_two, .block_two_semicolon => tree.blockStatements(&wbs, fw_cd.ast.then_expr),
                                else => null,
                            }) |cd_stmts| {
                                const cdl, const cdr = tree.nodeData(ucond_cd).node_and_node;
                                const ucdl = unwrapGrouped(&tree, cdl);
                                const ucdr = unwrapGrouped(&tree, cdr);
                                if (tree.nodeTag(ucdl) == .identifier and tree.nodeTag(ucdr) == .number_literal and
                                    std.mem.eql(u8, std.mem.trim(u8, tree.getNodeSource(ucdr), " \t\r\n"), "0"))
                                {
                                    const cnt_nm = tree.getNodeSource(ucdl);
                                    if (blk_int_vars.get(cnt_nm)) |cnt_decl_si| {
                                        if (cnt_decl_si < si) {
                                            var dec_in_body0 = false;
                                            var dec_ok = false;
                                            if (fw_cd.ast.cont_expr.unwrap()) |ce_cd| {
                                                const uce_cd = unwrapGrouped(&tree, ce_cd);
                                                if (tree.nodeTag(uce_cd) == .assign_sub) {
                                                    const dl, const dr = tree.nodeData(uce_cd).node_and_node;
                                                    if (tree.nodeTag(unwrapGrouped(&tree, dl)) == .identifier and std.mem.eql(u8, tree.getNodeSource(unwrapGrouped(&tree, dl)), cnt_nm) and
                                                        tree.nodeTag(unwrapGrouped(&tree, dr)) == .number_literal and std.mem.eql(u8, std.mem.trim(u8, tree.getNodeSource(unwrapGrouped(&tree, dr)), " \t\r\n"), "1"))
                                                    {
                                                        dec_ok = true;
                                                    }
                                                }
                                            } else if (cd_stmts.len >= 2 and tree.nodeTag(cd_stmts[0]) == .assign_sub) {
                                                const dl0, const dr0 = tree.nodeData(cd_stmts[0]).node_and_node;
                                                if (tree.nodeTag(unwrapGrouped(&tree, dl0)) == .identifier and std.mem.eql(u8, tree.getNodeSource(unwrapGrouped(&tree, dl0)), cnt_nm) and
                                                    tree.nodeTag(unwrapGrouped(&tree, dr0)) == .number_literal and std.mem.eql(u8, std.mem.trim(u8, tree.getNodeSource(unwrapGrouped(&tree, dr0)), " \t\r\n"), "1"))
                                                {
                                                    dec_ok = true;
                                                    dec_in_body0 = true;
                                                }
                                            }
                                            if (dec_ok) {
                                                const wbf_cd = tree.firstToken(fw_cd.ast.then_expr);
                                                const wbl_cd = tree.lastToken(fw_cd.ast.then_expr);
                                                const rest_start_tok = if (dec_in_body0) tree.firstToken(cd_stmts[1]) else (wbf_cd + 1);
                                                const used_in_rest = if (rest_start_tok < wbl_cd)
                                                    c25HasNonFieldIdentInTokens(&tree, rest_start_tok, wbl_cd - 1, cnt_nm)
                                                else
                                                    false;
                                                const used_after_cd = if (si + 1 < stmts.len)
                                                    c25HasNonFieldIdentInTokens(&tree, tree.firstToken(stmts[si + 1]), bl, cnt_nm)
                                                else
                                                    false;
                                                var addr_cd = false;
                                                for (fbk.nodes.items) |nd_ad| {
                                                    if (tree.nodeTag(nd_ad) == .address_of) {
                                                        const sa_ad = tree.nodeData(nd_ad).node;
                                                        if (c25HasNonFieldIdentInTokens(&tree, tree.firstToken(sa_ad), tree.lastToken(sa_ad), cnt_nm)) addr_cd = true;
                                                    }
                                                }
                                                if (!used_in_rest and !used_after_cd and !addr_cd) {
                                                    need_loop_bound = true;
                                                    const rep_end = if (dec_in_body0) c25StmtEndWithSemi(&tree, cd_stmts[0]) else (@as(usize, tree.tokenStart(wbf_cd)) + 1);
                                                    try edits.append(a, .{
                                                        .start = st_s,
                                                        .end = rep_end,
                                                        .replacement = try std.fmt.allocPrint(a, "for (0..c2zLoopBound(0, {s})) |_| {{", .{cnt_nm}),
                                                    });
                                                    try claimed.append(a, .{ .start = st_s, .end = st_e });
                                                    continue;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    if (edits.items.len == 0) return null;
    std.mem.sort(SpanEdit, edits.items, {}, spanEditLessThan);
    const disj = try filterDisjointSpanEdits(a, edits.items);
    if (disj.len == 0) return null;
    const body_out = (try renderWithSpanEdits(gpa, src_z, &.{}, disj)) orelse return null;
    if (!need_loop_bound and !need_trunc_int) return body_out;
    defer gpa.free(body_out);

    var hdr: std.ArrayListUnmanaged(u8) = .empty;
    if (need_loop_bound and std.mem.indexOf(u8, body_out, "fn c2zLoopBound(") == null) {
        try hdr.appendSlice(
            a,
            "inline fn c2zLoopBound(start: usize, end_v: anytype) usize {\n" ++
                "    if (comptime (@typeInfo(@TypeOf(end_v)) == .comptime_int or @typeInfo(@TypeOf(end_v)).int.signedness == .signed)) {\n" ++
                "        if (end_v <= 0) return start;\n" ++
                "    }\n" ++
                "    const uend: usize = @import(\"std\").math.cast(usize, end_v) orelse 0;\n" ++
                "    return if (uend > start) uend else start;\n" ++
                "}\n",
        );
    }
    if (need_trunc_int and std.mem.indexOf(u8, body_out, "fn c2zTruncInt(") == null) {
        try hdr.appendSlice(
            a,
            "fn c2zTruncInt(comptime DstT: type, v: anytype) DstT {\n" ++
                "    const dstInfo = @typeInfo(DstT).int;\n" ++
                "    const bits = dstInfo.bits;\n" ++
                "    if (comptime bits == 0) return 0;\n" ++
                "    if (comptime bits >= 128) {\n" ++
                "        return if (@import(\"std\").math.cast(DstT, v)) |c2zP| c2zP else ~(@import(\"std\").math.cast(DstT, ~v) orelse 0);\n" ++
                "    }\n" ++
                "    const rawV = if (comptime @typeInfo(@TypeOf(v)) == .@\"enum\") @intFromEnum(v) else if (comptime @typeInfo(@TypeOf(v)) == .bool) c2zB: { const oneB: u1 = 1; const zeroB: u1 = 0; break :c2zB if (v) oneB else zeroB; } else v;\n" ++
                "    const oneI: i128 = 1;\n" ++
                "    const modV: i128 = oneI << bits;\n" ++
                "    const uval: i128 = if (comptime (@typeInfo(@TypeOf(rawV)) == .comptime_int or @typeInfo(@TypeOf(rawV)).int.signedness == .signed)) c2zS: {\n" ++
                "        const wideS: i128 = rawV;\n" ++
                "        break :c2zS @mod(wideS, modV);\n" ++
                "    } else c2zU: {\n" ++
                "        const oneU: u128 = 1;\n" ++
                "        const maskU: u128 = (oneU << bits) - 1;\n" ++
                "        const wideU: u128 = rawV;\n" ++
                "        break :c2zU @import(\"std\").math.cast(i128, wideU & maskU) orelse 0;\n" ++
                "    };\n" ++
                "    const sval: i128 = if (comptime dstInfo.signedness == .signed)\n" ++
                "        (if (uval >= (oneI << (bits - 1))) uval - modV else uval)\n" ++
                "    else\n" ++
                "        uval;\n" ++
                "    return @import(\"std\").math.cast(DstT, sval) orelse 0;\n" ++
                "}\n",
        );
    }
    if (hdr.items.len == 0) return try gpa.dupeSentinel(u8, body_out, 0);
    try hdr.appendSlice(a, body_out);
    return try gpa.dupeSentinel(u8, hdr.items, 0);
}

/// Stage 25A: Pure in-RAM `O(N)` pass that unwraps plain unlabeled C compound `{ ... }` blocks,
/// strips dead `_ = &x;` discards, sinks non-adjacent C89 `var x: T = undefined;` declarations
/// directly into their first assignment (`const`/`var`), splits straight-line `k`-reassignment
/// `var` chains into SSA `const`s, and demotes remaining unmutated `var`s!
pub fn sinkNonAdjacentUndefinedAndDemoteInRam(gpa: Allocator, source_z: [:0]const u8) ![:0]u8 {
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, source_z, 0);
    errdefer gpa.free(cur);

    // 1. Unwrap plain unlabeled `{ ... }` macro/compound sub-blocks (up to 3 nesting levels)
    var uw_round: usize = 0;
    while (uw_round < 3) : (uw_round += 1) {
        if (try c25UnwrapPlainCompoundBlocksOnce(gpa, cur)) |nxt| {
            const same = std.mem.eql(u8, nxt, cur);
            gpa.free(cur);
            cur = nxt;
            if (same) break;
        } else break;
    }

    // 2. Strip dead `_ = &x;` discards before sinking `undefined`
    {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();
        var stats = EngineStats{};
        var t0 = try Ast.parse(a, cur, .{ .mode = .zig });
        if (t0.errors.len == 0) {
            const ed0 = try filterDisjointSpanEdits(a, try collectDeadAddrDiscardEdits(a, &t0, &stats));
            if (ed0.len > 0) {
                if (try renderWithSpanEdits(gpa, cur, &.{}, ed0)) |n0| {
                    gpa.free(cur);
                    cur = n0;
                }
            }
        }
    }

    // 3. Sink non-adjacent `var x: T = undefined;` (up to 3 rounds for multi-var blocks)
    var sk_round: usize = 0;
    while (sk_round < 3) : (sk_round += 1) {
        if (try c25SinkSplitUndefinedVarsOnce(gpa, cur)) |nxt| {
            const same = std.mem.eql(u8, nxt, cur);
            gpa.free(cur);
            cur = nxt;
            if (same) break;
        } else break;
    }

    // 3b. Fold union type-puns + canonicalize `for (start..bound)` & countdown loops (Stage 26A) BEFORE SSA chains!
    var lp_round: usize = 0;
    while (lp_round < 2) : (lp_round += 1) {
        if (try c26FoldUnionTypePunsAndCanonicalizeLoopsOnce(gpa, cur)) |lnxt| {
            const lsame = std.mem.eql(u8, lnxt, cur);
            gpa.free(cur);
            cur = lnxt;
            if (lsame) break;
        } else break;
    }

    // 4. Lift pure branch/switch value assignments + localize dead-after-switch vars + straight-line SSA `const` chains!
    var outer_ssa: usize = 0;
    while (outer_ssa < 4) : (outer_ssa += 1) {
        var changed_outer = false;
        if (try c25LiftPureBranchAssignsAndDeadTailMutOnce(gpa, cur)) |b_nxt| {
            if (!std.mem.eql(u8, b_nxt, cur)) {
                gpa.free(cur);
                cur = b_nxt;
                changed_outer = true;
            } else gpa.free(b_nxt);
        }
        var ssa_round: usize = 0;
        while (ssa_round < 8) : (ssa_round += 1) {
            if (try c25PromoteStraightLineVarSsaChainsOnce(gpa, cur)) |nxt| {
                const same = std.mem.eql(u8, nxt, cur);
                gpa.free(cur);
                cur = nxt;
                if (same) break;
                changed_outer = true;
            } else break;
        }
        if (!changed_outer) break;
    }

    if (try c26FoldUnionTypePunsAndCanonicalizeLoopsOnce(gpa, cur)) |lnxt2| {
        gpa.free(cur);
        cur = lnxt2;
    }

    // 4b. Deterministically zero-init any remaining unsinkable loop-carried scalar/pointer `var x: T = undefined;` (`N14` -> `0`)!
    {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();
        var tu = try Ast.parse(a, cur, .{ .mode = .zig });
        if (tu.errors.len == 0) {
            var aliases_u: std.StringHashMapUnmanaged([]const u8) = .empty;
            for (tu.rootDecls()) |rdu| {
                if (tu.fullVarDecl(rdu)) |rvu| {
                    const ntu = rvu.ast.mut_token + 1;
                    if (tu.tokenTag(ntu) == .identifier and tu.tokenTag(rvu.ast.mut_token) == .keyword_const and rvu.ast.type_node == .none) {
                        if (rvu.ast.init_node.unwrap()) |inu| {
                            try aliases_u.put(a, tu.tokenSlice(ntu), std.mem.trim(u8, tu.getNodeSource(inu), " \t\r\n"));
                        }
                    }
                }
            }
            var u_eds: std.ArrayListUnmanaged(SpanEdit) = .empty;
            var ni_u: u32 = 1;
            while (ni_u < tu.nodes.len) : (ni_u += 1) {
                const nu: Ast.Node.Index = @enumFromInt(ni_u);
                if (tu.nodeTag(nu) == .global_var_decl) continue;
                const vdu = tu.fullVarDecl(nu) orelse continue;
                if (tu.tokenTag(vdu.ast.mut_token) != .keyword_var) continue;
                const tnu = vdu.ast.type_node.unwrap() orelse continue;
                const inu = vdu.ast.init_node.unwrap() orelse continue;
                const uinu = unwrapGrouped(&tu, inu);
                if (tu.nodeTag(uinu) != .identifier or !std.mem.eql(u8, tu.getNodeSource(uinu), "undefined")) continue;
                const ts_u = c25NormTypeStr(tu.getNodeSource(tnu), &aliases_u);
                var zero_lit: ?[]const u8 = null;
                if (std.mem.startsWith(u8, ts_u, "[*c]") or std.mem.startsWith(u8, ts_u, "?*") or std.mem.startsWith(u8, ts_u, "?[*")) {
                    zero_lit = "null";
                } else if (std.mem.eql(u8, ts_u, "bool")) {
                    zero_lit = "false";
                } else if (std.mem.eql(u8, ts_u, "f32") or std.mem.eql(u8, ts_u, "f64") or std.mem.eql(u8, ts_u, "c_longdouble")) {
                    zero_lit = "0.0";
                } else if (classifyScalarType(ts_u) != null) {
                    zero_lit = "0";
                } else if (std.mem.startsWith(u8, ts_u, "[") and !std.mem.startsWith(u8, ts_u, "[]") and !std.mem.startsWith(u8, ts_u, "[*")) {
                    if (std.mem.indexOfScalar(u8, ts_u, ']')) |rbu| {
                        const el_u = c25NormTypeStr(ts_u[rbu + 1 ..], &aliases_u);
                        if (std.mem.eql(u8, el_u, "f32") or std.mem.eql(u8, el_u, "f64")) {
                            zero_lit = "@splat(0.0)";
                        } else if (classifyScalarType(el_u) != null) {
                            zero_lit = "@splat(0)";
                        }
                    }
                }
                if (zero_lit) |zl| {
                    const isp = nodeSpan(&tu, inu);
                    try u_eds.append(a, .{ .start = isp.start, .end = isp.end, .replacement = zl });
                }
            }
            if (u_eds.items.len > 0) {
                std.mem.sort(SpanEdit, u_eds.items, {}, spanEditLessThan);
                const u_disj = try filterDisjointSpanEdits(a, u_eds.items);
                if (u_disj.len > 0) {
                    if (try renderWithSpanEdits(gpa, cur, &.{}, u_disj)) |nu_z| {
                        gpa.free(cur);
                        cur = nu_z;
                    }
                }
            }
        }
    }

    // 5. Final `var -> const` demotion + dead `_ = &x;` cleanup
    {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();
        var stats = EngineStats{};
        var td = try Ast.parse(a, cur, .{ .mode = .zig });
        if (td.errors.len == 0) {
            const edd = try filterDisjointSpanEdits(a, try collectDemoteVarEdits(a, &td, &stats));
            if (edd.len > 0) {
                if (try renderWithSpanEdits(gpa, cur, &.{}, edd)) |nd| {
                    gpa.free(cur);
                    cur = nd;
                }
            }
        }
    }
    {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();
        var stats = EngineStats{};
        var tdisc = try Ast.parse(a, cur, .{ .mode = .zig });
        if (tdisc.errors.len == 0) {
            const edisc = try filterDisjointSpanEdits(a, try collectDeadAddrDiscardEdits(a, &tdisc, &stats));
            if (edisc.len > 0) {
                if (try renderWithSpanEdits(gpa, cur, &.{}, edisc)) |ndisc| {
                    gpa.free(cur);
                    cur = ndisc;
                }
            }
        }
    }

    return cur;
}

fn c25NormTypeStr(raw: []const u8, aliases: *const std.StringHashMapUnmanaged([]const u8)) []const u8 {
    var s = std.mem.trim(u8, raw, " \t\r\n");
    var d: usize = 0;
    while (d < 8) : (d += 1) {
        if (std.mem.eql(u8, s, "c_short")) return "i16";
        if (std.mem.eql(u8, s, "c_ushort")) return "u16";
        if (std.mem.eql(u8, s, "c_int")) return "i32";
        if (std.mem.eql(u8, s, "c_uint")) return "u32";
        if (std.mem.eql(u8, s, "c_longlong")) return "i64";
        if (std.mem.eql(u8, s, "c_ulonglong")) return "u64";
        if (aliases.get(s)) |nxt| {
            s = std.mem.trim(u8, nxt, " \t\r\n");
            continue;
        }
        if (std.mem.startsWith(u8, s, "[*c]const ")) {
            const sub = std.mem.trim(u8, s[10..], " \t\r\n");
            if (aliases.get(sub)) |an| {
                _ = an;
            }
        }
        break;
    }
    return s;
}

fn c25IsAlign1PtrType(raw_ty: []const u8, aliases: *const std.StringHashMapUnmanaged([]const u8)) bool {
    const s = c25NormTypeStr(raw_ty, aliases);
    if (std.mem.eql(u8, s, "?*anyopaque") or std.mem.eql(u8, s, "?*const anyopaque") or
        std.mem.eql(u8, s, "*anyopaque") or std.mem.eql(u8, s, "*const anyopaque"))
    {
        return true;
    }
    const pfxs = [_][]const u8{ "[*c]const ", "[*c]", "[*]const ", "[*]", "?*const ", "?*", "*const ", "*" };
    for (pfxs) |p| {
        if (std.mem.startsWith(u8, s, p)) {
            const elem = c25NormTypeStr(s[p.len..], aliases);
            return std.mem.eql(u8, elem, "u8") or std.mem.eql(u8, elem, "i8") or
                std.mem.eql(u8, elem, "c_char") or std.mem.eql(u8, elem, "anyopaque");
        }
    }
    return false;
}

fn c25SameTypeModAliases(a_raw: []const u8, b_raw: []const u8, aliases: *const std.StringHashMapUnmanaged([]const u8)) bool {
    const a_s = c25NormTypeStr(a_raw, aliases);
    const b_s = c25NormTypeStr(b_raw, aliases);
    if (std.mem.eql(u8, a_s, b_s)) return true;
    const pfxs = [_][]const u8{ "[*c]const ", "[*c]", "?*const ", "?*", "*const ", "*" };
    for (pfxs) |p| {
        if (std.mem.startsWith(u8, a_s, p) and std.mem.startsWith(u8, b_s, p)) {
            const a_is_c = std.mem.indexOf(u8, a_s[0..p.len], "const") != null or std.mem.startsWith(u8, std.mem.trimStart(u8, a_s[p.len..], " "), "const ");
            const b_is_c = std.mem.indexOf(u8, b_s[0..p.len], "const") != null or std.mem.startsWith(u8, std.mem.trimStart(u8, b_s[p.len..], " "), "const ");
            if (a_is_c == b_is_c) {
                return std.mem.eql(u8, c25NormTypeStr(a_s[p.len..], aliases), c25NormTypeStr(b_s[p.len..], aliases));
            }
        }
    }
    return false;
}

fn c25IsExactDyadicF32Literal(lit_raw: []const u8) bool {
    const s = std.mem.trim(u8, lit_raw, " \t\r\n");
    if (s.len == 0) return false;
    const v64 = std.fmt.parseFloat(f64, s) catch return false;
    if (!std.math.isFinite(v64)) return false;
    const v32: f32 = @floatCast(v64);
    if (!std.math.isFinite(v32)) return false;
    return @as(f64, v32) == v64;
}

fn c25PeelFloatAndPtrPassOnce(gpa: Allocator, src_z: [:0]const u8) !?[:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return null;

    var raw_aliases: std.StringHashMapUnmanaged([]const u8) = .empty;
    var root_var_tys: std.StringHashMapUnmanaged([]const u8) = .empty;
    var root_struct_field_tys1: std.StringHashMapUnmanaged([]const u8) = .empty;
    const WsFieldPair1 = struct { k: []const u8, v: []const u8 };
    var named_ws_fields1: std.StringHashMapUnmanaged([]const WsFieldPair1) = .empty;
    var fn_ret_tys: std.StringHashMapUnmanaged([]const u8) = .empty;
    var fn_param_tys: std.StringHashMapUnmanaged([]const []const u8) = .empty;
    var variadic_fns: std.StringHashMapUnmanaged(usize) = .empty;

    const FnRetSpan25 = struct { first: Ast.TokenIndex, last: Ast.TokenIndex, ret_ty: []const u8 };
    var fn_ret_spans: std.ArrayListUnmanaged(FnRetSpan25) = .empty;

    for (tree.rootDecls()) |rd| {
        if (tree.fullVarDecl(rd)) |vd| {
            const ntok = vd.ast.mut_token + 1;
            if (tree.tokenTag(ntok) != .identifier) continue;
            const rnm = tree.tokenSlice(ntok);
            if (vd.ast.type_node.unwrap()) |tn| {
                try root_var_tys.put(a, rnm, std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n"));
            } else if (tree.tokenTag(vd.ast.mut_token) == .keyword_const) {
                if (vd.ast.init_node.unwrap()) |in_n| {
                    const u_in = unwrapGrouped(&tree, in_n);
                    var cdb: [2]Ast.Node.Index = undefined;
                    if (tree.fullContainerDecl(&cdb, u_in)) |cd| {
                        var wfp1: std.ArrayListUnmanaged(WsFieldPair1) = .empty;
                        for (cd.ast.members) |m_n| {
                            if (tree.fullContainerField(m_n)) |cf| {
                                if (!cf.ast.tuple_like) {
                                    if (cf.ast.type_expr.unwrap()) |fte| {
                                        const fnm = tree.tokenSlice(cf.ast.main_token);
                                        const fts = std.mem.trim(u8, tree.getNodeSource(fte), " \t\r\n");
                                        try wfp1.append(a, .{ .k = fnm, .v = fts });
                                        if (root_struct_field_tys1.get(fnm)) |prev_ft| {
                                            if (!c25SameTypeModAliases(prev_ft, fts, &raw_aliases)) {
                                                try root_struct_field_tys1.put(a, fnm, "");
                                            }
                                        } else {
                                            try root_struct_field_tys1.put(a, fnm, fts);
                                        }
                                    }
                                }
                            }
                        }
                        if (std.mem.startsWith(u8, rnm, "C2zWs")) try named_ws_fields1.put(a, rnm, try wfp1.toOwnedSlice(a));
                    } else {
                        try raw_aliases.put(a, rnm, std.mem.trim(u8, tree.getNodeSource(in_n), " \t\r\n"));
                    }
                }
            }
        } else {
            const pnode = switch (tree.nodeTag(rd)) {
                .fn_decl => tree.nodeData(rd).node_and_node[0],
                .fn_proto, .fn_proto_simple, .fn_proto_one, .fn_proto_multi => rd,
                else => continue,
            };
            var fb: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&fb, pnode)) |fp| {
                if (fp.name_token) |nt| {
                    const fnm = tree.tokenSlice(nt);
                    if (fp.ast.return_type.unwrap()) |rn| {
                        const rts = std.mem.trim(u8, tree.getNodeSource(rn), " \t\r\n");
                        try fn_ret_tys.put(a, fnm, rts);
                        if (tree.nodeTag(rd) == .fn_decl) {
                            try fn_ret_spans.append(a, .{ .first = tree.firstToken(rd), .last = tree.lastToken(rd), .ret_ty = rts });
                        }
                    }
                    var plist: std.ArrayListUnmanaged([]const u8) = .empty;
                    var pit = fp.iterate(&tree);
                    var pidx: usize = 0;
                    while (pit.next()) |pm| {
                        pidx += 1;
                        if (pm.type_expr) |pte| {
                            try plist.append(a, std.mem.trim(u8, tree.getNodeSource(pte), " \t\r\n"));
                        } else {
                            try plist.append(a, "");
                        }
                    }
                    try fn_param_tys.put(a, fnm, try plist.toOwnedSlice(a));
                    var ptk = fp.ast.fn_token;
                    const plast = tree.lastToken(pnode);
                    while (ptk <= plast) : (ptk += 1) {
                        if (tree.tokenTag(ptk) == .ellipsis3) {
                            try variadic_fns.put(a, fnm, pidx);
                            break;
                        }
                    }
                }
            }
        }
    }

    // Register standard libc / c2zig void* helpers
    if (!fn_param_tys.contains("c2zHeapFree")) try fn_param_tys.put(a, "c2zHeapFree", &.{"?*anyopaque"});
    if (!fn_param_tys.contains("c2zHeapRealloc")) try fn_param_tys.put(a, "c2zHeapRealloc", &.{ "?*anyopaque", "usize" });
    if (!fn_param_tys.contains("free")) try fn_param_tys.put(a, "free", &.{"?*anyopaque"});
    if (!fn_param_tys.contains("realloc")) try fn_param_tys.put(a, "realloc", &.{ "?*anyopaque", "usize" });
    if (!fn_param_tys.contains("memcpy")) try fn_param_tys.put(a, "memcpy", &.{ "?*anyopaque", "?*const anyopaque", "usize" });
    if (!fn_param_tys.contains("memmove")) try fn_param_tys.put(a, "memmove", &.{ "?*anyopaque", "?*const anyopaque", "usize" });
    if (!fn_param_tys.contains("memset")) try fn_param_tys.put(a, "memset", &.{ "?*anyopaque", "c_int", "usize" });

    var ptr_arith_operands: std.AutoHashMapUnmanaged(u32, void) = .empty;
    {
        var ni_pa: u32 = 1;
        while (ni_pa < tree.nodes.len) : (ni_pa += 1) {
            const npa: Ast.Node.Index = @enumFromInt(ni_pa);
            switch (tree.nodeTag(npa)) {
                .add, .sub, .add_wrap, .sub_wrap => {
                    const pl, const pr = tree.nodeData(npa).node_and_node;
                    try ptr_arith_operands.put(a, @intFromEnum(unwrapGrouped(&tree, pl)), {});
                    try ptr_arith_operands.put(a, @intFromEnum(unwrapGrouped(&tree, pr)), {});
                },
                else => {},
            }
        }
    }

    {
        var cni1: u32 = 1;
        while (cni1 < tree.nodes.len) : (cni1 += 1) {
            var cdb_all1: [2]Ast.Node.Index = undefined;
            if (tree.fullContainerDecl(&cdb_all1, @enumFromInt(cni1))) |cd_all1| {
                for (cd_all1.ast.members) |m_all1| {
                    if (tree.fullContainerField(m_all1)) |cf_all1| {
                        if (!cf_all1.ast.tuple_like) {
                            if (cf_all1.ast.type_expr.unwrap()) |fte_all1| {
                                const fnm_a1 = tree.tokenSlice(cf_all1.ast.main_token);
                                const fts_a1 = std.mem.trim(u8, tree.getNodeSource(fte_all1), " \t\r\n");
                                if (root_struct_field_tys1.get(fnm_a1)) |prev_a1| {
                                    if (!c25SameTypeModAliases(prev_a1, fts_a1, &raw_aliases)) try root_struct_field_tys1.put(a, fnm_a1, "");
                                } else {
                                    try root_struct_field_tys1.put(a, fnm_a1, fts_a1);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    const fn_buckets = try buildSortedFnNodeBuckets(a, &tree);
    var raw_eds: std.ArrayListUnmanaged(SpanEdit) = .empty;

    for (fn_buckets) |fbk| {
        var struct_field_tys: std.StringHashMapUnmanaged([]const u8) = .empty;
        {
            var rsit1 = root_struct_field_tys1.iterator();
            while (rsit1.next()) |rse1| try struct_field_tys.put(a, rse1.key_ptr.*, rse1.value_ptr.*);
        }
        var fn_ws_local1: std.StringHashMapUnmanaged([]const u8) = .empty;
        const fn_proto, const body_n = tree.nodeData(fbk.decl).node_and_node;
        var fbuf: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fbuf, fn_proto) orelse continue;
        const cur_ret_ty = if (fp.ast.return_type.unwrap()) |rn| std.mem.trim(u8, tree.getNodeSource(rn), " \t\r\n") else "";

        var ltys: std.StringHashMapUnmanaged([]const u8) = .empty;
        var local_const_set: std.StringHashMapUnmanaged(bool) = .empty;
        var rit = root_var_tys.iterator();
        while (rit.next()) |re| try ltys.put(a, re.key_ptr.*, re.value_ptr.*);

        var pit = fp.iterate(&tree);
        while (pit.next()) |pm| {
            if (pm.name_token) |pnt| {
                if (pm.type_expr) |pte| {
                    try ltys.put(a, tree.tokenSlice(pnt), std.mem.trim(u8, tree.getNodeSource(pte), " \t\r\n"));
                    try local_const_set.put(a, tree.tokenSlice(pnt), true);
                }
            }
        }

        const bf = tree.firstToken(body_n);
        const bl = tree.lastToken(body_n);
        var decl_counts: std.StringHashMapUnmanaged(usize) = .empty;
        for (fbk.nodes.items) |nd| {
            const nf = tree.firstToken(nd);
            if (nf < bf or nf > bl) continue;
            if (tree.fullVarDecl(nd)) |vd| {
                const ntk = vd.ast.mut_token + 1;
                if (tree.tokenTag(ntk) == .identifier) {
                    const vnm = tree.tokenSlice(ntk);
                    const prev_c = decl_counts.get(vnm) orelse 0;
                    try decl_counts.put(a, vnm, prev_c + 1);
                    if (prev_c == 0) {
                        if (vd.ast.type_node.unwrap()) |tn| {
                            const vts_raw = std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n");
                            try ltys.put(a, vnm, vts_raw);
                            try local_const_set.put(a, vnm, tree.tokenTag(vd.ast.mut_token) == .keyword_const);
                            var cdb_ws: [2]Ast.Node.Index = undefined;
                            if (tree.fullContainerDecl(&cdb_ws, unwrapGrouped(&tree, tn))) |cd_ws| {
                                for (cd_ws.ast.members) |m_ws| {
                                    if (tree.fullContainerField(m_ws)) |cf_ws| {
                                        if (!cf_ws.ast.tuple_like) {
                                            if (cf_ws.ast.type_expr.unwrap()) |fte_ws| {
                                                try struct_field_tys.put(a, tree.tokenSlice(cf_ws.ast.main_token), std.mem.trim(u8, tree.getNodeSource(fte_ws), " \t\r\n"));
                                            }
                                        }
                                    }
                                }
                            }
                        } else if (vd.ast.init_node.unwrap()) |in_untyped| {
                            const u_in_ut = unwrapGrouped(&tree, in_untyped);
                            if (tree.nodeTag(u_in_ut) == .identifier) {
                                if (ltys.get(tree.getNodeSource(u_in_ut))) |inh_ty| {
                                    try ltys.put(a, vnm, inh_ty);
                                    try local_const_set.put(a, vnm, tree.tokenTag(vd.ast.mut_token) == .keyword_const);
                                }
                            } else {
                                var bb_z: [2]Ast.Node.Index = undefined;
                                if (tree.fullCall(bb_z[0..1], u_in_ut)) |fc_z| {
                                    if (fc_z.ast.params.len == 1 and std.mem.endsWith(u8, std.mem.trim(u8, tree.getNodeSource(fc_z.ast.fn_expr), " \t\r\n"), ".zeroes")) {
                                        var cdb_z: [2]Ast.Node.Index = undefined;
                                        if (tree.fullContainerDecl(&cdb_z, unwrapGrouped(&tree, fc_z.ast.params[0]))) |cd_z| {
                                            for (cd_z.ast.members) |m_z| {
                                                if (tree.fullContainerField(m_z)) |cf_z| {
                                                    if (!cf_z.ast.tuple_like) {
                                                        if (cf_z.ast.type_expr.unwrap()) |fte_z| {
                                                            try struct_field_tys.put(a, tree.tokenSlice(cf_z.ast.main_token), std.mem.trim(u8, tree.getNodeSource(fte_z), " \t\r\n"));
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    } else {
                        _ = ltys.remove(vnm);
                    }
                }
            }
        }

        const inferExprTy = struct {
            fn get(
                t: *const Ast,
                raw_e: Ast.Node.Index,
                lmap: *const std.StringHashMapUnmanaged([]const u8),
                sfmap: *const std.StringHashMapUnmanaged([]const u8),
                fmap: *const std.StringHashMapUnmanaged([]const u8),
                aliases: *const std.StringHashMapUnmanaged([]const u8),
                depth: usize,
            ) ?[]const u8 {
                if (depth > 6) return null;
                const u = unwrapGrouped(t, raw_e);
                switch (t.nodeTag(u)) {
                    .identifier => return lmap.get(t.getNodeSource(u)),
                    .field_access => {
                        _, const ftok = t.nodeData(u).node_and_token;
                        if (sfmap.get(t.tokenSlice(ftok))) |ft| {
                            if (ft.len > 0) return ft;
                        }
                        return null;
                    },
                    .array_access => {
                        const base_a, _ = t.nodeData(u).node_and_node;
                        const bty_raw = get(t, base_a, lmap, sfmap, fmap, aliases, depth + 1) orelse return null;
                        const bty = c25NormTypeStr(bty_raw, aliases);
                        if (std.mem.startsWith(u8, bty, "[*c]const ")) return std.mem.trim(u8, bty[10..], " \t\r\n");
                        if (std.mem.startsWith(u8, bty, "[*c]")) return std.mem.trim(u8, bty[4..], " \t\r\n");
                        if (std.mem.startsWith(u8, bty, "[]const ")) return std.mem.trim(u8, bty[8..], " \t\r\n");
                        if (std.mem.startsWith(u8, bty, "[]")) return std.mem.trim(u8, bty[2..], " \t\r\n");
                        if (std.mem.startsWith(u8, bty, "[") and std.mem.indexOfScalar(u8, bty, ']') != null) {
                            const rb = std.mem.indexOfScalar(u8, bty, ']').?;
                            return std.mem.trim(u8, bty[rb + 1 ..], " \t\r\n");
                        }
                        if (std.mem.startsWith(u8, bty, "@Vector(")) {
                            if (std.mem.indexOfScalar(u8, bty, ',')) |cm| {
                                if (std.mem.lastIndexOfScalar(u8, bty, ')')) |rp| {
                                    return std.mem.trim(u8, bty[cm + 1 .. rp], " \t\r\n");
                                }
                            }
                        }
                        return null;
                    },
                    .unwrap_optional => {
                        const sub_uo = t.nodeData(u).node_and_token[0];
                        const oty_raw = get(t, sub_uo, lmap, sfmap, fmap, aliases, depth + 1) orelse return null;
                        const oty = c25NormTypeStr(oty_raw, aliases);
                        if (std.mem.startsWith(u8, oty, "?")) return std.mem.trim(u8, oty[1..], " \t\r\n");
                        return null;
                    },
                    .deref => {
                        const sub_d = t.nodeData(u).node;
                        const pty_raw = get(t, sub_d, lmap, sfmap, fmap, aliases, depth + 1) orelse return null;
                        const pty = c25NormTypeStr(pty_raw, aliases);
                        if (std.mem.startsWith(u8, pty, "*const ")) return std.mem.trim(u8, pty[7..], " \t\r\n");
                        if (std.mem.startsWith(u8, pty, "*")) return std.mem.trim(u8, pty[1..], " \t\r\n");
                        if (std.mem.startsWith(u8, pty, "[*c]const ")) return std.mem.trim(u8, pty[10..], " \t\r\n");
                        if (std.mem.startsWith(u8, pty, "[*c]")) return std.mem.trim(u8, pty[4..], " \t\r\n");
                        return null;
                    },
                    .negation => return get(t, t.nodeData(u).node, lmap, sfmap, fmap, aliases, depth + 1),
                    .add, .sub, .mul, .div => {
                        const bl_x, const br_x = t.nodeData(u).node_and_node;
                        const lt = get(t, bl_x, lmap, sfmap, fmap, aliases, depth + 1);
                        if ((t.nodeTag(u) == .add or t.nodeTag(u) == .sub) and lt != null) {
                            const ltn = c25NormTypeStr(lt.?, aliases);
                            if (std.mem.startsWith(u8, ltn, "[*c]") or std.mem.startsWith(u8, ltn, "[*]")) return lt;
                        }
                        const rt = get(t, br_x, lmap, sfmap, fmap, aliases, depth + 1);
                        if (lt != null and rt != null and c25SameTypeModAliases(lt.?, rt.?, aliases)) return lt;
                        if (lt != null and isNonNegLiteral(t, br_x)) return lt;
                        if (rt != null and isNonNegLiteral(t, bl_x)) return rt;
                        return null;
                    },
                    .call, .call_comma, .call_one, .call_one_comma => {
                        var cbuf: [1]Ast.Node.Index = undefined;
                        if (t.fullCall(&cbuf, u)) |fc| {
                            const ufn = unwrapGrouped(t, fc.ast.fn_expr);
                            if (t.nodeTag(ufn) == .identifier) {
                                return fmap.get(t.getNodeSource(ufn));
                            }
                        }
                        return null;
                    },
                    else => {
                        var bb: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(t, &bb, u)) |bc| {
                            if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
                                return std.mem.trim(u8, t.getNodeSource(bc.params[0]), " \t\r\n");
                            }
                            if ((std.mem.eql(u8, bc.name, "@sqrt") or std.mem.eql(u8, bc.name, "@abs") or
                                std.mem.eql(u8, bc.name, "@floor") or std.mem.eql(u8, bc.name, "@ceil") or
                                std.mem.eql(u8, bc.name, "@round") or std.mem.eql(u8, bc.name, "@trunc")) and bc.params.len == 1)
                            {
                                return get(t, bc.params[0], lmap, sfmap, fmap, aliases, depth + 1);
                            }
                        }
                        return null;
                    },
                }
            }
        }.get;

        {
            var lit_ws1 = ltys.iterator();
            while (lit_ws1.next()) |lwe1| {
                var bty1 = std.mem.trim(u8, lwe1.value_ptr.*, " \t\r\n");
                for ([_][]const u8{ "*const ", "*", "[*c]const ", "[*c]" }) |qp1| {
                    if (std.mem.startsWith(u8, bty1, qp1)) {
                        bty1 = std.mem.trim(u8, bty1[qp1.len..], " \t\r\n");
                        break;
                    }
                }
                if (named_ws_fields1.get(bty1)) |pairs1| {
                    for (pairs1) |pr1| {
                        if (fn_ws_local1.get(pr1.k)) |pv1| {
                            if (!c25SameTypeModAliases(pv1, pr1.v, &raw_aliases)) try fn_ws_local1.put(a, pr1.k, "");
                        } else {
                            try fn_ws_local1.put(a, pr1.k, pr1.v);
                        }
                    }
                }
            }
            var fwit1 = fn_ws_local1.iterator();
            while (fwit1.next()) |fwe1| try struct_field_tys.put(a, fwe1.key_ptr.*, fwe1.value_ptr.*);
        }

        // Build per-node known sink type map inside `fbk` (recursing into `if..else` branches!)
        var sink_map: std.AutoHashMapUnmanaged(u32, []const u8) = .empty;
        var direct_sink_map: std.AutoHashMapUnmanaged(u32, []const u8) = .empty;
        const propSink = struct {
            fn put(alloc_p: Allocator, t: *const Ast, smap: *std.AutoHashMapUnmanaged(u32, []const u8), expr_n: Ast.Node.Index, sty: []const u8, depth: usize) !void {
                if (sty.len == 0 or depth > 6) return;
                const u = unwrapGrouped(t, expr_n);
                try smap.put(alloc_p, @intFromEnum(expr_n), sty);
                try smap.put(alloc_p, @intFromEnum(u), sty);
                if (t.fullIf(u)) |fif| {
                    if (fif.ast.else_expr.unwrap()) |el_n| {
                        try put(alloc_p, t, smap, fif.ast.then_expr, sty, depth + 1);
                        try put(alloc_p, t, smap, el_n, sty, depth + 1);
                    }
                }
            }
        }.put;

        for (fbk.nodes.items) |nd| {
            const nf = tree.firstToken(nd);
            if (nf < bf or nf > bl) continue;
            if (tree.fullVarDecl(nd)) |vd| {
                if (vd.ast.type_node.unwrap()) |tn| {
                    if (vd.ast.init_node.unwrap()) |in_n| {
                        const vsty = std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n");
                        try propSink(a, &tree, &sink_map, in_n, vsty, 0);
                        try propSink(a, &tree, &direct_sink_map, in_n, vsty, 0);
                    }
                }
            } else switch (tree.nodeTag(nd)) {
                .assign => {
                    const al, const ar = tree.nodeData(nd).node_and_node;
                    if (inferExprTy(&tree, al, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |lty| {
                        try propSink(a, &tree, &sink_map, ar, lty, 0);
                        try propSink(a, &tree, &direct_sink_map, ar, lty, 0);
                    }
                },
                .assign_add, .assign_sub, .assign_mul, .assign_div => {
                    const al, const ar = tree.nodeData(nd).node_and_node;
                    if (inferExprTy(&tree, al, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |lty| {
                        try propSink(a, &tree, &sink_map, ar, lty, 0);
                    }
                },
                .@"return" => {
                    if (tree.nodeData(nd).opt_node.unwrap()) |rn| {
                        if (cur_ret_ty.len > 0) {
                            try propSink(a, &tree, &sink_map, rn, cur_ret_ty, 0);
                            try propSink(a, &tree, &direct_sink_map, rn, cur_ret_ty, 0);
                        }
                    }
                },
                .call, .call_comma, .call_one, .call_one_comma => {
                    var cbuf: [1]Ast.Node.Index = undefined;
                    if (tree.fullCall(&cbuf, nd)) |fc| {
                        var fn_nm_opt: ?[]const u8 = null;
                        const ufn = unwrapGrouped(&tree, fc.ast.fn_expr);
                        if (tree.nodeTag(ufn) == .identifier) {
                            fn_nm_opt = tree.getNodeSource(ufn);
                        } else if (tree.nodeTag(ufn) == .field_access) {
                            _, const ftok = tree.nodeData(ufn).node_and_token;
                            const m_s = tree.tokenSlice(ftok);
                            if (std.mem.eql(u8, m_s, "free") or std.mem.eql(u8, m_s, "realloc")) fn_nm_opt = m_s;
                        }
                        if (fn_nm_opt) |fnm| {
                            const va_lim = variadic_fns.get(fnm) orelse std.math.maxInt(usize);
                            if (fn_param_tys.get(fnm)) |ptys| {
                                for (fc.ast.params, 0..) |pa, pi| {
                                    if (pi >= ptys.len or pi >= va_lim) break;
                                    if (ptys[pi].len > 0) {
                                        try propSink(a, &tree, &sink_map, pa, ptys[pi], 0);
                                        try propSink(a, &tree, &direct_sink_map, pa, ptys[pi], 0);
                                    }
                                }
                            }
                        }
                    }
                },
                .add, .sub, .mul, .div => {
                    const bl_a, const br_a = tree.nodeData(nd).node_and_node;
                    if (inferExprTy(&tree, bl_a, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |lty_a| {
                        if (std.mem.eql(u8, c25NormTypeStr(lty_a, &raw_aliases), "f32")) {
                            try propSink(a, &tree, &sink_map, br_a, "f32", 0);
                        }
                    }
                    if (inferExprTy(&tree, br_a, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |rty_a| {
                        if (std.mem.eql(u8, c25NormTypeStr(rty_a, &raw_aliases), "f32")) {
                            try propSink(a, &tree, &sink_map, bl_a, "f32", 0);
                        }
                    }
                },
                else => {},
            }
        }

        // Helper for `f32 -> f64 -> f32` arithmetic tree rewrite
        const F32Tree = struct {
            text: []const u8,
            has_f32_anchor: bool,
            atomic: bool,
        };
        const rewriteF64ToF32 = struct {
            fn run(
                alloc_r: Allocator,
                t: *const Ast,
                expr_n: Ast.Node.Index,
                lmap: *const std.StringHashMapUnmanaged([]const u8),
                sfmap: *const std.StringHashMapUnmanaged([]const u8),
                fmap: *const std.StringHashMapUnmanaged([]const u8),
                aliases: *const std.StringHashMapUnmanaged([]const u8),
                inferFn: anytype,
                depth: usize,
            ) !?F32Tree {
                if (depth > 14) return null;
                const u = unwrapGrouped(t, expr_n);
                if (t.nodeTag(u) == .number_literal) {
                    const s = std.mem.trim(u8, t.getNodeSource(u), " \t\r\n");
                    if (!c25IsExactDyadicF32Literal(s)) return null;
                    const out_lit = if (std.mem.indexOfAny(u8, s, ".eEpP") == null)
                        try std.fmt.allocPrint(alloc_r, "{s}.0", .{s})
                    else
                        s;
                    return .{ .text = out_lit, .has_f32_anchor = false, .atomic = true };
                }
                if (t.nodeTag(u) == .negation) {
                    const sub = try run(alloc_r, t, t.nodeData(u).node, lmap, sfmap, fmap, aliases, inferFn, depth + 1) orelse return null;
                    const txt = if (sub.atomic)
                        try std.fmt.allocPrint(alloc_r, "-{s}", .{sub.text})
                    else
                        try std.fmt.allocPrint(alloc_r, "-({s})", .{sub.text});
                    return .{ .text = txt, .has_f32_anchor = sub.has_f32_anchor, .atomic = false };
                }
                switch (t.nodeTag(u)) {
                    .add, .sub, .mul, .div => {
                        const lhs, const rhs = t.nodeData(u).node_and_node;
                        const lt = try run(alloc_r, t, lhs, lmap, sfmap, fmap, aliases, inferFn, depth + 1) orelse return null;
                        const rt = try run(alloc_r, t, rhs, lmap, sfmap, fmap, aliases, inferFn, depth + 1) orelse return null;
                        const op_s = switch (t.nodeTag(u)) {
                            .add => "+",
                            .sub => "-",
                            .mul => "*",
                            .div => "/",
                            else => unreachable,
                        };
                        const ls = if (lt.atomic) lt.text else try std.fmt.allocPrint(alloc_r, "({s})", .{lt.text});
                        const rs = if (rt.atomic) rt.text else try std.fmt.allocPrint(alloc_r, "({s})", .{rt.text});
                        return .{
                            .text = try std.fmt.allocPrint(alloc_r, "{s} {s} {s}", .{ ls, op_s, rs }),
                            .has_f32_anchor = lt.has_f32_anchor or rt.has_f32_anchor,
                            .atomic = false,
                        };
                    },
                    else => {},
                }
                var bb: [2]Ast.Node.Index = undefined;
                if (viewBuiltinCall(t, &bb, u)) |bc| {
                    if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
                        const nty = c25NormTypeStr(t.getNodeSource(bc.params[0]), aliases);
                        if (std.mem.eql(u8, nty, "f64")) {
                            var sub_in = unwrapGrouped(t, bc.params[1]);
                            var bb2: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(t, &bb2, sub_in)) |bc2| {
                                if (std.mem.eql(u8, bc2.name, "@floatCast") and bc2.params.len == 1) {
                                    sub_in = unwrapGrouped(t, bc2.params[0]);
                                }
                            }
                            if (inferFn(t, sub_in, lmap, sfmap, fmap, aliases, 0)) |ity| {
                                if (std.mem.eql(u8, c25NormTypeStr(ity, aliases), "f32")) {
                                    var clean_in = sub_in;
                                    var bb3: [2]Ast.Node.Index = undefined;
                                    if (viewBuiltinCall(t, &bb3, clean_in)) |bc3| {
                                        if (std.mem.eql(u8, bc3.name, "@as") and bc3.params.len == 2 and
                                            std.mem.eql(u8, c25NormTypeStr(t.getNodeSource(bc3.params[0]), aliases), "f32"))
                                        {
                                            if (inferFn(t, bc3.params[1], lmap, sfmap, fmap, aliases, 0)) |ity2| {
                                                if (std.mem.eql(u8, c25NormTypeStr(ity2, aliases), "f32")) {
                                                    clean_in = unwrapGrouped(t, bc3.params[1]);
                                                }
                                            }
                                        }
                                    }
                                    const s_in = std.mem.trim(u8, t.getNodeSource(clean_in), " \t\r\n");
                                    return .{ .text = s_in, .has_f32_anchor = true, .atomic = isAtomicExpr(t, clean_in) };
                                }
                            }
                            return try run(alloc_r, t, sub_in, lmap, sfmap, fmap, aliases, inferFn, depth + 1);
                        } else if (std.mem.eql(u8, nty, "f32")) {
                            const s_f32 = std.mem.trim(u8, t.getNodeSource(u), " \t\r\n");
                            return .{ .text = s_f32, .has_f32_anchor = true, .atomic = true };
                        }
                    } else if (std.mem.eql(u8, bc.name, "@floatCast") and bc.params.len == 1) {
                        const sub_fc = unwrapGrouped(t, bc.params[0]);
                        if (inferFn(t, sub_fc, lmap, sfmap, fmap, aliases, 0)) |ity_fc| {
                            if (std.mem.eql(u8, c25NormTypeStr(ity_fc, aliases), "f32")) {
                                const s_fc = std.mem.trim(u8, t.getNodeSource(sub_fc), " \t\r\n");
                                return .{ .text = s_fc, .has_f32_anchor = true, .atomic = isAtomicExpr(t, sub_fc) };
                            }
                        }
                    }
                }
                if (inferFn(t, u, lmap, sfmap, fmap, aliases, 0)) |ity_d| {
                    if (std.mem.eql(u8, c25NormTypeStr(ity_d, aliases), "f32")) {
                        const s_d = std.mem.trim(u8, t.getNodeSource(u), " \t\r\n");
                        return .{ .text = s_d, .has_f32_anchor = true, .atomic = isAtomicExpr(t, u) };
                    }
                }
                return null;
            }
        }.run;

        for (fbk.nodes.items) |nd| {
            const nf = tree.firstToken(nd);
            if (nf < bf or nf > bl) continue;
            if (tree.nodeTag(nd) == .grouped_expression) continue;
            const n_sp = nodeSpan(&tree, nd);
            const sink_ty_raw = sink_map.get(@intFromEnum(nd)) orelse "";
            const sink_ty = c25NormTypeStr(sink_ty_raw, &raw_aliases);
            const direct_sink_raw = direct_sink_map.get(@intFromEnum(nd)) orelse "";
            const direct_sink_ty = c25NormTypeStr(direct_sink_raw, &raw_aliases);

            // 0. Pointer-null comparison peel: `@as(?*anyopaque, @ptrCast(@alignCast(@constCast(p)))) ==/!= @as(?*anyopaque, null)` -> `p ==/!= null`!
            if (tree.nodeTag(nd) == .equal_equal or tree.nodeTag(nd) == .bang_equal) {
                const nl_c, const nr_c = tree.nodeData(nd).node_and_node;
                const isNullExpr = struct {
                    fn chk(t_n: *const Ast, raw_x: Ast.Node.Index, aliases_n: *const std.StringHashMapUnmanaged([]const u8)) struct { is_null: bool, was_as: bool } {
                        const ux = unwrapGrouped(t_n, raw_x);
                        const sx = std.mem.trim(u8, t_n.getNodeSource(ux), " \t\r\n");
                        if (std.mem.eql(u8, sx, "null")) return .{ .is_null = true, .was_as = false };
                        var bbn: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(t_n, &bbn, ux)) |bcn| {
                            if (std.mem.eql(u8, bcn.name, "@as") and bcn.params.len == 2) {
                                const aty_n = c25NormTypeStr(t_n.getNodeSource(bcn.params[0]), aliases_n);
                                const vin_n = std.mem.trim(u8, t_n.getNodeSource(unwrapGrouped(t_n, bcn.params[1])), " \t\r\n");
                                if ((std.mem.startsWith(u8, aty_n, "[*c]") or std.mem.startsWith(u8, aty_n, "?*")) and std.mem.eql(u8, vin_n, "null")) {
                                    return .{ .is_null = true, .was_as = true };
                                }
                            }
                        }
                        return .{ .is_null = false, .was_as = false };
                    }
                }.chk;
                const ln_info = isNullExpr(&tree, nl_c, &raw_aliases);
                const rn_info = isNullExpr(&tree, nr_c, &raw_aliases);
                if (ln_info.is_null != rn_info.is_null) {
                    const ptr_side = if (rn_info.is_null) nl_c else nr_c;
                    const null_side = if (rn_info.is_null) nr_c else nl_c;
                    const null_was_as = if (rn_info.is_null) rn_info.was_as else ln_info.was_as;
                    var p_cur_n = unwrapGrouped(&tree, ptr_side);
                    var peeled_any = false;
                    var d_pn: usize = 0;
                    while (d_pn < 6) : (d_pn += 1) {
                        var bbpn: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(&tree, &bbpn, p_cur_n)) |bcpn| {
                            if (std.mem.eql(u8, bcpn.name, "@as") and bcpn.params.len == 2) {
                                const aty_p = c25NormTypeStr(tree.getNodeSource(bcpn.params[0]), &raw_aliases);
                                if (std.mem.startsWith(u8, aty_p, "?*") or std.mem.startsWith(u8, aty_p, "[*c]")) {
                                    p_cur_n = unwrapGrouped(&tree, bcpn.params[1]);
                                    peeled_any = true;
                                    continue;
                                }
                            } else if ((std.mem.eql(u8, bcpn.name, "@ptrCast") or std.mem.eql(u8, bcpn.name, "@alignCast") or std.mem.eql(u8, bcpn.name, "@constCast")) and bcpn.params.len == 1) {
                                p_cur_n = unwrapGrouped(&tree, bcpn.params[0]);
                                peeled_any = true;
                                continue;
                            }
                        }
                        break;
                    }
                    const op_eq = if (tree.nodeTag(nd) == .equal_equal) "==" else "!=";
                    if (peeled_any and tree.nodeTag(p_cur_n) != .address_of) {
                        if (inferExprTy(&tree, p_cur_n, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |pty_raw| {
                            const pty_n = c25NormTypeStr(pty_raw, &raw_aliases);
                            if (std.mem.startsWith(u8, pty_n, "[*c]") or std.mem.startsWith(u8, pty_n, "?*")) {
                                const ps_txt = std.mem.trim(u8, tree.getNodeSource(p_cur_n), " \t\r\n");
                                const ps_wrap = if (isAtomicExpr(&tree, p_cur_n)) ps_txt else try std.fmt.allocPrint(a, "({s})", .{ps_txt});
                                const rep_nc = if (rn_info.is_null)
                                    try std.fmt.allocPrint(a, "{s} {s} null", .{ ps_wrap, op_eq })
                                else
                                    try std.fmt.allocPrint(a, "null {s} {s}", .{ op_eq, ps_wrap });
                                try raw_eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = rep_nc });
                                continue;
                            }
                        }
                    }
                    if (null_was_as) {
                        const nside_sp = nodeSpan(&tree, null_side);
                        try raw_eds.append(a, .{ .start = nside_sp.start, .end = nside_sp.end, .replacement = "null" });
                        continue;
                    }
                }
            }

            // 1. Exact `f32` relational comparison peel: `@as(f64, f32_a) <cmp> <exact_f32_or_f32_b>`
            switch (tree.nodeTag(nd)) {
                .equal_equal, .bang_equal, .less_than, .less_or_equal, .greater_than, .greater_or_equal => {
                    const cl, const cr = tree.nodeData(nd).node_and_node;
                    const matchCmpSide = struct {
                        fn m(
                            alloc_c: Allocator,
                            t: *const Ast,
                            side_n: Ast.Node.Index,
                            lmap: *const std.StringHashMapUnmanaged([]const u8),
                            sfmap: *const std.StringHashMapUnmanaged([]const u8),
                            fmap: *const std.StringHashMapUnmanaged([]const u8),
                            aliases: *const std.StringHashMapUnmanaged([]const u8),
                            inferFn: anytype,
                        ) !?struct { txt: []const u8, was_f64_cast: bool, is_f32_typed: bool } {
                            const us = unwrapGrouped(t, side_n);
                            if (t.nodeTag(us) == .number_literal) {
                                const ls = std.mem.trim(u8, t.getNodeSource(us), " \t\r\n");
                                if (c25IsExactDyadicF32Literal(ls)) return .{ .txt = ls, .was_f64_cast = false, .is_f32_typed = false };
                                return null;
                            }
                            if (t.nodeTag(us) == .negation and t.nodeTag(unwrapGrouped(t, t.nodeData(us).node)) == .number_literal) {
                                const ls2 = std.mem.trim(u8, t.getNodeSource(us), " \t\r\n");
                                if (c25IsExactDyadicF32Literal(ls2)) return .{ .txt = ls2, .was_f64_cast = false, .is_f32_typed = false };
                                return null;
                            }
                            var bb_s: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(t, &bb_s, us)) |bc_s| {
                                if (std.mem.eql(u8, bc_s.name, "@as") and bc_s.params.len == 2 and
                                    std.mem.eql(u8, c25NormTypeStr(t.getNodeSource(bc_s.params[0]), aliases), "f64"))
                                {
                                    var in_s = unwrapGrouped(t, bc_s.params[1]);
                                    var bb_s2: [2]Ast.Node.Index = undefined;
                                    if (viewBuiltinCall(t, &bb_s2, in_s)) |bc_s2| {
                                        if (std.mem.eql(u8, bc_s2.name, "@floatCast") and bc_s2.params.len == 1) {
                                            in_s = unwrapGrouped(t, bc_s2.params[0]);
                                        }
                                    }
                                    if (t.nodeTag(in_s) == .number_literal or (t.nodeTag(in_s) == .negation and t.nodeTag(unwrapGrouped(t, t.nodeData(in_s).node)) == .number_literal)) {
                                        const ls3 = std.mem.trim(u8, t.getNodeSource(in_s), " \t\r\n");
                                        if (c25IsExactDyadicF32Literal(ls3)) return .{ .txt = ls3, .was_f64_cast = true, .is_f32_typed = false };
                                    }
                                    if (inferFn(t, in_s, lmap, sfmap, fmap, aliases, 0)) |ity_s| {
                                        if (std.mem.eql(u8, c25NormTypeStr(ity_s, aliases), "f32")) {
                                            const raw_t = std.mem.trim(u8, t.getNodeSource(in_s), " \t\r\n");
                                            const wrapped = if (isAtomicExpr(t, in_s)) raw_t else try std.fmt.allocPrint(alloc_c, "({s})", .{raw_t});
                                            return .{ .txt = wrapped, .was_f64_cast = true, .is_f32_typed = true };
                                        }
                                    }
                                }
                            }
                            return null;
                        }
                    }.m;
                    if (try matchCmpSide(a, &tree, cl, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, inferExprTy)) |ml| {
                        if (try matchCmpSide(a, &tree, cr, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, inferExprTy)) |mr| {
                            if ((ml.was_f64_cast or mr.was_f64_cast) and (ml.is_f32_typed or mr.is_f32_typed)) {
                                const cmp_op = switch (tree.nodeTag(nd)) {
                                    .equal_equal => "==",
                                    .bang_equal => "!=",
                                    .less_than => "<",
                                    .less_or_equal => "<=",
                                    .greater_than => ">",
                                    .greater_or_equal => ">=",
                                    else => unreachable,
                                };
                                try raw_eds.append(a, .{
                                    .start = n_sp.start,
                                    .end = n_sp.end,
                                    .replacement = try std.fmt.allocPrint(a, "{s} {s} {s}", .{ ml.txt, cmp_op, mr.txt }),
                                });
                                continue;
                            }
                        }
                    }
                },
                else => {},
            }

            var bbuf: [2]Ast.Node.Index = undefined;
            const bc = viewBuiltinCall(&tree, &bbuf, nd) orelse continue;

            // 2. `@as(f32, @floatCast(<f64_expr>))` or `@floatCast(<f64_expr>)` in known `f32` sink
            if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2 and
                std.mem.eql(u8, c25NormTypeStr(tree.getNodeSource(bc.params[0]), &raw_aliases), "f32"))
            {
                const u_in = unwrapGrouped(&tree, bc.params[1]);
                var bb2: [2]Ast.Node.Index = undefined;
                if (viewBuiltinCall(&tree, &bb2, u_in)) |bc2| {
                    if (std.mem.eql(u8, bc2.name, "@floatCast") and bc2.params.len == 1) {
                        if (try rewriteF64ToF32(a, &tree, bc2.params[0], &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, inferExprTy, 0)) |ft| {
                            if (ft.has_f32_anchor) {
                                const rep_f = if (std.mem.eql(u8, sink_ty, "f32"))
                                    ft.text
                                else
                                    try std.fmt.allocPrint(a, "@as(f32, {s})", .{ft.text});
                                try raw_eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = rep_f });
                                continue;
                            }
                        }
                    }
                }
            } else if (std.mem.eql(u8, bc.name, "@floatCast") and bc.params.len == 1 and std.mem.eql(u8, sink_ty, "f32")) {
                if (try rewriteF64ToF32(a, &tree, bc.params[0], &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, inferExprTy, 0)) |ft2| {
                    if (ft2.has_f32_anchor) {
                        const rep_f2 = if (ft2.atomic) ft2.text else try std.fmt.allocPrint(a, "({s})", .{ft2.text});
                        try raw_eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = rep_f2 });
                        continue;
                    }
                }
            }

            // 3. Pointer-cast & `&ident` coercion peels (`N05`, `N02`, `N04`)
            if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
                const as_ty_raw = std.mem.trim(u8, tree.getNodeSource(bc.params[0]), " \t\r\n");
                const as_ty = c25NormTypeStr(as_ty_raw, &raw_aliases);
                const u_in = unwrapGrouped(&tree, bc.params[1]);
                const in_src_trim = std.mem.trim(u8, tree.getNodeSource(u_in), " \t\r\n");

                // 3a. `@as([*c]ElemT, @ptrCast(@alignCast(&ident)))` -> `&ident` (or `@as([*c]ElemT, &ident)` if under `+`/`-`)
                var p_cur = u_in;
                var saw_ptrcast = false;
                for (0..3) |_| {
                    var bbp: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(&tree, &bbp, p_cur)) |bcp| {
                        if ((std.mem.eql(u8, bcp.name, "@ptrCast") or std.mem.eql(u8, bcp.name, "@alignCast")) and bcp.params.len == 1) {
                            saw_ptrcast = true;
                            p_cur = unwrapGrouped(&tree, bcp.params[0]);
                            continue;
                        }
                    }
                    break;
                }
                if (saw_ptrcast and tree.nodeTag(p_cur) == .address_of) {
                    const addr_sub = unwrapGrouped(&tree, tree.nodeData(p_cur).node);
                    if (tree.nodeTag(addr_sub) == .identifier) {
                        const id_nm = tree.getNodeSource(addr_sub);
                        const id_is_const = local_const_set.get(id_nm) orelse false;
                        if (ltys.get(id_nm)) |id_ty_raw| {
                            const id_ty = c25NormTypeStr(id_ty_raw, &raw_aliases);
                            const arr_elem: ?[]const u8 = if (std.mem.startsWith(u8, id_ty, "[") and !std.mem.startsWith(u8, id_ty, "[*") and !std.mem.startsWith(u8, id_ty, "[]")) blk_ae: {
                                if (std.mem.indexOfScalar(u8, id_ty, ']')) |rb| {
                                    break :blk_ae std.mem.trim(u8, id_ty[rb + 1 ..], " \t\r\n");
                                }
                                break :blk_ae null;
                            } else id_ty;

                            if (arr_elem) |ae| {
                                const dst_is_const = std.mem.startsWith(u8, as_ty, "[*c]const ") or std.mem.eql(u8, as_ty, "?*const anyopaque");
                                const dst_elem: ?[]const u8 = if (std.mem.startsWith(u8, as_ty, "[*c]const "))
                                    std.mem.trim(u8, as_ty[10..], " \t\r\n")
                                else if (std.mem.startsWith(u8, as_ty, "[*c]"))
                                    std.mem.trim(u8, as_ty[4..], " \t\r\n")
                                else
                                    null;
                                const const_ok = !id_is_const or dst_is_const;
                                const ae_norm1 = c25NormTypeStr(ae, &raw_aliases);
                                const non_ptr_ae1 = ae_norm1.len > 0 and ae_norm1[0] != '[' and ae_norm1[0] != '*' and ae_norm1[0] != '?';
                                const elem_ok = (dst_elem != null and c25SameTypeModAliases(ae, dst_elem.?, &raw_aliases)) or
                                    (non_ptr_ae1 and (std.mem.eql(u8, as_ty, "?*anyopaque") or std.mem.eql(u8, as_ty, "?*const anyopaque")));
                                if (const_ok and elem_ok) {
                                    const in_ptr_arith = ptr_arith_operands.contains(@intFromEnum(nd));
                                    const sink_matches = sink_ty.len > 0 and (c25SameTypeModAliases(sink_ty, as_ty, &raw_aliases) or
                                        std.mem.eql(u8, sink_ty, "?*anyopaque") or std.mem.eql(u8, sink_ty, "?*const anyopaque"));
                                    const repl_a = if (!in_ptr_arith and sink_matches)
                                        try std.fmt.allocPrint(a, "&{s}", .{id_nm})
                                    else
                                        try std.fmt.allocPrint(a, "@as({s}, &{s})", .{ as_ty_raw, id_nm });
                                    try raw_eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = repl_a });
                                    continue;
                                }
                            }
                        }
                    }
                }

                // 3b-0. Peel `@as([*c]T|?*T, null)` -> `null` when direct sink is already optional or `[*c]` pointer!
                if (std.mem.eql(u8, in_src_trim, "null") and direct_sink_ty.len > 0 and
                    (std.mem.startsWith(u8, direct_sink_ty, "[*c]") or std.mem.startsWith(u8, direct_sink_ty, "?*")) and
                    (std.mem.startsWith(u8, as_ty, "[*c]") or std.mem.startsWith(u8, as_ty, "?*")))
                {
                    try raw_eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = "null" });
                    continue;
                }

                // 3b-0f. Peel `@as(f32|f64, @floatFromInt/@floatCast(...))` when `direct_sink_ty` already supplies exact `f32`/`f64`!
                if ((std.mem.eql(u8, as_ty, "f32") or std.mem.eql(u8, as_ty, "f64")) and std.mem.eql(u8, direct_sink_ty, as_ty)) {
                    var bbfi: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(&tree, &bbfi, u_in)) |bcfi| {
                        if ((std.mem.eql(u8, bcfi.name, "@floatFromInt") or std.mem.eql(u8, bcfi.name, "@floatCast")) and bcfi.params.len == 1) {
                            try raw_eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = in_src_trim });
                            continue;
                        }
                    }
                }

                // 3b. Peel outer `@as([*c]T, inner)` when sink already provides exact `[*c]T` / `?*anyopaque`!
                if (!std.mem.eql(u8, in_src_trim, "null") and !std.mem.eql(u8, in_src_trim, "undefined") and
                    direct_sink_ty.len > 0 and c25SameTypeModAliases(direct_sink_ty, as_ty, &raw_aliases) and
                    (std.mem.startsWith(u8, as_ty, "[*c]") or std.mem.startsWith(u8, as_ty, "?*")))
                {
                    var final_inner = in_src_trim;
                    if (c25IsAlign1PtrType(as_ty, &raw_aliases)) {
                        var bbi1: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(&tree, &bbi1, u_in)) |bci1| {
                            if (std.mem.eql(u8, bci1.name, "@ptrCast") and bci1.params.len == 1) {
                                const sub_ac = unwrapGrouped(&tree, bci1.params[0]);
                                var bbi2: [2]Ast.Node.Index = undefined;
                                if (viewBuiltinCall(&tree, &bbi2, sub_ac)) |bci2| {
                                    if (std.mem.eql(u8, bci2.name, "@alignCast") and bci2.params.len == 1) {
                                        final_inner = try std.fmt.allocPrint(a, "@ptrCast({s})", .{std.mem.trim(u8, tree.getNodeSource(bci2.params[0]), " \t\r\n")});
                                    }
                                }
                            }
                        }
                    }
                    const rep_ptr = if (isAtomicExpr(&tree, u_in)) final_inner else try std.fmt.allocPrint(a, "({s})", .{final_inner});
                    try raw_eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = rep_ptr });
                    continue;
                }

                // 3b-2. Even when outer `@as(AsPtrT, ...)` MUST remain (e.g. inside pointer arithmetic `(...) + offset`),
                //       peel no-op `@alignCast` when `AsPtrT` has alignment 1 (`[*c]GLbyte`, `[*c]BYTE`, `[*c]u8`, `?*anyopaque`),
                //       and peel `@ptrCast` too when `AsPtrT` is `?*anyopaque` / `?*const anyopaque` and inner expr is a compatible pointer!
                if (c25IsAlign1PtrType(as_ty, &raw_aliases)) {
                    var bbo1: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(&tree, &bbo1, u_in)) |bco1| {
                        if (std.mem.eql(u8, bco1.name, "@ptrCast") and bco1.params.len == 1) {
                            var sub_o = unwrapGrouped(&tree, bco1.params[0]);
                            var had_ac_o = false;
                            var bbo2: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(&tree, &bbo2, sub_o)) |bco2| {
                                if (std.mem.eql(u8, bco2.name, "@alignCast") and bco2.params.len == 1) {
                                    sub_o = unwrapGrouped(&tree, bco2.params[0]);
                                    had_ac_o = true;
                                }
                            }
                            if (std.mem.eql(u8, as_ty, "?*anyopaque") or std.mem.eql(u8, as_ty, "?*const anyopaque")) {
                                var sub_oc = sub_o;
                                if (std.mem.eql(u8, as_ty, "?*const anyopaque")) {
                                    var bbo3: [2]Ast.Node.Index = undefined;
                                    if (viewBuiltinCall(&tree, &bbo3, sub_oc)) |bco3| {
                                        if (std.mem.eql(u8, bco3.name, "@constCast") and bco3.params.len == 1) {
                                            sub_oc = unwrapGrouped(&tree, bco3.params[0]);
                                        }
                                    }
                                }
                                if (inferExprTy(&tree, sub_oc, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |oty_raw| {
                                    const oty = c25NormTypeStr(oty_raw, &raw_aliases);
                                    const elem_o = if (std.mem.startsWith(u8, oty, "[*c]const "))
                                        c25NormTypeStr(oty[10..], &raw_aliases)
                                    else if (std.mem.startsWith(u8, oty, "[*c]"))
                                        c25NormTypeStr(oty[4..], &raw_aliases)
                                    else
                                        "u8";
                                    const single_lvl_o = elem_o.len > 0 and elem_o[0] != '[' and elem_o[0] != '*' and elem_o[0] != '?';
                                    const is_ptr_o = single_lvl_o and (std.mem.startsWith(u8, oty, "[*c]") or std.mem.startsWith(u8, oty, "?*") or std.mem.startsWith(u8, oty, "*"));
                                    const o_has_const = std.mem.indexOf(u8, oty, "const ") != null;
                                    if (is_ptr_o and (!o_has_const or std.mem.eql(u8, as_ty, "?*const anyopaque"))) {
                                        try raw_eds.append(a, .{
                                            .start = n_sp.start,
                                            .end = n_sp.end,
                                            .replacement = try std.fmt.allocPrint(a, "@as({s}, {s})", .{ as_ty_raw, std.mem.trim(u8, tree.getNodeSource(sub_oc), " \t\r\n") }),
                                        });
                                        continue;
                                    }
                                }
                            }
                            if (had_ac_o) {
                                try raw_eds.append(a, .{
                                    .start = n_sp.start,
                                    .end = n_sp.end,
                                    .replacement = try std.fmt.allocPrint(a, "@as({s}, @ptrCast({s}))", .{ as_ty_raw, std.mem.trim(u8, tree.getNodeSource(sub_o), " \t\r\n") }),
                                });
                                continue;
                            }
                        }
                    }
                }
            }

            // 3c. Bare `@ptrCast(@alignCast(...))` / `@ptrCast(...)`:
            //   - Redundant nested `@ptrCast(@alignCast(@as([*c]T, @ptrCast(@alignCast(p)))))` -> `@ptrCast(@alignCast(p))`
            //   - `&ident` coercion when sink matches `[N]ElemT` / `ElemT` -> `&ident`
            //   - `?*anyopaque` / `?*const anyopaque` sink coercion when `p` is non-const pointer -> `p`
            //   - 1-byte destination `@alignCast` peel -> `@ptrCast(p)`
            if (std.mem.eql(u8, bc.name, "@ptrCast") and bc.params.len == 1) {
                const p0 = unwrapGrouped(&tree, bc.params[0]);
                var has_ac = false;
                var has_cc = false;
                var core_arg = p0;
                var bb_ac: [2]Ast.Node.Index = undefined;
                if (viewBuiltinCall(&tree, &bb_ac, p0)) |bc_ac| {
                    if (std.mem.eql(u8, bc_ac.name, "@alignCast") and bc_ac.params.len == 1) {
                        has_ac = true;
                        core_arg = unwrapGrouped(&tree, bc_ac.params[0]);
                    } else if (std.mem.eql(u8, bc_ac.name, "@constCast") and bc_ac.params.len == 1) {
                        has_cc = true;
                        core_arg = unwrapGrouped(&tree, bc_ac.params[0]);
                    }
                }
                

                // Nested `@ptrCast([@alignCast](@as([*c]..., @ptrCast(...))))`
                var bb_in: [2]Ast.Node.Index = undefined;
                if (viewBuiltinCall(&tree, &bb_in, core_arg)) |bc_in| {
                    if (std.mem.eql(u8, bc_in.name, "@as") and bc_in.params.len == 2) {
                        const mid_ty = std.mem.trim(u8, tree.getNodeSource(bc_in.params[0]), " \t\r\n");
                        if (std.mem.startsWith(u8, mid_ty, "[*") or std.mem.startsWith(u8, mid_ty, "*") or std.mem.startsWith(u8, mid_ty, "?*")) {
                            const mid_in = unwrapGrouped(&tree, bc_in.params[1]);
                            var bb_in2: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(&tree, &bb_in2, mid_in)) |bc_in2| {
                                if (std.mem.eql(u8, bc_in2.name, "@ptrCast") and bc_in2.params.len == 1) {
                                    try raw_eds.append(a, .{
                                        .start = n_sp.start,
                                        .end = n_sp.end,
                                        .replacement = std.mem.trim(u8, tree.getNodeSource(mid_in), " \t\r\n"),
                                    });
                                    continue;
                                }
                            }
                        }
                    }
                }

                // `&lval` in matching `[*c]ElemT` / `*ElemT` / `?*ElemT` / `?*anyopaque` sink!
                if (tree.nodeTag(core_arg) == .address_of and sink_ty.len > 0) {
                    const addr_sub2 = unwrapGrouped(&tree, tree.nodeData(core_arg).node);
                    const sub_src2 = std.mem.trim(u8, tree.getNodeSource(addr_sub2), " \t\r\n");
                    const lval_is_const = blk_lc: {
                        var cur_lv = addr_sub2;
                        var d_lv: usize = 0;
                        while (d_lv < 6) : (d_lv += 1) {
                            switch (tree.nodeTag(cur_lv)) {
                                .identifier => break :blk_lc (local_const_set.get(tree.getNodeSource(cur_lv)) orelse false),
                                .field_access => {
                                    cur_lv = unwrapGrouped(&tree, tree.nodeData(cur_lv).node_and_token[0]);
                                },
                                .array_access => {
                                    const ba_lv = unwrapGrouped(&tree, tree.nodeData(cur_lv).node_and_node[0]);
                                    if (inferExprTy(&tree, ba_lv, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |bty_lv_r| {
                                        const bty_lv = c25NormTypeStr(bty_lv_r, &raw_aliases);
                                        if (std.mem.startsWith(u8, bty_lv, "[*c]") or std.mem.startsWith(u8, bty_lv, "[*]") or std.mem.startsWith(u8, bty_lv, "[]")) {
                                            break :blk_lc (std.mem.indexOf(u8, bty_lv, "const ") != null);
                                        }
                                    }
                                    cur_lv = ba_lv;
                                },
                                .deref => {
                                    const pd_lv = unwrapGrouped(&tree, tree.nodeData(cur_lv).node);
                                    if (inferExprTy(&tree, pd_lv, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |pty_lv_r| {
                                        const pty_lv = c25NormTypeStr(pty_lv_r, &raw_aliases);
                                        break :blk_lc (std.mem.indexOf(u8, pty_lv, "const ") != null);
                                    }
                                    break :blk_lc true;
                                },
                                else => break :blk_lc true,
                            }
                        }
                        break :blk_lc true;
                    };
                    if (inferExprTy(&tree, addr_sub2, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |id_ty_raw2| {
                        {
                            const id_nm2 = sub_src2;
                            const id_const2 = lval_is_const;
                            const id_ty2 = c25NormTypeStr(id_ty_raw2, &raw_aliases);
                            const arr_elem2: ?[]const u8 = if (std.mem.startsWith(u8, id_ty2, "[") and !std.mem.startsWith(u8, id_ty2, "[*") and !std.mem.startsWith(u8, id_ty2, "[]")) blk_ae2: {
                                if (std.mem.indexOfScalar(u8, id_ty2, ']')) |rb2| {
                                    break :blk_ae2 std.mem.trim(u8, id_ty2[rb2 + 1 ..], " \t\r\n");
                                }
                                break :blk_ae2 null;
                            } else id_ty2;

                            if (arr_elem2) |ae2| {
                                const dst_const2 = std.mem.startsWith(u8, sink_ty, "[*c]const ") or std.mem.startsWith(u8, sink_ty, "*const ") or std.mem.startsWith(u8, sink_ty, "?*const ") or std.mem.eql(u8, sink_ty, "?*const anyopaque");
                                const lval_indexes_cptr = blk_lic: {
                                    var cur_ic = addr_sub2;
                                    var d_ic: usize = 0;
                                    while (d_ic < 6) : (d_ic += 1) {
                                        switch (tree.nodeTag(cur_ic)) {
                                            .field_access => cur_ic = unwrapGrouped(&tree, tree.nodeData(cur_ic).node_and_token[0]),
                                            .array_access => {
                                                const ba_ic = unwrapGrouped(&tree, tree.nodeData(cur_ic).node_and_node[0]);
                                                if (inferExprTy(&tree, ba_ic, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |bty_ic_r| {
                                                    const bty_ic = c25NormTypeStr(bty_ic_r, &raw_aliases);
                                                    if (std.mem.startsWith(u8, bty_ic, "[*c]")) break :blk_lic true;
                                                } else break :blk_lic true;
                                                cur_ic = ba_ic;
                                            },
                                            .deref => {
                                                const pd_ic = unwrapGrouped(&tree, tree.nodeData(cur_ic).node);
                                                if (inferExprTy(&tree, pd_ic, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |pty_ic_r| {
                                                    const pty_ic = c25NormTypeStr(pty_ic_r, &raw_aliases);
                                                    if (std.mem.startsWith(u8, pty_ic, "[*c]")) break :blk_lic true;
                                                } else break :blk_lic true;
                                                break :blk_lic false;
                                            },
                                            else => break :blk_lic false,
                                        }
                                    }
                                    break :blk_lic false;
                                };
                                const is_arr_lval2 = (std.mem.startsWith(u8, id_ty2, "[") and !std.mem.startsWith(u8, id_ty2, "[*") and !std.mem.startsWith(u8, id_ty2, "[]")) or lval_indexes_cptr;
                                const dst_elem2: ?[]const u8 = if (std.mem.startsWith(u8, sink_ty, "[*c]const "))
                                    std.mem.trim(u8, sink_ty[10..], " \t\r\n")
                                else if (std.mem.startsWith(u8, sink_ty, "[*c]"))
                                    std.mem.trim(u8, sink_ty[4..], " \t\r\n")
                                else if (!is_arr_lval2 and std.mem.startsWith(u8, sink_ty, "*const "))
                                    std.mem.trim(u8, sink_ty[7..], " \t\r\n")
                                else if (!is_arr_lval2 and std.mem.startsWith(u8, sink_ty, "*"))
                                    std.mem.trim(u8, sink_ty[1..], " \t\r\n")
                                else if (!is_arr_lval2 and std.mem.startsWith(u8, sink_ty, "?*const "))
                                    std.mem.trim(u8, sink_ty[8..], " \t\r\n")
                                else if (!is_arr_lval2 and std.mem.startsWith(u8, sink_ty, "?*"))
                                    std.mem.trim(u8, sink_ty[2..], " \t\r\n")
                                else
                                    null;
                                const const_ok2 = (!id_const2 and !has_cc) or dst_const2;
                                const ae_norm2 = c25NormTypeStr(ae2, &raw_aliases);
                                const non_ptr_ae2 = ae_norm2.len > 0 and ae_norm2[0] != '[' and ae_norm2[0] != '*' and ae_norm2[0] != '?';
                                const elem_ok2 = (dst_elem2 != null and c25SameTypeModAliases(ae2, dst_elem2.?, &raw_aliases)) or
                                    (non_ptr_ae2 and (std.mem.eql(u8, sink_ty, "?*anyopaque") or std.mem.eql(u8, sink_ty, "?*const anyopaque")));
                                if (const_ok2 and elem_ok2 and !ptr_arith_operands.contains(@intFromEnum(nd))) {
                                    try raw_eds.append(a, .{
                                        .start = n_sp.start,
                                        .end = n_sp.end,
                                        .replacement = try std.fmt.allocPrint(a, "&{s}", .{id_nm2}),
                                    });
                                    continue;
                                }
                            }
                        }
                    }
                }

                // `?*anyopaque` / `?*const anyopaque` sink coercion on known pointer `core_arg`
                if (std.mem.eql(u8, sink_ty, "?*anyopaque") or std.mem.eql(u8, sink_ty, "?*const anyopaque")) {
                    if (inferExprTy(&tree, core_arg, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |cty_raw| {
                        const cty = c25NormTypeStr(cty_raw, &raw_aliases);
                        const elem_c = if (std.mem.startsWith(u8, cty, "[*c]const "))
                            c25NormTypeStr(cty[10..], &raw_aliases)
                        else if (std.mem.startsWith(u8, cty, "[*c]"))
                            c25NormTypeStr(cty[4..], &raw_aliases)
                        else
                            "u8";
                        const single_lvl_c = elem_c.len > 0 and elem_c[0] != '[' and elem_c[0] != '*' and elem_c[0] != '?';
                        const is_ptr_c = single_lvl_c and (std.mem.startsWith(u8, cty, "[*c]") or std.mem.startsWith(u8, cty, "*") or std.mem.startsWith(u8, cty, "?*"));
                        const has_const_c = std.mem.indexOf(u8, cty, "const ") != null;
                        const allow_const = std.mem.eql(u8, sink_ty, "?*const anyopaque");
                        if (is_ptr_c and ((!has_const_c and !has_cc) or allow_const)) {
                            const cs = std.mem.trim(u8, tree.getNodeSource(core_arg), " \t\r\n");
                            const rep_c = if (isAtomicExpr(&tree, core_arg)) cs else try std.fmt.allocPrint(a, "({s})", .{cs});
                            try raw_eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = rep_c });
                            continue;
                        }
                    }
                }

                // 1-byte destination `@alignCast` peel (including typedef aliases like `[*c]BYTE`, `[*c]GLbyte`, `[*c]xxh_u8`!)
                if (has_ac and direct_sink_ty.len > 0 and c25IsAlign1PtrType(direct_sink_ty, &raw_aliases))
                {
                    try raw_eds.append(a, .{
                        .start = n_sp.start,
                        .end = n_sp.end,
                        .replacement = try std.fmt.allocPrint(a, "@ptrCast({s})", .{std.mem.trim(u8, tree.getNodeSource(core_arg), " \t\r\n")}),
                    });
                    continue;
                }
            }
        }
    }

    if (raw_eds.items.len == 0) return null;
    std.mem.sort(SpanEdit, raw_eds.items, {}, struct {
        fn less(_: void, lhs: SpanEdit, rhs: SpanEdit) bool {
            if (lhs.start != rhs.start) return lhs.start < rhs.start;
            return lhs.end > rhs.end;
        }
    }.less);
    var disj: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var last_end: usize = 0;
    for (raw_eds.items) |ed| {
        if (ed.start >= last_end and ed.end > ed.start) {
            try disj.append(a, ed);
            last_end = ed.end;
        }
    }
    if (disj.items.len == 0) return null;
    return try renderWithSpanEdits(gpa, src_z, &.{}, disj.items);
}

/// Stage 25B: Guarded C `f32 -> f64 -> f32` promotion sandwich & exact dyadic `f32` comparison peel
/// (`N04`/`N03`) + redundant pointer-cast & `&ident` coercion cleanup (`N05`/`N02`/`N04`) in RAM!
fn c26LowerRemainingFloatAsBuiltinsOnce(gpa: Allocator, src_z: [:0]const u8) !?[:0]u8 {
    if (std.mem.indexOf(u8, src_z, "@floatFromInt(") == null and std.mem.indexOf(u8, src_z, "@floatCast(") == null) return null;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return null;

    var raw_aliases: std.StringHashMapUnmanaged([]const u8) = .empty;
    for (tree.rootDecls()) |rd| {
        if (tree.fullVarDecl(rd)) |vd| {
            const ntk = vd.ast.mut_token + 1;
            if (tree.tokenTag(ntk) == .identifier and tree.tokenTag(vd.ast.mut_token) == .keyword_const and vd.ast.type_node == .none) {
                if (vd.ast.init_node.unwrap()) |in_n| {
                    try raw_aliases.put(a, tree.tokenSlice(ntk), std.mem.trim(u8, tree.getNodeSource(in_n), " \t\r\n"));
                }
            }
        }
    }

    var eds: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var need_ffi = false;
    var need_fc = false;
    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const n: Ast.Node.Index = @enumFromInt(ni);
        var bb: [2]Ast.Node.Index = undefined;
        const bc = viewBuiltinCall(&tree, &bb, n) orelse continue;
        if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
            const raw_t = std.mem.trim(u8, tree.getNodeSource(bc.params[0]), " \t\r\n");
            const norm_t = c25NormTypeStr(raw_t, &raw_aliases);
            if (!std.mem.eql(u8, norm_t, "f32") and !std.mem.eql(u8, norm_t, "f64")) continue;
            const u_in = unwrapGrouped(&tree, bc.params[1]);
            var bb2: [2]Ast.Node.Index = undefined;
            const bc2 = viewBuiltinCall(&tree, &bb2, u_in) orelse continue;
            if (bc2.params.len != 1) continue;
            const arg_s = std.mem.trim(u8, tree.getNodeSource(bc2.params[0]), " \t\r\n");
            const sp = nodeSpan(&tree, n);
            if (std.mem.eql(u8, bc2.name, "@floatFromInt")) {
                need_ffi = true;
                try eds.append(a, .{
                    .start = sp.start,
                    .end = sp.end,
                    .replacement = try std.fmt.allocPrint(a, "c2zFloatFromInt({s}, {s})", .{ raw_t, arg_s }),
                });
            } else if (std.mem.eql(u8, bc2.name, "@floatCast")) {
                need_fc = true;
                try eds.append(a, .{
                    .start = sp.start,
                    .end = sp.end,
                    .replacement = try std.fmt.allocPrint(a, "c2zFloatCast({s}, {s})", .{ raw_t, arg_s }),
                });
            }
        }
    }
    if (eds.items.len == 0) return null;
    std.mem.sort(SpanEdit, eds.items, {}, struct {
        fn less(_: void, lhs: SpanEdit, rhs: SpanEdit) bool {
            if (lhs.start != rhs.start) return lhs.start < rhs.start;
            return lhs.end > rhs.end;
        }
    }.less);
    const disj = try filterDisjointSpanEdits(a, eds.items);
    if (disj.len == 0) return null;
    const body_out = (try renderWithSpanEdits(gpa, src_z, &.{}, disj)) orelse return null;
    defer gpa.free(body_out);

    var hdr: std.ArrayListUnmanaged(u8) = .empty;
    if (need_ffi and std.mem.indexOf(u8, body_out, "fn c2zFloatFromInt(") == null) {
        try hdr.appendSlice(a, "inline fn c2zFloatFromInt(comptime T: type, v: anytype) T {\n    return @floatFromInt(v);\n}\n");
    }
    if (need_fc and std.mem.indexOf(u8, body_out, "fn c2zFloatCast(") == null) {
        try hdr.appendSlice(a, "inline fn c2zFloatCast(comptime T: type, v: anytype) T {\n    return @floatCast(v);\n}\n");
    }
    if (hdr.items.len == 0) return try gpa.dupeSentinel(u8, body_out, 0);
    try hdr.appendSlice(a, body_out);
    return try gpa.dupeSentinel(u8, hdr.items, 0);
}

fn c27PeelByteOffsetPtrSandwichesAndConstFloatsOnce(gpa: Allocator, src_z: [:0]const u8) !?[:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return null;

    var raw_aliases: std.StringHashMapUnmanaged([]const u8) = .empty;
    var root_var_tys: std.StringHashMapUnmanaged([]const u8) = .empty;
    var root_struct_field_tys2: std.StringHashMapUnmanaged([]const u8) = .empty;
    const WsFieldPair2 = struct { k: []const u8, v: []const u8 };
    var named_ws_fields2: std.StringHashMapUnmanaged([]const WsFieldPair2) = .empty;
    var fn_ret_tys: std.StringHashMapUnmanaged([]const u8) = .empty;

    for (tree.rootDecls()) |rd| {
        if (tree.fullVarDecl(rd)) |vd| {
            const ntok = vd.ast.mut_token + 1;
            if (tree.tokenTag(ntok) != .identifier) continue;
            const rnm = tree.tokenSlice(ntok);
            if (vd.ast.type_node.unwrap()) |tn| {
                try root_var_tys.put(a, rnm, std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n"));
            } else if (tree.tokenTag(vd.ast.mut_token) == .keyword_const) {
                if (vd.ast.init_node.unwrap()) |in_n| {
                    var cdb: [2]Ast.Node.Index = undefined;
                    if (tree.fullContainerDecl(&cdb, unwrapGrouped(&tree, in_n))) |cd| {
                        var wfp2: std.ArrayListUnmanaged(WsFieldPair2) = .empty;
                        for (cd.ast.members) |m_n| {
                            if (tree.fullContainerField(m_n)) |cf| {
                                if (!cf.ast.tuple_like) {
                                    if (cf.ast.type_expr.unwrap()) |fte| {
                                        const fnm = tree.tokenSlice(cf.ast.main_token);
                                        const fts = std.mem.trim(u8, tree.getNodeSource(fte), " \t\r\n");
                                        try wfp2.append(a, .{ .k = fnm, .v = fts });
                                        if (root_struct_field_tys2.get(fnm)) |prev_ft| {
                                            if (!c25SameTypeModAliases(prev_ft, fts, &raw_aliases)) try root_struct_field_tys2.put(a, fnm, "");
                                        } else {
                                            try root_struct_field_tys2.put(a, fnm, fts);
                                        }
                                    }
                                }
                            }
                        }
                        if (std.mem.startsWith(u8, rnm, "C2zWs")) try named_ws_fields2.put(a, rnm, try wfp2.toOwnedSlice(a));
                    } else {
                        try raw_aliases.put(a, rnm, std.mem.trim(u8, tree.getNodeSource(in_n), " \t\r\n"));
                    }
                }
            }
        } else if (tree.nodeTag(rd) == .fn_decl) {
            const pnode, _ = tree.nodeData(rd).node_and_node;
            var fb: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&fb, pnode)) |fp| {
                if (fp.name_token) |nt| {
                    if (fp.ast.return_type.unwrap()) |rn| {
                        try fn_ret_tys.put(a, tree.tokenSlice(nt), std.mem.trim(u8, tree.getNodeSource(rn), " \t\r\n"));
                    }
                }
            }
        }
    }

    const isScalarPow2Elem = struct {
        fn ok(raw_ptr_ty: []const u8, aliases: *const std.StringHashMapUnmanaged([]const u8)) bool {
            const pty = c25NormTypeStr(raw_ptr_ty, aliases);
            const elem_r = if (std.mem.startsWith(u8, pty, "[*c]const "))
                std.mem.trim(u8, pty[10..], " \t\r\n")
            else if (std.mem.startsWith(u8, pty, "[*c]"))
                std.mem.trim(u8, pty[4..], " \t\r\n")
            else
                return false;
            const el = c25NormTypeStr(elem_r, aliases);
            return std.mem.eql(u8, el, "u8") or std.mem.eql(u8, el, "i8") or
                std.mem.eql(u8, el, "u16") or std.mem.eql(u8, el, "i16") or
                std.mem.eql(u8, el, "u32") or std.mem.eql(u8, el, "i32") or
                std.mem.eql(u8, el, "u64") or std.mem.eql(u8, el, "i64") or
                std.mem.eql(u8, el, "usize") or std.mem.eql(u8, el, "isize") or
                std.mem.eql(u8, el, "f32") or std.mem.eql(u8, el, "f64") or
                std.mem.eql(u8, el, "c_short") or std.mem.eql(u8, el, "c_ushort") or
                std.mem.eql(u8, el, "c_int") or std.mem.eql(u8, el, "c_uint");
        }
    }.ok;

    const mapFixedCInt27 = struct {
        fn map(s: []const u8) []const u8 {
            if (std.mem.eql(u8, s, "c_short")) return "i16";
            if (std.mem.eql(u8, s, "c_ushort")) return "u16";
            if (std.mem.eql(u8, s, "c_int")) return "i32";
            if (std.mem.eql(u8, s, "c_uint")) return "u32";
            if (std.mem.eql(u8, s, "c_longlong")) return "i64";
            if (std.mem.eql(u8, s, "c_ulonglong")) return "u64";
            return s;
        }
    }.map;

    var eds: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var need_step_add = false;
    var need_step_sub = false;
    var need_trunc_int = false;
    var need_int_from_float = false;

    {
        var cni2: u32 = 1;
        while (cni2 < tree.nodes.len) : (cni2 += 1) {
            var cdb_all2: [2]Ast.Node.Index = undefined;
            if (tree.fullContainerDecl(&cdb_all2, @enumFromInt(cni2))) |cd_all2| {
                for (cd_all2.ast.members) |m_all2| {
                    if (tree.fullContainerField(m_all2)) |cf_all2| {
                        if (!cf_all2.ast.tuple_like) {
                            if (cf_all2.ast.type_expr.unwrap()) |fte_all2| {
                                const fnm_a2 = tree.tokenSlice(cf_all2.ast.main_token);
                                const fts_a2 = std.mem.trim(u8, tree.getNodeSource(fte_all2), " \t\r\n");
                                if (root_struct_field_tys2.get(fnm_a2)) |prev_a2| {
                                    if (!c25SameTypeModAliases(prev_a2, fts_a2, &raw_aliases)) try root_struct_field_tys2.put(a, fnm_a2, "");
                                } else {
                                    try root_struct_field_tys2.put(a, fnm_a2, fts_a2);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    const fn_buckets = try buildSortedFnNodeBuckets(a, &tree);
    for (fn_buckets) |fbk| {
        var struct_field_tys: std.StringHashMapUnmanaged([]const u8) = .empty;
        {
            var rsit2 = root_struct_field_tys2.iterator();
            while (rsit2.next()) |rse2| try struct_field_tys.put(a, rse2.key_ptr.*, rse2.value_ptr.*);
        }
        var fn_ws_local2: std.StringHashMapUnmanaged([]const u8) = .empty;
        const fn_proto, const body_n = tree.nodeData(fbk.decl).node_and_node;
        var fbuf: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fbuf, fn_proto) orelse continue;
        const bf = tree.firstToken(body_n);
        const bl = tree.lastToken(body_n);

        var ltys: std.StringHashMapUnmanaged([]const u8) = .empty;
        var rit = root_var_tys.iterator();
        while (rit.next()) |re| try ltys.put(a, re.key_ptr.*, re.value_ptr.*);
        var pit = fp.iterate(&tree);
        while (pit.next()) |pm| {
            if (pm.name_token) |pnt| {
                if (pm.type_expr) |pte| try ltys.put(a, tree.tokenSlice(pnt), std.mem.trim(u8, tree.getNodeSource(pte), " \t\r\n"));
            }
        }
        for (fbk.nodes.items) |nd| {
            const nf = tree.firstToken(nd);
            if (nf < bf or nf > bl) continue;
            if (tree.fullVarDecl(nd)) |vd| {
                const ntk = vd.ast.mut_token + 1;
                if (tree.tokenTag(ntk) == .identifier) {
                    if (vd.ast.type_node.unwrap()) |tn| {
                        const vts = std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n");
                        try ltys.put(a, tree.tokenSlice(ntk), vts);
                        var cdb_w: [2]Ast.Node.Index = undefined;
                        if (tree.fullContainerDecl(&cdb_w, unwrapGrouped(&tree, tn))) |cd_w| {
                            for (cd_w.ast.members) |m_w| {
                                if (tree.fullContainerField(m_w)) |cf_w| {
                                    if (!cf_w.ast.tuple_like) {
                                        if (cf_w.ast.type_expr.unwrap()) |fte_w| {
                                            try struct_field_tys.put(a, tree.tokenSlice(cf_w.ast.main_token), std.mem.trim(u8, tree.getNodeSource(fte_w), " \t\r\n"));
                                        }
                                    }
                                }
                            }
                        }
                    } else if (vd.ast.init_node.unwrap()) |in_z| {
                        const u_iz = unwrapGrouped(&tree, in_z);
                        var cb_z: [1]Ast.Node.Index = undefined;
                        if (tree.fullCall(&cb_z, u_iz)) |fc_z| {
                            if (fc_z.ast.params.len == 1 and std.mem.endsWith(u8, std.mem.trim(u8, tree.getNodeSource(fc_z.ast.fn_expr), " \t\r\n"), ".zeroes")) {
                                var cdb_z: [2]Ast.Node.Index = undefined;
                                if (tree.fullContainerDecl(&cdb_z, unwrapGrouped(&tree, fc_z.ast.params[0]))) |cd_z| {
                                    for (cd_z.ast.members) |m_z| {
                                        if (tree.fullContainerField(m_z)) |cf_z| {
                                            if (!cf_z.ast.tuple_like) {
                                                if (cf_z.ast.type_expr.unwrap()) |fte_z| {
                                                    try struct_field_tys.put(a, tree.tokenSlice(cf_z.ast.main_token), std.mem.trim(u8, tree.getNodeSource(fte_z), " \t\r\n"));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        {
            var lit_ws2 = ltys.iterator();
            while (lit_ws2.next()) |lwe2| {
                var bty2 = std.mem.trim(u8, lwe2.value_ptr.*, " \t\r\n");
                for ([_][]const u8{ "*const ", "*", "[*c]const ", "[*c]" }) |qp2| {
                    if (std.mem.startsWith(u8, bty2, qp2)) {
                        bty2 = std.mem.trim(u8, bty2[qp2.len..], " \t\r\n");
                        break;
                    }
                }
                if (named_ws_fields2.get(bty2)) |pairs2| {
                    for (pairs2) |pr2| {
                        if (fn_ws_local2.get(pr2.k)) |pv2| {
                            if (!c25SameTypeModAliases(pv2, pr2.v, &raw_aliases)) try fn_ws_local2.put(a, pr2.k, "");
                        } else {
                            try fn_ws_local2.put(a, pr2.k, pr2.v);
                        }
                    }
                }
            }
            var fwit2 = fn_ws_local2.iterator();
            while (fwit2.next()) |fwe2| try struct_field_tys.put(a, fwe2.key_ptr.*, fwe2.value_ptr.*);
        }

        const inferPtrExpr = struct {
            fn get(
                t: *const Ast,
                raw_e: Ast.Node.Index,
                lmap: *const std.StringHashMapUnmanaged([]const u8),
                sfmap: *const std.StringHashMapUnmanaged([]const u8),
                fmap: *const std.StringHashMapUnmanaged([]const u8),
                depth: usize,
            ) ?[]const u8 {
                if (depth > 5) return null;
                const u = unwrapGrouped(t, raw_e);
                switch (t.nodeTag(u)) {
                    .identifier => return lmap.get(t.getNodeSource(u)),
                    .field_access => {
                        _, const ftok = t.nodeData(u).node_and_token;
                        if (sfmap.get(t.tokenSlice(ftok))) |ft| {
                            if (ft.len > 0) return ft;
                        }
                        return null;
                    },
                    .call, .call_comma, .call_one, .call_one_comma => {
                        var cb: [1]Ast.Node.Index = undefined;
                        if (t.fullCall(&cb, u)) |fc| {
                            const ufn = unwrapGrouped(t, fc.ast.fn_expr);
                            if (t.nodeTag(ufn) == .identifier) return fmap.get(t.getNodeSource(ufn));
                        }
                        return null;
                    },
                    else => return null,
                }
            }
        }.get;

        const matchByteStepCore = struct {
            fn match(
                t: *const Ast,
                raw_ptr_cast: Ast.Node.Index,
                want_dst_ty: []const u8,
                lmap: *const std.StringHashMapUnmanaged([]const u8),
                sfmap: *const std.StringHashMapUnmanaged([]const u8),
                fmap: *const std.StringHashMapUnmanaged([]const u8),
                aliases: *const std.StringHashMapUnmanaged([]const u8),
                pow2Fn: anytype,
                inferFn: anytype,
            ) ?struct { base_s: []const u8, off_s: []const u8, is_sub: bool } {
                const upc = unwrapGrouped(t, raw_ptr_cast);
                var bb1: [2]Ast.Node.Index = undefined;
                const bc1 = viewBuiltinCall(t, &bb1, upc) orelse return null;
                if (!std.mem.eql(u8, bc1.name, "@ptrCast") or bc1.params.len != 1) return null;
                const uac = unwrapGrouped(t, bc1.params[0]);
                var bb2: [2]Ast.Node.Index = undefined;
                const bc2 = viewBuiltinCall(t, &bb2, uac) orelse return null;
                if (!std.mem.eql(u8, bc2.name, "@alignCast") or bc2.params.len != 1) return null;
                const uadd = unwrapGrouped(t, bc2.params[0]);
                const is_sub = switch (t.nodeTag(uadd)) {
                    .add => false,
                    .sub => true,
                    else => return null,
                };
                if (!pow2Fn(want_dst_ty, aliases)) return null;
                const al, const ar = t.nodeData(uadd).node_and_node;
                const ual = unwrapGrouped(t, al);
                var bb3: [2]Ast.Node.Index = undefined;
                const bc3 = viewBuiltinCall(t, &bb3, ual) orelse return null;
                if (!std.mem.eql(u8, bc3.name, "@as") or bc3.params.len != 2) return null;
                const byte_ptr_ty = std.mem.trim(u8, t.getNodeSource(bc3.params[0]), " \t\r\n");
                if (!c25IsAlign1PtrType(byte_ptr_ty, aliases)) return null;
                const upc_in = unwrapGrouped(t, bc3.params[1]);
                var bb4: [2]Ast.Node.Index = undefined;
                const bc4 = viewBuiltinCall(t, &bb4, upc_in) orelse return null;
                if (!std.mem.eql(u8, bc4.name, "@ptrCast") or bc4.params.len != 1) return null;
                const base_n = unwrapGrouped(t, bc4.params[0]);
                const base_ty = inferFn(t, base_n, lmap, sfmap, fmap, 0) orelse return null;
                if (!c25SameTypeModAliases(base_ty, want_dst_ty, aliases)) return null;
                return .{
                    .base_s = std.mem.trim(u8, t.getNodeSource(base_n), " \t\r\n"),
                    .off_s = std.mem.trim(u8, t.getNodeSource(unwrapGrouped(t, ar)), " \t\r\n"),
                    .is_sub = is_sub,
                };
            }
        }.match;

        for (fbk.nodes.items) |nd| {
            const nf = tree.firstToken(nd);
            if (nf < bf or nf > bl) continue;
            if (tree.nodeTag(nd) == .grouped_expression) continue;
            const n_sp = nodeSpan(&tree, nd);

            // A0. `(@as(DstPtrT, @ptrCast(@alignCast(@as([*c]Byte, @ptrCast(base)) +/- off)))).*` -> `c2zPtrStepBytes(base, off).*`
            if (tree.nodeTag(nd) == .deref) {
                const d_sub = unwrapGrouped(&tree, tree.nodeData(nd).node);
                var bbd0: [2]Ast.Node.Index = undefined;
                if (viewBuiltinCall(&tree, &bbd0, d_sub)) |bcd0| {
                    if (std.mem.eql(u8, bcd0.name, "@as") and bcd0.params.len == 2) {
                        const d_dst = std.mem.trim(u8, tree.getNodeSource(bcd0.params[0]), " \t\r\n");
                        if (matchByteStepCore(&tree, bcd0.params[1], d_dst, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, isScalarPow2Elem, inferPtrExpr)) |ms0| {
                            need_trunc_int = true;
                            if (ms0.is_sub) {
                                need_step_sub = true;
                                try eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zPtrBackBytes({s}, {s}).*", .{ ms0.base_s, ms0.off_s }) });
                            } else {
                                need_step_add = true;
                                try eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zPtrStepBytes({s}, {s}).*", .{ ms0.base_s, ms0.off_s }) });
                            }
                            continue;
                        }
                    }
                }
            }

            // A. `lhs = @ptrCast(@alignCast(@as([*c]Byte, @ptrCast(base)) +/- off))`
            if (tree.nodeTag(nd) == .assign) {
                const al_n, const ar_n = tree.nodeData(nd).node_and_node;
                if (inferPtrExpr(&tree, al_n, &ltys, &struct_field_tys, &fn_ret_tys, 0)) |lty_p| {
                    if (matchByteStepCore(&tree, ar_n, lty_p, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, isScalarPow2Elem, inferPtrExpr)) |ms| {
                        const ar_sp = nodeSpan(&tree, ar_n);
                        need_trunc_int = true;
                        if (ms.is_sub) {
                            need_step_sub = true;
                            try eds.append(a, .{ .start = ar_sp.start, .end = ar_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zPtrBackBytes({s}, {s})", .{ ms.base_s, ms.off_s }) });
                        } else {
                            need_step_add = true;
                            try eds.append(a, .{ .start = ar_sp.start, .end = ar_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zPtrStepBytes({s}, {s})", .{ ms.base_s, ms.off_s }) });
                        }
                        continue;
                    }
                }
            }

            // B. `const p: DstPtrT = @ptrCast(@alignCast(@as([*c]Byte, @ptrCast(base)) +/- off));`
            if (tree.fullVarDecl(nd)) |vd_bs| {
                if (vd_bs.ast.type_node.unwrap()) |tn_bs| {
                    if (vd_bs.ast.init_node.unwrap()) |in_bs| {
                        const dst_p = std.mem.trim(u8, tree.getNodeSource(tn_bs), " \t\r\n");
                        if (matchByteStepCore(&tree, in_bs, dst_p, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, isScalarPow2Elem, inferPtrExpr)) |ms2| {
                            const in_sp = nodeSpan(&tree, in_bs);
                            need_trunc_int = true;
                            if (ms2.is_sub) {
                                need_step_sub = true;
                                try eds.append(a, .{ .start = in_sp.start, .end = in_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zPtrBackBytes({s}, {s})", .{ ms2.base_s, ms2.off_s }) });
                            } else {
                                need_step_add = true;
                                try eds.append(a, .{ .start = in_sp.start, .end = in_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zPtrStepBytes({s}, {s})", .{ ms2.base_s, ms2.off_s }) });
                            }
                            continue;
                        }
                    }
                }
            }

            // C. `c2zFloatFromInt(FltT, @as(IntT, LIT))` -> `LIT.0` & `c2zFloatCast(f32_alias, @as(f64, FLIT))` -> exact f32 literal!
            switch (tree.nodeTag(nd)) {
                .call, .call_comma, .call_one, .call_one_comma => {
                    var cbf: [1]Ast.Node.Index = undefined;
                    if (tree.fullCall(&cbf, nd)) |fcf| {
                        const fnm_f = std.mem.trim(u8, tree.getNodeSource(unwrapGrouped(&tree, fcf.ast.fn_expr)), " \t\r\n");
                        if (fcf.ast.params.len == 2 and std.mem.eql(u8, fnm_f, "c2zFloatFromInt")) {
                            var cur_fi = unwrapGrouped(&tree, fcf.ast.params[1]);
                            var bbfi: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(&tree, &bbfi, cur_fi)) |bcfi| {
                                if (std.mem.eql(u8, bcfi.name, "@as") and bcfi.params.len == 2) cur_fi = unwrapGrouped(&tree, bcfi.params[1]);
                            }
                            if (tree.nodeTag(cur_fi) == .number_literal) {
                                const ls_fi = std.mem.trim(u8, tree.getNodeSource(cur_fi), " \t\r\n");
                                if (std.fmt.parseInt(i64, ls_fi, 0) catch null) |iv_fi| {
                                    if (iv_fi >= 0 and iv_fi <= 16777216) {
                                        try eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = try std.fmt.allocPrint(a, "{d}.0", .{iv_fi}) });
                                        continue;
                                    }
                                }
                            }
                        } else if (fcf.ast.params.len == 2 and std.mem.eql(u8, fnm_f, "c2zFloatCast")) {
                            const dst_fn = c25NormTypeStr(tree.getNodeSource(fcf.ast.params[0]), &raw_aliases);
                            if (std.mem.eql(u8, dst_fn, "f32")) {
                                const uarg_fc = unwrapGrouped(&tree, fcf.ast.params[1]);
                                var bbfc: [2]Ast.Node.Index = undefined;
                                if (viewBuiltinCall(&tree, &bbfc, uarg_fc)) |bcfc| {
                                    if (std.mem.eql(u8, bcfc.name, "@as") and bcfc.params.len == 2 and
                                        std.mem.eql(u8, c25NormTypeStr(tree.getNodeSource(bcfc.params[0]), &raw_aliases), "f64"))
                                    {
                                        const flit_n = unwrapGrouped(&tree, bcfc.params[1]);
                                        if (tree.nodeTag(flit_n) == .number_literal) {
                                            const fls = std.mem.trim(u8, tree.getNodeSource(flit_n), " \t\r\n");
                                            if (!std.mem.startsWith(u8, fls, "0x") and !std.mem.startsWith(u8, fls, "0X")) {
                                                if (std.fmt.parseFloat(f64, fls) catch null) |dv| {
                                                    const fv: f32 = @floatCast(dv);
                                                    if (std.math.isFinite(fv)) {
                                                        var fstr = try std.fmt.allocPrint(a, "{d}", .{fv});
                                                        if (std.mem.indexOfAny(u8, fstr, ".eE") == null) {
                                                            fstr = try std.fmt.allocPrint(a, "{s}.0", .{fstr});
                                                        }
                                                        const raw_dst_f = std.mem.trim(u8, tree.getNodeSource(fcf.ast.params[0]), " \t\r\n");
                                                        _ = raw_dst_f;
                                                        // Keep typed via c2zFloatVal or bare literal? Bare literal in binary peer with f32 (`xy * 0.57735026`) has 0 casts!
                                                        try eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = fstr });
                                                        continue;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                },
                else => {},
            }

            var bbo: [2]Ast.Node.Index = undefined;
            const bco = viewBuiltinCall(&tree, &bbo, nd) orelse continue;

            // D. `@as(DstPtrT, @ptrCast(@alignCast(@as([*c]Byte, @ptrCast(base)) +/- off)))`
            if (std.mem.eql(u8, bco.name, "@as") and bco.params.len == 2) {
                const dst_ty_r = std.mem.trim(u8, tree.getNodeSource(bco.params[0]), " \t\r\n");
                if (matchByteStepCore(&tree, bco.params[1], dst_ty_r, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, isScalarPow2Elem, inferPtrExpr)) |ms3| {
                    need_trunc_int = true;
                    if (ms3.is_sub) {
                        need_step_sub = true;
                        try eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zPtrBackBytes({s}, {s})", .{ ms3.base_s, ms3.off_s }) });
                    } else {
                        need_step_add = true;
                        try eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zPtrStepBytes({s}, {s})", .{ ms3.base_s, ms3.off_s }) });
                    }
                    continue;
                }

                // E. `@as(IntT, @intFromFloat(x))` -> `c2zIntFromFloat(IntT_norm, x)`
                const norm_it = mapFixedCInt27(c25NormTypeStr(dst_ty_r, &raw_aliases));
                if (std.mem.eql(u8, norm_it, "i8") or std.mem.eql(u8, norm_it, "u8") or
                    std.mem.eql(u8, norm_it, "i16") or std.mem.eql(u8, norm_it, "u16") or
                    std.mem.eql(u8, norm_it, "i32") or std.mem.eql(u8, norm_it, "u32") or
                    std.mem.eql(u8, norm_it, "i64") or std.mem.eql(u8, norm_it, "u64") or
                    std.mem.eql(u8, norm_it, "isize") or std.mem.eql(u8, norm_it, "usize"))
                {
                    const u_if = unwrapGrouped(&tree, bco.params[1]);
                    var bbif: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(&tree, &bbif, u_if)) |bcif| {
                        if (std.mem.eql(u8, bcif.name, "@intFromFloat") and bcif.params.len == 1) {
                            const out_it = mapFixedCInt27(dst_ty_r);
                            need_int_from_float = true;
                            try eds.append(a, .{
                                .start = n_sp.start,
                                .end = n_sp.end,
                                .replacement = try std.fmt.allocPrint(a, "c2zIntFromFloat({s}, {s})", .{ out_it, std.mem.trim(u8, tree.getNodeSource(bcif.params[0]), " \t\r\n") }),
                            });
                            continue;
                        }
                    }
                }
            }

            // F. `@floatCast(@as(f64, FLIT))` -> exact f32 literal when used as RHS of `const x: f32 = ...` or `*= / += / -= / /= / =` on `f32`!
            if (std.mem.eql(u8, bco.name, "@floatCast") and bco.params.len == 1) {
                const u_fc2 = unwrapGrouped(&tree, bco.params[0]);
                var bbfc2: [2]Ast.Node.Index = undefined;
                if (viewBuiltinCall(&tree, &bbfc2, u_fc2)) |bcfc2| {
                    if (std.mem.eql(u8, bcfc2.name, "@as") and bcfc2.params.len == 2 and
                        std.mem.eql(u8, c25NormTypeStr(tree.getNodeSource(bcfc2.params[0]), &raw_aliases), "f64"))
                    {
                        const fl_n2 = unwrapGrouped(&tree, bcfc2.params[1]);
                        if (tree.nodeTag(fl_n2) == .number_literal) {
                            const fls2 = std.mem.trim(u8, tree.getNodeSource(fl_n2), " \t\r\n");
                            if (!std.mem.startsWith(u8, fls2, "0x") and !std.mem.startsWith(u8, fls2, "0X")) {
                                if (std.fmt.parseFloat(f64, fls2) catch null) |dv2| {
                                    const fv2: f32 = @floatCast(dv2);
                                    if (std.math.isFinite(fv2)) {
                                        var fstr2 = try std.fmt.allocPrint(a, "{d}", .{fv2});
                                        if (std.mem.indexOfAny(u8, fstr2, ".eE") == null) {
                                            fstr2 = try std.fmt.allocPrint(a, "{s}.0", .{fstr2});
                                        }
                                        try eds.append(a, .{ .start = n_sp.start, .end = n_sp.end, .replacement = fstr2 });
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    if (eds.items.len == 0) return null;
    std.mem.sort(SpanEdit, eds.items, {}, struct {
        fn less(_: void, lhs: SpanEdit, rhs: SpanEdit) bool {
            if (lhs.start != rhs.start) return lhs.start < rhs.start;
            return lhs.end > rhs.end;
        }
    }.less);
    const disj = try filterDisjointSpanEdits(a, eds.items);
    if (disj.len == 0) return null;
    const body_out = (try renderWithSpanEdits(gpa, src_z, &.{}, disj)) orelse return null;
    defer gpa.free(body_out);

    var hdr: std.ArrayListUnmanaged(u8) = .empty;
    if (need_trunc_int and std.mem.indexOf(u8, body_out, "fn c2zTruncInt(") == null) {
        try hdr.appendSlice(
            a,
            "fn c2zTruncInt(comptime DstT: type, v: anytype) DstT {\n" ++
                "    const dstInfo = @typeInfo(DstT).int;\n" ++
                "    const bits = dstInfo.bits;\n" ++
                "    if (comptime bits == 0) return 0;\n" ++
                "    if (comptime bits >= 128) {\n" ++
                "        return if (@import(\"std\").math.cast(DstT, v)) |c2zP| c2zP else ~(@import(\"std\").math.cast(DstT, ~v) orelse 0);\n" ++
                "    }\n" ++
                "    const rawV = if (comptime @typeInfo(@TypeOf(v)) == .@\"enum\") @intFromEnum(v) else if (comptime @typeInfo(@TypeOf(v)) == .bool) c2zB: { const oneB: u1 = 1; const zeroB: u1 = 0; break :c2zB if (v) oneB else zeroB; } else v;\n" ++
                "    const oneI: i128 = 1;\n" ++
                "    const modV: i128 = oneI << bits;\n" ++
                "    const uval: i128 = if (comptime (@typeInfo(@TypeOf(rawV)) == .comptime_int or @typeInfo(@TypeOf(rawV)).int.signedness == .signed)) c2zS: {\n" ++
                "        const wideS: i128 = rawV;\n" ++
                "        break :c2zS @mod(wideS, modV);\n" ++
                "    } else c2zU: {\n" ++
                "        const oneU: u128 = 1;\n" ++
                "        const maskU: u128 = (oneU << bits) - 1;\n" ++
                "        const wideU: u128 = rawV;\n" ++
                "        break :c2zU @import(\"std\").math.cast(i128, wideU & maskU) orelse 0;\n" ++
                "    };\n" ++
                "    const sval: i128 = if (comptime dstInfo.signedness == .signed)\n" ++
                "        (if (uval >= (oneI << (bits - 1))) uval - modV else uval)\n" ++
                "    else\n" ++
                "        uval;\n" ++
                "    return @import(\"std\").math.cast(DstT, sval) orelse 0;\n" ++
                "}\n",
        );
    }
    if (need_step_add and std.mem.indexOf(u8, body_out, "fn c2zPtrStepBytes(") == null) {
        try hdr.appendSlice(
            a,
            "inline fn c2zPtrStepBytes(base: anytype, byte_off: anytype) @TypeOf(base) {\n" ++
                "    const Elem = @typeInfo(@TypeOf(base)).pointer.child;\n" ++
                "    if (comptime (@typeInfo(@TypeOf(byte_off)) != .comptime_int and @typeInfo(@TypeOf(byte_off)).int.signedness == .signed)) {\n" ++
                "        if (byte_off < 0) { const zOff: @TypeOf(byte_off) = 0; return base - (c2zTruncInt(usize, @subWithOverflow(zOff, byte_off)[0]) / @sizeOf(Elem)); }\n" ++
                "    }\n" ++
                "    return base + (c2zTruncInt(usize, byte_off) / @sizeOf(Elem));\n" ++
                "}\n",
        );
    }
    if (need_step_sub and std.mem.indexOf(u8, body_out, "fn c2zPtrBackBytes(") == null) {
        try hdr.appendSlice(
            a,
            "inline fn c2zPtrBackBytes(base: anytype, byte_off: anytype) @TypeOf(base) {\n" ++
                "    const Elem = @typeInfo(@TypeOf(base)).pointer.child;\n" ++
                "    if (comptime (@typeInfo(@TypeOf(byte_off)) != .comptime_int and @typeInfo(@TypeOf(byte_off)).int.signedness == .signed)) {\n" ++
                "        if (byte_off < 0) { const zOff: @TypeOf(byte_off) = 0; return base + (c2zTruncInt(usize, @subWithOverflow(zOff, byte_off)[0]) / @sizeOf(Elem)); }\n" ++
                "    }\n" ++
                "    return base - (c2zTruncInt(usize, byte_off) / @sizeOf(Elem));\n" ++
                "}\n",
        );
    }
    if (need_int_from_float and std.mem.indexOf(u8, body_out, "fn c2zIntFromFloat(") == null) {
        try hdr.appendSlice(a, "inline fn c2zIntFromFloat(comptime T: type, v: anytype) T {\n    return @intFromFloat(v);\n}\n");
    }
    if (hdr.items.len == 0) return try gpa.dupeSentinel(u8, body_out, 0);
    try hdr.appendSlice(a, body_out);
    return try gpa.dupeSentinel(u8, hdr.items, 0);
}


fn c28FoldSimdPtrCastsAndNarrowWideningOnce(gpa: Allocator, src_z: [:0]const u8) !?[:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return null;

    var raw_aliases: std.StringHashMapUnmanaged([]const u8) = .empty;
    var opaque_types: std.StringHashMapUnmanaged(void) = .empty;
    var root_var_tys: std.StringHashMapUnmanaged([]const u8) = .empty;
    var root_struct_field_tys3: std.StringHashMapUnmanaged([]const u8) = .empty;
    const WsFieldPair3 = struct { k: []const u8, v: []const u8 };
    var named_ws_fields3: std.StringHashMapUnmanaged([]const WsFieldPair3) = .empty;
    var fn_ret_tys: std.StringHashMapUnmanaged([]const u8) = .empty;
    var fn_param_tys: std.StringHashMapUnmanaged([]const []const u8) = .empty;
    var variadic_fns: std.StringHashMapUnmanaged(void) = .empty;
    var const_int_vals: std.StringHashMapUnmanaged(i128) = .empty;

    try opaque_types.put(a, "anyopaque", {});
    try opaque_types.put(a, "FILE", {});
    try opaque_types.put(a, "struct__IO_FILE", {});

    const evalConstInt28 = struct {
        fn eval(t: *const Ast, raw_n: Ast.Node.Index, cvals: *const std.StringHashMapUnmanaged(i128), depth: usize) ?i128 {
            if (depth > 8) return null;
            const u = unwrapGrouped(t, raw_n);
            switch (t.nodeTag(u)) {
                .number_literal => {
                    const s = std.mem.trim(u8, t.getNodeSource(u), " \t\r\n");
                    if (std.mem.indexOfAny(u8, s, ".eEpP") != null and !std.mem.startsWith(u8, s, "0x") and !std.mem.startsWith(u8, s, "0X")) return null;
                    if ((std.mem.startsWith(u8, s, "0x") or std.mem.startsWith(u8, s, "0X")) and std.mem.indexOfAny(u8, s, ".pP") != null) return null;
                    return std.fmt.parseInt(i128, s, 0) catch null;
                },
                .char_literal => {
                    const cs = std.mem.trim(u8, t.getNodeSource(u), " \t\r\n");
                    if (cs.len == 3 and cs[0] == '\'' and cs[2] == '\'' and cs[1] != '\\' and cs[1] <= 0x7f) {
                        return @as(i128, cs[1]);
                    }
                    if (std.mem.eql(u8, cs, "'\\n'")) return 10;
                    if (std.mem.eql(u8, cs, "'\\r'")) return 13;
                    if (std.mem.eql(u8, cs, "'\\t'")) return 9;
                    if (std.mem.eql(u8, cs, "'\\0'")) return 0;
                    if (std.mem.eql(u8, cs, "'\\\\'")) return '\\';
                    if (std.mem.eql(u8, cs, "'\\''")) return '\'';
                    if (std.mem.eql(u8, cs, "'\\\"'")) return '"';
                    return null;
                },
                .identifier => return cvals.get(std.mem.trim(u8, t.getNodeSource(u), " \t\r\n")),
                .negation, .negation_wrap => {
                    const sv = eval(t, t.nodeData(u).node, cvals, depth + 1) orelse return null;
                    return -sv;
                },
                .bit_not => {
                    const sv = eval(t, t.nodeData(u).node, cvals, depth + 1) orelse return null;
                    return ~sv;
                },
                .add, .sub, .mul, .bit_and, .bit_or, .bit_xor, .shl, .shr => {
                    const bl, const br = t.nodeData(u).node_and_node;
                    const lv = eval(t, bl, cvals, depth + 1) orelse return null;
                    const rv = eval(t, br, cvals, depth + 1) orelse return null;
                    return switch (t.nodeTag(u)) {
                        .add => std.math.add(i128, lv, rv) catch null,
                        .sub => std.math.sub(i128, lv, rv) catch null,
                        .mul => std.math.mul(i128, lv, rv) catch null,
                        .bit_and => lv & rv,
                        .bit_or => lv | rv,
                        .bit_xor => lv ^ rv,
                        .shl => if (rv >= 0 and rv <= 62 and lv >= -(1 << 62) and lv <= (1 << 62)) (lv << @intCast(rv)) else null,
                        .shr => if (rv >= 0 and rv <= 62 and lv >= 0) (lv >> @intCast(rv)) else null,
                        else => null,
                    };
                },
                else => {
                    var bb: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(t, &bb, u)) |bc| {
                        if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) return eval(t, bc.params[1], cvals, depth + 1);
                        if (bc.params.len == 1 and (std.mem.eql(u8, bc.name, "@intCast") or std.mem.eql(u8, bc.name, "@truncate") or std.mem.eql(u8, bc.name, "@bitCast"))) {
                            return eval(t, bc.params[0], cvals, depth + 1);
                        }
                    }
                    return null;
                },
            }
        }
    }.eval;

    for (tree.rootDecls()) |rd| {
        if (tree.fullVarDecl(rd)) |vd| {
            const ntok = vd.ast.mut_token + 1;
            if (tree.tokenTag(ntok) != .identifier) continue;
            const rnm = tree.tokenSlice(ntok);
            if (vd.ast.type_node.unwrap()) |tn| {
                try root_var_tys.put(a, rnm, std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n"));
            }
            if (tree.tokenTag(vd.ast.mut_token) == .keyword_const) {
                if (vd.ast.init_node.unwrap()) |in_n| {
                    const u_in = unwrapGrouped(&tree, in_n);
                    var cdb: [2]Ast.Node.Index = undefined;
                    if (tree.fullContainerDecl(&cdb, u_in)) |cd| {
                        if (tree.tokenTag(cd.ast.main_token) == .keyword_opaque) {
                            try opaque_types.put(a, rnm, {});
                        } else {
                            var wfp3: std.ArrayListUnmanaged(WsFieldPair3) = .empty;
                            for (cd.ast.members) |m_n| {
                                if (tree.fullContainerField(m_n)) |cf| {
                                    if (!cf.ast.tuple_like) {
                                        if (cf.ast.type_expr.unwrap()) |fte| {
                                            const fnm = tree.tokenSlice(cf.ast.main_token);
                                            const fts = std.mem.trim(u8, tree.getNodeSource(fte), " \t\r\n");
                                            try wfp3.append(a, .{ .k = fnm, .v = fts });
                                            if (root_struct_field_tys3.get(fnm)) |prev_ft| {
                                                if (!c25SameTypeModAliases(prev_ft, fts, &raw_aliases)) try root_struct_field_tys3.put(a, fnm, "");
                                            } else {
                                                try root_struct_field_tys3.put(a, fnm, fts);
                                            }
                                        }
                                    }
                                }
                            }
                            if (std.mem.startsWith(u8, rnm, "C2zWs")) try named_ws_fields3.put(a, rnm, try wfp3.toOwnedSlice(a));
                        }
                    } else {
                        if (vd.ast.type_node == .none) {
                            const rhs_s = std.mem.trim(u8, tree.getNodeSource(in_n), " \t\r\n");
                            try raw_aliases.put(a, rnm, rhs_s);
                        }
                        if (evalConstInt28(&tree, u_in, &const_int_vals, 0)) |iv| {
                            try const_int_vals.put(a, rnm, iv);
                        }
                    }
                }
            }
        } else {
            const pnode = switch (tree.nodeTag(rd)) {
                .fn_decl => tree.nodeData(rd).node_and_node[0],
                .fn_proto, .fn_proto_simple, .fn_proto_one, .fn_proto_multi => rd,
                else => continue,
            };
            var fb: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&fb, pnode)) |fp| {
                if (fp.name_token) |nt| {
                    const fnm = tree.tokenSlice(nt);
                    if (fp.ast.return_type.unwrap()) |rn| {
                        try fn_ret_tys.put(a, fnm, std.mem.trim(u8, tree.getNodeSource(rn), " \t\r\n"));
                    }
                    var plist: std.ArrayListUnmanaged([]const u8) = .empty;
                    var pit = fp.iterate(&tree);
                    while (pit.next()) |pm| {
                        if (pm.type_expr) |pte| {
                            try plist.append(a, std.mem.trim(u8, tree.getNodeSource(pte), " \t\r\n"));
                        } else {
                            try plist.append(a, "");
                        }
                    }
                    try fn_param_tys.put(a, fnm, try plist.toOwnedSlice(a));
                    var vtk = fp.ast.fn_token;
                    const vlast = tree.lastToken(pnode);
                    while (vtk <= vlast) : (vtk += 1) {
                        if (tree.tokenTag(vtk) == .ellipsis3) {
                            try variadic_fns.put(a, fnm, {});
                            break;
                        }
                    }
                }
            }
        }
    }
    if (!fn_param_tys.contains("memcpy")) try fn_param_tys.put(a, "memcpy", &.{ "?*anyopaque", "?*const anyopaque", "usize" });
    if (!fn_param_tys.contains("memmove")) try fn_param_tys.put(a, "memmove", &.{ "?*anyopaque", "?*const anyopaque", "usize" });
    if (!fn_param_tys.contains("memset")) try fn_param_tys.put(a, "memset", &.{ "?*anyopaque", "i32", "usize" });
    if (!fn_param_tys.contains("free")) try fn_param_tys.put(a, "free", &.{"?*anyopaque"});
    if (!fn_param_tys.contains("realloc")) try fn_param_tys.put(a, "realloc", &.{ "?*anyopaque", "usize" });

    var sw_case_ranges: std.ArrayListUnmanaged(Span) = .empty;
    {
        var ni_sw: u32 = 1;
        while (ni_sw < tree.nodes.len) : (ni_sw += 1) {
            const sn: Ast.Node.Index = @enumFromInt(ni_sw);
            if (tree.fullSwitchCase(sn)) |fsc| {
                for (fsc.ast.values) |vn| {
                    try sw_case_ranges.append(a, nodeSpan(&tree, vn));
                }
            }
        }
    }

    const isOpaqueOrBadElem = struct {
        fn bad(raw_el: []const u8, aliases: *const std.StringHashMapUnmanaged([]const u8), opaques: *const std.StringHashMapUnmanaged(void)) bool {
            var cur_e = std.mem.trim(u8, raw_el, " \t\r\n");
            if (cur_e.len == 0) return true;
            if (std.mem.startsWith(u8, cur_e, "?*") or std.mem.startsWith(u8, cur_e, "*")) {
                return std.mem.indexOf(u8, cur_e, "fn (") != null or std.mem.indexOf(u8, cur_e, "fn(") != null or std.mem.indexOf(u8, cur_e, "callconv") != null or std.mem.indexOf(u8, cur_e, "allowzero") != null or std.mem.indexOf(u8, cur_e, "align(") != null or std.mem.indexOf(u8, cur_e, "volatile") != null or std.mem.indexOf(u8, cur_e, "c_") != null;
            }
            if (std.mem.indexOf(u8, cur_e, "fn (") != null or std.mem.indexOf(u8, cur_e, "fn(") != null or std.mem.indexOf(u8, cur_e, "callconv") != null or std.mem.indexOf(u8, cur_e, "opaque") != null or std.mem.indexOf(u8, cur_e, "allowzero") != null or std.mem.indexOf(u8, cur_e, "align(") != null or std.mem.indexOf(u8, cur_e, "volatile") != null or std.mem.indexOf(u8, cur_e, "c_") != null) {
                return true;
            }
            var d: usize = 0;
            while (d < 6) : (d += 1) {
                if (opaques.contains(cur_e) or std.mem.startsWith(u8, cur_e, "struct__IO_")) return true;
                if (aliases.get(cur_e)) |nx| cur_e = std.mem.trim(u8, nx, " \t\r\n") else break;
            }
            return opaques.contains(cur_e) or std.mem.indexOf(u8, cur_e, "opaque") != null and !std.mem.startsWith(u8, cur_e, "?*");
        }
    }.bad;

    const CPtrParsed = struct { is_const: bool, elem_expr: []const u8 };
    const parseCPtrTarget = struct {
        fn parse(
            alloc_p: Allocator,
            raw_ty: []const u8,
            aliases: *const std.StringHashMapUnmanaged([]const u8),
            opaques: *const std.StringHashMapUnmanaged(void),
            badFn: anytype,
        ) !?CPtrParsed {
            const ts = std.mem.trim(u8, raw_ty, " \t\r\n");
            var is_c = false;
            var rest: []const u8 = "";
            if (std.mem.startsWith(u8, ts, "[*c]const ")) {
                is_c = true;
                rest = std.mem.trim(u8, ts[10..], " \t\r\n");
            } else if (std.mem.startsWith(u8, ts, "[*c]")) {
                rest = std.mem.trim(u8, ts[4..], " \t\r\n");
            } else return null;

            if (std.mem.startsWith(u8, rest, "[*c]const ")) {
                const in_el = std.mem.trim(u8, rest[10..], " \t\r\n");
                if (in_el.len == 0 or in_el[0] == '[' or badFn(in_el, aliases, opaques)) return null;
                return .{ .is_const = is_c, .elem_expr = try std.fmt.allocPrint(alloc_p, "C2zCPtrConst({s})", .{in_el}) };
            } else if (std.mem.startsWith(u8, rest, "[*c]")) {
                const in_el = std.mem.trim(u8, rest[4..], " \t\r\n");
                if (in_el.len == 0 or in_el[0] == '[' or badFn(in_el, aliases, opaques)) return null;
                return .{ .is_const = is_c, .elem_expr = try std.fmt.allocPrint(alloc_p, "C2zCPtr({s})", .{in_el}) };
            }
            if (rest.len == 0 or (rest[0] == '[' and std.mem.startsWith(u8, rest, "[*")) or badFn(rest, aliases, opaques)) return null;
            return .{ .is_const = is_c, .elem_expr = rest };
        }
    }.parse;

    const mapFixedCInt28 = struct {
        fn map(s: []const u8) []const u8 {
            const t = std.mem.trim(u8, s, " \t\r\n");
            if (std.mem.eql(u8, t, "c_short")) return "i16";
            if (std.mem.eql(u8, t, "c_ushort")) return "u16";
            if (std.mem.eql(u8, t, "c_int")) return "i32";
            if (std.mem.eql(u8, t, "c_uint")) return "u32";
            if (std.mem.eql(u8, t, "c_longlong")) return "i64";
            if (std.mem.eql(u8, t, "c_ulonglong")) return "u64";
            return t;
        }
    }.map;

    const isPureLval28 = struct {
        fn ok(t: *const Ast, raw_n: Ast.Node.Index, depth: usize) bool {
            if (depth > 8) return false;
            const u = unwrapGrouped(t, raw_n);
            return switch (t.nodeTag(u)) {
                .identifier => true,
                .field_access => ok(t, t.nodeData(u).node_and_token[0], depth + 1),
                .deref => ok(t, t.nodeData(u).node, depth + 1),
                .unwrap_optional => ok(t, t.nodeData(u).node_and_token[0], depth + 1),
                .array_access => blk_aa: {
                    const ba, const idx_n = t.nodeData(u).node_and_node;
                    const idx_s = t.getNodeSource(idx_n);
                    if (std.mem.indexOf(u8, idx_s, "blk:") != null or std.mem.indexOf(u8, idx_s, "@as(") != null or std.mem.indexOf(u8, idx_s, "@ptrCast") != null) break :blk_aa false;
                    break :blk_aa ok(t, ba, depth + 1);
                },
                else => false,
            };
        }
    }.ok;

    const canPassAnytype28 = struct {
        fn ok(t: *const Ast, raw_n: Ast.Node.Index, depth: usize) bool {
            if (depth > 8) return false;
            const u = unwrapGrouped(t, raw_n);
            const s = std.mem.trim(u8, t.getNodeSource(u), " \t\r\n");
            if (std.mem.eql(u8, s, "null") or std.mem.eql(u8, s, "undefined") or std.mem.startsWith(u8, s, ".{")) return false;
            if (std.mem.indexOf(u8, s, "@intCast") != null or
                std.mem.indexOf(u8, s, "@truncate") != null or
                std.mem.indexOf(u8, s, "@bitCast") != null or
                std.mem.indexOf(u8, s, "@ptrCast") != null or
                std.mem.indexOf(u8, s, "@alignCast") != null or
                std.mem.indexOf(u8, s, "@constCast") != null or
                std.mem.indexOf(u8, s, "@floatCast") != null or
                std.mem.indexOf(u8, s, "@floatFromInt") != null or
                std.mem.indexOf(u8, s, "@intFromFloat") != null or
                std.mem.indexOf(u8, s, "@enumFromInt") != null or
                std.mem.indexOf(u8, s, "@ptrFromInt") != null or
                std.mem.indexOf(u8, s, "@cVaArg") != null or
                std.mem.indexOf(u8, s, "@splat") != null or
                std.mem.indexOf(u8, s, "undefined") != null)
            {
                return false;
            }
            var bb: [2]Ast.Node.Index = undefined;
            if (viewBuiltinCall(t, &bb, u)) |bc| {
                return std.mem.eql(u8, bc.name, "@as") or std.mem.eql(u8, bc.name, "@sizeOf") or std.mem.eql(u8, bc.name, "@alignOf") or std.mem.eql(u8, bc.name, "@intFromEnum") or std.mem.eql(u8, bc.name, "@sqrt") or std.mem.eql(u8, bc.name, "@abs") or std.mem.eql(u8, bc.name, "@floor") or std.mem.eql(u8, bc.name, "@ceil") or std.mem.eql(u8, bc.name, "@round") or std.mem.eql(u8, bc.name, "@trunc");
            }
            if (t.fullIf(u) != null) return false;
            return switch (t.nodeTag(u)) {
                .identifier, .number_literal, .char_literal, .field_access, .array_access, .deref, .unwrap_optional, .call, .call_comma, .call_one, .call_one_comma, .block, .block_semicolon, .block_two, .block_two_semicolon => true,
                .negation, .negation_wrap, .bit_not, .bool_not => ok(t, t.nodeData(u).node, depth + 1),
                .add, .add_wrap, .sub, .sub_wrap, .mul, .mul_wrap, .div, .mod, .bit_and, .bit_or, .bit_xor, .shl, .shr, .equal_equal, .bang_equal, .less_than, .less_or_equal, .greater_than, .greater_or_equal, .bool_and, .bool_or => blk_bin: {
                    const l, const r = t.nodeData(u).node_and_node;
                    break :blk_bin ok(t, l, depth + 1) and ok(t, r, depth + 1);
                },
                else => false,
            };
        }
    }.ok;

    const HelperTag = enum {
        none,
        c2z_to,
        cptr_mut,
        cptr_ro,
        cptr_mut_raw,
        cptr_ro_raw,
        cast_ptr,
        cast_ptr_raw,
        bit_cast,
        ptr_bdiff,
        ptr_ediff,
    };
    const TaggedEdit = struct {
        edit: SpanEdit,
        tag: HelperTag,
    };
    var t_eds: std.ArrayListUnmanaged(TaggedEdit) = .empty;
    var used_c2z_to_force = false;

    const IntBounds = struct { lo: i128, hi: i128 };
    const narrowIntBounds = struct {
        fn get(norm_ty: []const u8) ?IntBounds {
            if (std.mem.eql(u8, norm_ty, "u8")) return .{ .lo = 0, .hi = 255 };
            if (std.mem.eql(u8, norm_ty, "i8")) return .{ .lo = -128, .hi = 127 };
            if (std.mem.eql(u8, norm_ty, "u16")) return .{ .lo = 0, .hi = 65535 };
            if (std.mem.eql(u8, norm_ty, "i16")) return .{ .lo = -32768, .hi = 32767 };
            if (std.mem.eql(u8, norm_ty, "i32")) return .{ .lo = -2147483648, .hi = 2147483647 };
            if (std.mem.eql(u8, norm_ty, "u32")) return .{ .lo = 0, .hi = 4294967295 };
            return null;
        }
    }.get;

    {
        var cni3: u32 = 1;
        while (cni3 < tree.nodes.len) : (cni3 += 1) {
            var cdb_all3: [2]Ast.Node.Index = undefined;
            if (tree.fullContainerDecl(&cdb_all3, @enumFromInt(cni3))) |cd_all3| {
                for (cd_all3.ast.members) |m_all3| {
                    if (tree.fullContainerField(m_all3)) |cf_all3| {
                        if (!cf_all3.ast.tuple_like) {
                            if (cf_all3.ast.type_expr.unwrap()) |fte_all3| {
                                const fnm_a3 = tree.tokenSlice(cf_all3.ast.main_token);
                                const fts_a3 = std.mem.trim(u8, tree.getNodeSource(fte_all3), " \t\r\n");
                                if (root_struct_field_tys3.get(fnm_a3)) |prev_a3| {
                                    if (!c25SameTypeModAliases(prev_a3, fts_a3, &raw_aliases)) try root_struct_field_tys3.put(a, fnm_a3, "");
                                } else {
                                    try root_struct_field_tys3.put(a, fnm_a3, fts_a3);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    const fn_buckets = try buildSortedFnNodeBuckets(a, &tree);
    for (fn_buckets) |fbk| {
        var struct_field_tys: std.StringHashMapUnmanaged([]const u8) = .empty;
        {
            var rsit3 = root_struct_field_tys3.iterator();
            while (rsit3.next()) |rse3| try struct_field_tys.put(a, rse3.key_ptr.*, rse3.value_ptr.*);
        }
        var fn_ws_local3: std.StringHashMapUnmanaged([]const u8) = .empty;
        const fn_proto, const body_n = tree.nodeData(fbk.decl).node_and_node;
        var fbuf: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fbuf, fn_proto) orelse continue;
        const bf = tree.firstToken(body_n);
        const bl = tree.lastToken(body_n);
        const fn_ret_raw: []const u8 = if (fp.ast.return_type.unwrap()) |rn_f| std.mem.trim(u8, tree.getNodeSource(rn_f), " \t\r\n") else "";

        var ltys: std.StringHashMapUnmanaged([]const u8) = .empty;
        var rit = root_var_tys.iterator();
        while (rit.next()) |re| try ltys.put(a, re.key_ptr.*, re.value_ptr.*);
        var pit = fp.iterate(&tree);
        while (pit.next()) |pm| {
            if (pm.name_token) |pnt| {
                if (pm.type_expr) |pte| try ltys.put(a, tree.tokenSlice(pnt), std.mem.trim(u8, tree.getNodeSource(pte), " \t\r\n"));
            }
        }

        var cont_spans: std.ArrayListUnmanaged(Span) = .empty;
        var type_expr_spans: std.ArrayListUnmanaged(Span) = .empty;
        for (fbk.nodes.items) |nd_s| {
            const nf_s = tree.firstToken(nd_s);
            if (nf_s < bf or nf_s > bl) continue;
            var cdb_s: [2]Ast.Node.Index = undefined;
            if (tree.fullContainerDecl(&cdb_s, nd_s) != null) {
                try cont_spans.append(a, nodeSpan(&tree, nd_s));
            }
            if (tree.fullVarDecl(nd_s)) |vd_s| {
                const ntk_s = vd_s.ast.mut_token + 1;
                if (vd_s.ast.type_node.unwrap()) |tn_s| {
                    try type_expr_spans.append(a, nodeSpan(&tree, tn_s));
                    if (tree.tokenTag(ntk_s) == .identifier) {
                        try ltys.put(a, tree.tokenSlice(ntk_s), std.mem.trim(u8, tree.getNodeSource(tn_s), " \t\r\n"));
                    }
                } else if (tree.tokenTag(ntk_s) == .identifier) {
                    if (vd_s.ast.init_node.unwrap()) |in_z| {
                        var cb_z: [1]Ast.Node.Index = undefined;
                        if (tree.fullCall(&cb_z, unwrapGrouped(&tree, in_z))) |fc_z| {
                            if (fc_z.ast.params.len == 1 and std.mem.endsWith(u8, std.mem.trim(u8, tree.getNodeSource(fc_z.ast.fn_expr), " \t\r\n"), ".zeroes")) {
                                try type_expr_spans.append(a, nodeSpan(&tree, fc_z.ast.params[0]));
                                var cdb_z: [2]Ast.Node.Index = undefined;
                                if (tree.fullContainerDecl(&cdb_z, unwrapGrouped(&tree, fc_z.ast.params[0]))) |cd_z| {
                                    for (cd_z.ast.members) |m_z| {
                                        if (tree.fullContainerField(m_z)) |cf_z| {
                                            if (!cf_z.ast.tuple_like) {
                                                if (cf_z.ast.type_expr.unwrap()) |fte_z| {
                                                    try struct_field_tys.put(a, tree.tokenSlice(cf_z.ast.main_token), std.mem.trim(u8, tree.getNodeSource(fte_z), " \t\r\n"));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        {
            var lit_ws3 = ltys.iterator();
            while (lit_ws3.next()) |lwe3| {
                var bty3 = std.mem.trim(u8, lwe3.value_ptr.*, " \t\r\n");
                for ([_][]const u8{ "*const ", "*", "[*c]const ", "[*c]" }) |qp3| {
                    if (std.mem.startsWith(u8, bty3, qp3)) {
                        bty3 = std.mem.trim(u8, bty3[qp3.len..], " \t\r\n");
                        break;
                    }
                }
                if (named_ws_fields3.get(bty3)) |pairs3| {
                    for (pairs3) |pr3| {
                        if (fn_ws_local3.get(pr3.k)) |pv3| {
                            if (!c25SameTypeModAliases(pv3, pr3.v, &raw_aliases)) try fn_ws_local3.put(a, pr3.k, "");
                        } else {
                            try fn_ws_local3.put(a, pr3.k, pr3.v);
                        }
                    }
                }
            }
            var fwit3 = fn_ws_local3.iterator();
            while (fwit3.next()) |fwe3| try struct_field_tys.put(a, fwe3.key_ptr.*, fwe3.value_ptr.*);
        }

        const inferExprTy = struct {
            fn get(
                t: *const Ast,
                raw_e: Ast.Node.Index,
                lmap: *const std.StringHashMapUnmanaged([]const u8),
                sfmap: *const std.StringHashMapUnmanaged([]const u8),
                fmap: *const std.StringHashMapUnmanaged([]const u8),
                aliases: *const std.StringHashMapUnmanaged([]const u8),
                depth: usize,
            ) ?[]const u8 {
                if (depth > 5) return null;
                const u = unwrapGrouped(t, raw_e);
                switch (t.nodeTag(u)) {
                    .identifier => return lmap.get(t.getNodeSource(u)),
                    .string_literal => return "[]const u8",
                    .field_access => {
                        _, const ftok = t.nodeData(u).node_and_token;
                        if (sfmap.get(t.tokenSlice(ftok))) |ft| {
                            if (ft.len > 0) return ft;
                        }
                        return null;
                    },
                    .unwrap_optional => {
                        const sub_t = get(t, t.nodeData(u).node_and_token[0], lmap, sfmap, fmap, aliases, depth + 1) orelse return null;
                        const ns = c25NormTypeStr(sub_t, aliases);
                        if (std.mem.startsWith(u8, ns, "?")) return std.mem.trim(u8, ns[1..], " \t\r\n");
                        return null;
                    },
                    .deref => {
                        const pty_raw = get(t, t.nodeData(u).node, lmap, sfmap, fmap, aliases, depth + 1) orelse return null;
                        const pty = c25NormTypeStr(pty_raw, aliases);
                        const pfxs = [_][]const u8{ "[*c]const ", "[*c]", "*const ", "*" };
                        for (pfxs) |p| {
                            if (std.mem.startsWith(u8, pty, p)) return std.mem.trim(u8, pty[p.len..], " \t\r\n");
                        }
                        return null;
                    },
                    .array_access => {
                        const ba, _ = t.nodeData(u).node_and_node;
                        if (t.nodeTag(unwrapGrouped(t, ba)) == .string_literal) return "u8";
                        const bty_raw = get(t, ba, lmap, sfmap, fmap, aliases, depth + 1) orelse return null;
                        const bty = c25NormTypeStr(bty_raw, aliases);
                        const pfxs = [_][]const u8{ "[*c]const ", "[*c]", "[]const ", "[]" };
                        for (pfxs) |p| {
                            if (std.mem.startsWith(u8, bty, p)) return std.mem.trim(u8, bty[p.len..], " \t\r\n");
                        }
                        if (bty.len > 2 and bty[0] == '[') {
                            if (std.mem.indexOfScalar(u8, bty, ']')) |rb| return std.mem.trim(u8, bty[rb + 1 ..], " \t\r\n");
                        }
                        return null;
                    },
                    .call, .call_comma, .call_one, .call_one_comma => {
                        var cb: [1]Ast.Node.Index = undefined;
                        if (t.fullCall(&cb, u)) |fc| {
                            const ufn = unwrapGrouped(t, fc.ast.fn_expr);
                            if (t.nodeTag(ufn) == .identifier) {
                                const fnm = t.getNodeSource(ufn);
                                if (fc.ast.params.len == 2 and (std.mem.eql(u8, fnm, "c2zTruncInt") or std.mem.eql(u8, fnm, "c2zIntFromFloat") or std.mem.eql(u8, fnm, "c2zFloatFromInt") or std.mem.eql(u8, fnm, "c2zFloatCast"))) {
                                    return std.mem.trim(u8, t.getNodeSource(fc.ast.params[0]), " \t\r\n");
                                }
                                return fmap.get(fnm);
                            }
                        }
                        return null;
                    },
                    else => return null,
                }
            }
        }.get;

        const matchPtrCastPair = struct {
            fn match(t: *const Ast, raw_n: Ast.Node.Index) ?struct { has_align: bool, arg_n: Ast.Node.Index } {
                const u = unwrapGrouped(t, raw_n);
                var bb1: [2]Ast.Node.Index = undefined;
                const bc1 = viewBuiltinCall(t, &bb1, u) orelse return null;
                if (!std.mem.eql(u8, bc1.name, "@ptrCast") or bc1.params.len != 1) return null;
                const sub = unwrapGrouped(t, bc1.params[0]);
                var bb2: [2]Ast.Node.Index = undefined;
                if (viewBuiltinCall(t, &bb2, sub)) |bc2| {
                    if (std.mem.eql(u8, bc2.name, "@alignCast") and bc2.params.len == 1) {
                        return .{ .has_align = true, .arg_n = unwrapGrouped(t, bc2.params[0]) };
                    }
                    if (std.mem.eql(u8, bc2.name, "@constCast")) return null;
                }
                return .{ .has_align = false, .arg_n = sub };
            }
        }.match;

        const matchShuffleVecIdx = struct {
            fn match(t: *const Ast, raw_idx: Ast.Node.Index, cvals: *const std.StringHashMapUnmanaged(i128), evalFn: anytype) ?i32 {
                const u = unwrapGrouped(t, raw_idx);
                switch (t.nodeTag(u)) {
                    .call, .call_comma, .call_one, .call_one_comma => {
                        var cb: [1]Ast.Node.Index = undefined;
                        if (t.fullCall(&cb, u)) |fc| {
                            const fns = std.mem.trim(u8, t.getNodeSource(unwrapGrouped(t, fc.ast.fn_expr)), " \t\r\n");
                            if (fc.ast.params.len == 2 and std.mem.endsWith(u8, fns, ".shuffleVectorIndex")) {
                                const c_val = evalFn(t, fc.ast.params[0], cvals, 0) orelse return null;
                                if (c_val >= 0 and c_val < 4) return @intCast(c_val);
                                if (c_val >= 4 and c_val < 8) return -@as(i32, @intCast(c_val - 3));
                            }
                        }
                    },
                    else => {
                        if (evalFn(t, u, cvals, 0)) |iv| {
                            if (iv >= -4 and iv < 4) return @intCast(iv);
                        }
                    },
                }
                return null;
            }
        }.match;

        const matchPtrSubInts = struct {
            fn match(t: *const Ast, raw_n: Ast.Node.Index) ?struct { a_s: []const u8, b_s: []const u8 } {
                const u = unwrapGrouped(t, raw_n);
                var lhs_n: Ast.Node.Index = .root;
                var rhs_n: Ast.Node.Index = .root;
                switch (t.nodeTag(u)) {
                    .sub_wrap, .sub => {
                        lhs_n, rhs_n = t.nodeData(u).node_and_node;
                    },
                    .call, .call_comma, .call_one, .call_one_comma => {
                        var cb: [1]Ast.Node.Index = undefined;
                        const fc = t.fullCall(&cb, u) orelse return null;
                        const fnm = std.mem.trim(u8, t.getNodeSource(unwrapGrouped(t, fc.ast.fn_expr)), " \t\r\n");
                        if (!std.mem.eql(u8, fnm, "c2zWrapSub") or fc.ast.params.len != 2) return null;
                        lhs_n = fc.ast.params[0];
                        rhs_n = fc.ast.params[1];
                    },
                    else => return null,
                }
                var bba: [2]Ast.Node.Index = undefined;
                const bca = viewBuiltinCall(t, &bba, unwrapGrouped(t, lhs_n)) orelse return null;
                if (!std.mem.eql(u8, bca.name, "@intFromPtr") or bca.params.len != 1) return null;
                var bbb: [2]Ast.Node.Index = undefined;
                const bcb = viewBuiltinCall(t, &bbb, unwrapGrouped(t, rhs_n)) orelse return null;
                if (!std.mem.eql(u8, bcb.name, "@intFromPtr") or bcb.params.len != 1) return null;
                return .{
                    .a_s = std.mem.trim(u8, t.getNodeSource(bca.params[0]), " \t\r\n"),
                    .b_s = std.mem.trim(u8, t.getNodeSource(bcb.params[0]), " \t\r\n"),
                };
            }
        }.match;

        for (fbk.nodes.items) |nd| {
            const nf = tree.firstToken(nd);
            if (nf < bf or nf > bl) continue;
            if (tree.nodeTag(nd) == .grouped_expression) continue;
            const n_sp = nodeSpan(&tree, nd);

            var skip_here = false;
            for (sw_case_ranges.items) |scr| {
                if (n_sp.start < scr.end and n_sp.end > scr.start) {
                    skip_here = true;
                    break;
                }
            }
            if (!skip_here) {
                for (cont_spans.items) |csp| {
                    if (n_sp.start >= csp.start and n_sp.end <= csp.end) {
                        skip_here = true;
                        break;
                    }
                }
            }
            if (!skip_here) {
                for (type_expr_spans.items) |tsp| {
                    if (n_sp.start >= tsp.start and n_sp.end <= tsp.end) {
                        skip_here = true;
                        break;
                    }
                }
            }
            if (skip_here) continue;

            // 1. SIMD `_mm_castsi128_ps(@bitCast(@shuffle(..., @as(__v4si, @bitCast(_mm_castps_si128(V))), ...)))` -> `@shuffle(f32, V, V, [4]i32{...})`
            switch (tree.nodeTag(nd)) {
                .call, .call_comma, .call_one, .call_one_comma => {
                    var cb_m: [1]Ast.Node.Index = undefined;
                    if (tree.fullCall(&cb_m, nd)) |fc_m| {
                        const fn_m = std.mem.trim(u8, tree.getNodeSource(unwrapGrouped(&tree, fc_m.ast.fn_expr)), " \t\r\n");
                        if (fc_m.ast.params.len == 1 and std.mem.eql(u8, fn_m, "_mm_castsi128_ps")) {
                            const u_bc = unwrapGrouped(&tree, fc_m.ast.params[0]);
                            var bb_bc: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(&tree, &bb_bc, u_bc)) |bc_o| {
                                if (std.mem.eql(u8, bc_o.name, "@bitCast") and bc_o.params.len == 1) {
                                    const u_sh = unwrapGrouped(&tree, bc_o.params[0]);
                                    var bb_sh: [2]Ast.Node.Index = undefined;
                                    if (viewBuiltinCall(&tree, &bb_sh, u_sh)) |bc_sh| {
                                        if (std.mem.eql(u8, bc_sh.name, "@shuffle") and bc_sh.params.len == 4) {
                                            const extractCastPsArg = struct {
                                                fn get(t_e: *const Ast, raw_a: Ast.Node.Index) ?[]const u8 {
                                                    const ua = unwrapGrouped(t_e, raw_a);
                                                    var b1: [2]Ast.Node.Index = undefined;
                                                    const c1 = viewBuiltinCall(t_e, &b1, ua) orelse return null;
                                                    if (!std.mem.eql(u8, c1.name, "@as") or c1.params.len != 2) return null;
                                                    var b2: [2]Ast.Node.Index = undefined;
                                                    const c2 = viewBuiltinCall(t_e, &b2, unwrapGrouped(t_e, c1.params[1])) orelse return null;
                                                    if (!std.mem.eql(u8, c2.name, "@bitCast") or c2.params.len != 1) return null;
                                                    const ucall = unwrapGrouped(t_e, c2.params[0]);
                                                    var cb_i: [1]Ast.Node.Index = undefined;
                                                    const fc_i = t_e.fullCall(&cb_i, ucall) orelse return null;
                                                    if (fc_i.ast.params.len != 1 or !std.mem.eql(u8, std.mem.trim(u8, t_e.getNodeSource(unwrapGrouped(t_e, fc_i.ast.fn_expr)), " \t\r\n"), "_mm_castps_si128")) return null;
                                                    return std.mem.trim(u8, t_e.getNodeSource(fc_i.ast.params[0]), " \t\r\n");
                                                }
                                            }.get;
                                            if (extractCastPsArg(&tree, bc_sh.params[1])) |va_s| {
                                                const vb_s = extractCastPsArg(&tree, bc_sh.params[2]) orelse va_s;
                                                var ab_m: [2]Ast.Node.Index = undefined;
                                                if (tree.fullArrayInit(&ab_m, unwrapGrouped(&tree, bc_sh.params[3]))) |ai_m| {
                                                    if (ai_m.ast.elements.len == 4) {
                                                        const m0 = matchShuffleVecIdx(&tree, ai_m.ast.elements[0], &const_int_vals, evalConstInt28);
                                                        const m1 = matchShuffleVecIdx(&tree, ai_m.ast.elements[1], &const_int_vals, evalConstInt28);
                                                        const m2 = matchShuffleVecIdx(&tree, ai_m.ast.elements[2], &const_int_vals, evalConstInt28);
                                                        const m3 = matchShuffleVecIdx(&tree, ai_m.ast.elements[3], &const_int_vals, evalConstInt28);
                                                        if (m0 != null and m1 != null and m2 != null and m3 != null) {
                                                            try t_eds.append(a, .{
                                                                .edit = .{
                                                                    .start = n_sp.start,
                                                                    .end = n_sp.end,
                                                                    .replacement = try std.fmt.allocPrint(a, "@shuffle(f32, {s}, {s}, [4]i32{{ {d}, {d}, {d}, {d} }})", .{ va_s, vb_s, m0.?, m1.?, m2.?, m3.? }),
                                                                },
                                                                .tag = .none,
                                                            });
                                                            continue;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        } else if (!variadic_fns.contains(fn_m)) {
                            // Call arguments with `@ptrCast` / `@alignCast`
                            if (fn_param_tys.get(fn_m)) |ptys| {
                                for (fc_m.ast.params, 0..) |pa_n, pi| {
                                    if (pi >= ptys.len or ptys[pi].len == 0) continue;
                                    if (matchPtrCastPair(&tree, pa_n)) |mp_c| {
                                        const pa_sp = nodeSpan(&tree, pa_n);
                                        const arg_src = std.mem.trim(u8, tree.getNodeSource(mp_c.arg_n), " \t\r\n");
                                        if (std.mem.indexOf(u8, arg_src, "@ptrCast") != null or std.mem.indexOf(u8, arg_src, "@alignCast") != null) continue;
                                        const dst_pt = ptys[pi];
                                        const isSingleLevelPtr = struct {
                                            fn ok(raw_pt: []const u8, als: *const std.StringHashMapUnmanaged([]const u8), mut_req: bool) bool {
                                                const npt = c25NormTypeStr(raw_pt, als);
                                                var child: []const u8 = "";
                                                if (std.mem.startsWith(u8, npt, "[*c]const ")) {
                                                    if (mut_req) return false;
                                                    child = std.mem.trim(u8, npt[10..], " \t\r\n");
                                                } else if (std.mem.startsWith(u8, npt, "[*c]")) {
                                                    child = std.mem.trim(u8, npt[4..], " \t\r\n");
                                                } else if (std.mem.startsWith(u8, npt, "?*const ")) {
                                                    if (mut_req) return false;
                                                    child = std.mem.trim(u8, npt[8..], " \t\r\n");
                                                } else if (std.mem.startsWith(u8, npt, "?*")) {
                                                    child = std.mem.trim(u8, npt[2..], " \t\r\n");
                                                } else if (std.mem.startsWith(u8, npt, "*const ")) {
                                                    if (mut_req) return false;
                                                    child = std.mem.trim(u8, npt[7..], " \t\r\n");
                                                } else if (std.mem.startsWith(u8, npt, "*")) {
                                                    child = std.mem.trim(u8, npt[1..], " \t\r\n");
                                                } else return false;
                                                if (std.mem.startsWith(u8, child, "align(")) {
                                                    if (std.mem.indexOfScalar(u8, child, ')')) |rp| {
                                                        child = std.mem.trim(u8, child[rp + 1 ..], " \t\r\n");
                                                    }
                                                }
                                                if (std.mem.startsWith(u8, child, "const ")) child = std.mem.trim(u8, child[6..], " \t\r\n");
                                                const nchild = c25NormTypeStr(child, als);
                                                if (nchild.len == 0 or std.mem.startsWith(u8, nchild, "[*") or std.mem.startsWith(u8, nchild, "*") or std.mem.startsWith(u8, nchild, "?") or std.mem.indexOf(u8, nchild, "fn (") != null or std.mem.indexOf(u8, nchild, "fn(") != null) return false;
                                                return true;
                                            }
                                        }.ok;
                                        if (std.mem.eql(u8, dst_pt, "?*const anyopaque")) {
                                            if (inferExprTy(&tree, mp_c.arg_n, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |aty_c| {
                                                if (isSingleLevelPtr(aty_c, &raw_aliases, false)) {
                                                    try t_eds.append(a, .{ .edit = .{ .start = pa_sp.start, .end = pa_sp.end, .replacement = arg_src }, .tag = .none });
                                                    continue;
                                                }
                                            }
                                        } else if (std.mem.eql(u8, dst_pt, "?*anyopaque")) {
                                            if (inferExprTy(&tree, mp_c.arg_n, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |aty_p| {
                                                if (isSingleLevelPtr(aty_p, &raw_aliases, true)) {
                                                    try t_eds.append(a, .{ .edit = .{ .start = pa_sp.start, .end = pa_sp.end, .replacement = arg_src }, .tag = .none });
                                                    continue;
                                                }
                                            }
                                        }
                                        if (try parseCPtrTarget(a, dst_pt, &raw_aliases, &opaque_types, isOpaqueOrBadElem)) |cp_t| {
                                            const fn_h: []const u8 = if (cp_t.is_const) (if (mp_c.has_align) "c2zCPtrRo" else "c2zCPtrRoRaw") else (if (mp_c.has_align) "c2zCPtrMut" else "c2zCPtrMutRaw");
                                            const tg_h: HelperTag = if (cp_t.is_const) (if (mp_c.has_align) .cptr_ro else .cptr_ro_raw) else (if (mp_c.has_align) .cptr_mut else .cptr_mut_raw);
                                            try t_eds.append(a, .{
                                                .edit = .{ .start = pa_sp.start, .end = pa_sp.end, .replacement = try std.fmt.allocPrint(a, "{s}({s}, {s})", .{ fn_h, cp_t.elem_expr, arg_src }) },
                                                .tag = tg_h,
                                            });
                                        } else if (std.mem.indexOf(u8, dst_pt, "[*c]") == null and std.mem.indexOf(u8, dst_pt, "c_") == null and (std.mem.startsWith(u8, dst_pt, "*") or std.mem.startsWith(u8, dst_pt, "?*"))) {
                                            const fn_h2: []const u8 = if (mp_c.has_align) "c2zCastPtr" else "c2zCastPtrRaw";
                                            const tg_h2: HelperTag = if (mp_c.has_align) .cast_ptr else .cast_ptr_raw;
                                            try t_eds.append(a, .{
                                                .edit = .{ .start = pa_sp.start, .end = pa_sp.end, .replacement = try std.fmt.allocPrint(a, "{s}({s}, {s})", .{ fn_h2, dst_pt, arg_src }) },
                                                .tag = tg_h2,
                                            });
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // Also check `c2zWrapSub(@intFromPtr(a), @intFromPtr(b))`
                    if (matchPtrSubInts(&tree, nd)) |psub| {
                        try t_eds.append(a, .{
                            .edit = .{ .start = n_sp.start, .end = n_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zPtrByteDiff({s}, {s})", .{ psub.a_s, psub.b_s }) },
                            .tag = .ptr_bdiff,
                        });
                        continue;
                    }
                },
                else => {},
            }

            // 2. Typed `const` / `var` decl with `@ptrCast` or `@bitCast`
            if (tree.fullVarDecl(nd)) |vd_d| {
                if (vd_d.ast.align_node == .none) {
                    const ntk_d = vd_d.ast.mut_token + 1;
                    if (tree.tokenTag(ntk_d) == .identifier and tree.tokenTag(ntk_d + 1) == .colon) {
                        if (vd_d.ast.type_node.unwrap()) |tn_d| {
                            if (vd_d.ast.init_node.unwrap()) |in_d| {
                                const raw_vt = std.mem.trim(u8, tree.getNodeSource(tn_d), " \t\r\n");
                                const is_const_decl = (tree.tokenTag(vd_d.ast.mut_token) == .keyword_const);
                                if (is_const_decl) {
                                    if (matchPtrCastPair(&tree, in_d)) |mp_d| {
                                        const arg_d = std.mem.trim(u8, tree.getNodeSource(mp_d.arg_n), " \t\r\n");
                                        if (std.mem.indexOf(u8, arg_d, "@ptrCast") == null and std.mem.indexOf(u8, arg_d, "@alignCast") == null) {
                                            const vnm_d = tree.tokenSlice(ntk_d);
                                            const decl_end = c25StmtEndWithSemi(&tree, nd);
                                            if (try parseCPtrTarget(a, raw_vt, &raw_aliases, &opaque_types, isOpaqueOrBadElem)) |cp_d| {
                                                const fn_hd: []const u8 = if (cp_d.is_const) (if (mp_d.has_align) "c2zCPtrRo" else "c2zCPtrRoRaw") else (if (mp_d.has_align) "c2zCPtrMut" else "c2zCPtrMutRaw");
                                                const tg_hd: HelperTag = if (cp_d.is_const) (if (mp_d.has_align) .cptr_ro else .cptr_ro_raw) else (if (mp_d.has_align) .cptr_mut else .cptr_mut_raw);
                                                try t_eds.append(a, .{
                                                    .edit = .{
                                                        .start = n_sp.start,
                                                        .end = decl_end,
                                                        .replacement = try std.fmt.allocPrint(a, "const {s} = {s}({s}, {s});", .{ vnm_d, fn_hd, cp_d.elem_expr, arg_d }),
                                                    },
                                                    .tag = tg_hd,
                                                });
                                                continue;
                                            } else if (std.mem.indexOf(u8, raw_vt, "[*c]") == null and std.mem.indexOf(u8, raw_vt, "c_") == null and (std.mem.startsWith(u8, raw_vt, "*") or std.mem.startsWith(u8, raw_vt, "?*"))) {
                                                const fn_hd2: []const u8 = if (mp_d.has_align) "c2zCastPtr" else "c2zCastPtrRaw";
                                                const tg_hd2: HelperTag = if (mp_d.has_align) .cast_ptr else .cast_ptr_raw;
                                                const in_sp = nodeSpan(&tree, in_d);
                                                try t_eds.append(a, .{
                                                    .edit = .{ .start = in_sp.start, .end = in_sp.end, .replacement = try std.fmt.allocPrint(a, "{s}({s}, {s})", .{ fn_hd2, raw_vt, arg_d }) },
                                                    .tag = tg_hd2,
                                                });
                                                continue;
                                            }
                                        }
                                    }
                                }
                                // `const x: T = @bitCast(y);` -> `const x: T = c2zBitCast(T, y);`
                                var bb_vd: [2]Ast.Node.Index = undefined;
                                if (viewBuiltinCall(&tree, &bb_vd, unwrapGrouped(&tree, in_d))) |bc_vd| {
                                    if (std.mem.eql(u8, bc_vd.name, "@bitCast") and bc_vd.params.len == 1 and std.mem.indexOf(u8, raw_vt, "[*c]") == null and std.mem.indexOf(u8, raw_vt, "c_") == null) {
                                        const bc_arg_s = std.mem.trim(u8, tree.getNodeSource(bc_vd.params[0]), " \t\r\n");
                                        if (canPassAnytype28(&tree, bc_vd.params[0], 0)) {
                                            const in_sp_b = nodeSpan(&tree, in_d);
                                            try t_eds.append(a, .{
                                                .edit = .{ .start = in_sp_b.start, .end = in_sp_b.end, .replacement = try std.fmt.allocPrint(a, "c2zBitCast({s}, {s})", .{ raw_vt, bc_arg_s }) },
                                                .tag = .bit_cast,
                                            });
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // 3. Assignment `lhs = @ptrCast(@alignCast(rhs))` / `lhs = @bitCast(rhs)`
            if (tree.nodeTag(nd) == .assign) {
                const al_n, const ar_n = tree.nodeData(nd).node_and_node;
                if (isPureLval28(&tree, al_n, 0)) {
                    const lhs_s = std.mem.trim(u8, tree.getNodeSource(al_n), " \t\r\n");
                    const ar_sp = nodeSpan(&tree, ar_n);
                    if (matchPtrCastPair(&tree, ar_n)) |mp_a| {
                        const arg_a = std.mem.trim(u8, tree.getNodeSource(mp_a.arg_n), " \t\r\n");
                        if (std.mem.indexOf(u8, arg_a, "@ptrCast") == null and std.mem.indexOf(u8, arg_a, "@alignCast") == null) {
                            const fn_ha: []const u8 = if (mp_a.has_align) "c2zCastPtr" else "c2zCastPtrRaw";
                            const tg_ha: HelperTag = if (mp_a.has_align) .cast_ptr else .cast_ptr_raw;
                            try t_eds.append(a, .{
                                .edit = .{ .start = ar_sp.start, .end = ar_sp.end, .replacement = try std.fmt.allocPrint(a, "{s}(@TypeOf({s}), {s})", .{ fn_ha, lhs_s, arg_a }) },
                                .tag = tg_ha,
                            });
                            continue;
                        }
                    }
                    var bb_ab: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(&tree, &bb_ab, unwrapGrouped(&tree, ar_n))) |bc_ab| {
                        if (std.mem.eql(u8, bc_ab.name, "@bitCast") and bc_ab.params.len == 1) {
                            const bc_in = unwrapGrouped(&tree, bc_ab.params[0]);
                            var bb_in2: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(&tree, &bb_in2, bc_in)) |bc_in2| {
                                if (std.mem.eql(u8, bc_in2.name, "@as") and bc_in2.params.len == 2 and canPassAnytype28(&tree, bc_in2.params[1], 0)) {
                                    const mid_t = mapFixedCInt28(tree.getNodeSource(bc_in2.params[0]));
                                    const mid_norm = c25NormTypeStr(mid_t, &raw_aliases);
                                    const mid_ok = std.mem.indexOf(u8, mid_t, "c_") == null and std.mem.indexOf(u8, mid_t, "[*c]") == null and
                                        (std.mem.eql(u8, mid_norm, "i8") or std.mem.eql(u8, mid_norm, "u8") or
                                        std.mem.eql(u8, mid_norm, "i16") or std.mem.eql(u8, mid_norm, "u16") or
                                        std.mem.eql(u8, mid_norm, "i32") or std.mem.eql(u8, mid_norm, "u32") or
                                        std.mem.eql(u8, mid_norm, "i64") or std.mem.eql(u8, mid_norm, "u64") or
                                        std.mem.eql(u8, mid_norm, "isize") or std.mem.eql(u8, mid_norm, "usize") or
                                        std.mem.eql(u8, mid_norm, "f32") or std.mem.eql(u8, mid_norm, "f64"));
                                    if (mid_ok) {
                                        used_c2z_to_force = true;
                                        try t_eds.append(a, .{
                                            .edit = .{ .start = ar_sp.start, .end = ar_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zBitCast(@TypeOf({s}), c2zTo({s}, {s}))", .{ lhs_s, mid_t, std.mem.trim(u8, tree.getNodeSource(bc_in2.params[1]), " \t\r\n") }) },
                                            .tag = .bit_cast,
                                        });
                                        continue;
                                    }
                                }
                            }
                            if (canPassAnytype28(&tree, bc_in, 0) and tree.nodeTag(bc_in) != .number_literal and tree.nodeTag(bc_in) != .negation) {
                                try t_eds.append(a, .{
                                    .edit = .{ .start = ar_sp.start, .end = ar_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zBitCast(@TypeOf({s}), {s})", .{ lhs_s, std.mem.trim(u8, tree.getNodeSource(bc_in), " \t\r\n") }) },
                                    .tag = .bit_cast,
                                });
                                continue;
                            }
                        }
                    }
                }
            }

            // 4. `return @bitCast(x);` / `return @ptrCast(@alignCast(x));`
            if (tree.nodeTag(nd) == .@"return") {
                if (tree.nodeData(nd).opt_node.unwrap()) |rv_n| {
                    if (fn_ret_raw.len > 0 and std.mem.indexOf(u8, fn_ret_raw, "[*c]") == null and std.mem.indexOf(u8, fn_ret_raw, "c_") == null) {
                        const rv_sp = nodeSpan(&tree, rv_n);
                        var bb_rb: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(&tree, &bb_rb, unwrapGrouped(&tree, rv_n))) |bc_rb| {
                            if (std.mem.eql(u8, bc_rb.name, "@bitCast") and bc_rb.params.len == 1) {
                                const rb_in = unwrapGrouped(&tree, bc_rb.params[0]);
                                // Also fold `@bitCast(@as(VecT, [4]T{...}))` -> `c2zBitCast(fn_ret_raw, VecT{...})`
                                var bb_va: [2]Ast.Node.Index = undefined;
                                if (viewBuiltinCall(&tree, &bb_va, rb_in)) |bc_va| {
                                    if (std.mem.eql(u8, bc_va.name, "@as") and bc_va.params.len == 2) {
                                        const vt_s = std.mem.trim(u8, tree.getNodeSource(bc_va.params[0]), " \t\r\n");
                                        var ab_v: [2]Ast.Node.Index = undefined;
                                        if (tree.fullArrayInit(&ab_v, unwrapGrouped(&tree, bc_va.params[1]))) |ai_v| {
                                            if (std.mem.startsWith(u8, c25NormTypeStr(vt_s, &raw_aliases), "@Vector(")) {
                                                var el_strs: std.ArrayListUnmanaged([]const u8) = .empty;
                                                for (ai_v.ast.elements) |ve_n| try el_strs.append(a, std.mem.trim(u8, tree.getNodeSource(ve_n), " \t\r\n"));
                                                const vj = try std.mem.join(a, ", ", el_strs.items);
                                                try t_eds.append(a, .{
                                                    .edit = .{ .start = rv_sp.start, .end = rv_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zBitCast({s}, {s}{{ {s} }})", .{ fn_ret_raw, vt_s, vj }) },
                                                    .tag = .bit_cast,
                                                });
                                                continue;
                                            }
                                        }
                                    }
                                }
                                if (canPassAnytype28(&tree, rb_in, 0) and tree.nodeTag(rb_in) != .number_literal) {
                                    try t_eds.append(a, .{
                                        .edit = .{ .start = rv_sp.start, .end = rv_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zBitCast({s}, {s})", .{ fn_ret_raw, std.mem.trim(u8, tree.getNodeSource(rb_in), " \t\r\n") }) },
                                        .tag = .bit_cast,
                                    });
                                    continue;
                                }
                            }
                        }
                    } else if (try parseCPtrTarget(a, fn_ret_raw, &raw_aliases, &opaque_types, isOpaqueOrBadElem)) |cp_r| {
                        if (matchPtrCastPair(&tree, rv_n)) |mp_r| {
                            const arg_r = std.mem.trim(u8, tree.getNodeSource(mp_r.arg_n), " \t\r\n");
                            if (std.mem.indexOf(u8, arg_r, "@ptrCast") == null and std.mem.indexOf(u8, arg_r, "@alignCast") == null) {
                                const rv_sp2 = nodeSpan(&tree, rv_n);
                                const fn_hr: []const u8 = if (cp_r.is_const) (if (mp_r.has_align) "c2zCPtrRo" else "c2zCPtrRoRaw") else (if (mp_r.has_align) "c2zCPtrMut" else "c2zCPtrMutRaw");
                                const tg_hr: HelperTag = if (cp_r.is_const) (if (mp_r.has_align) .cptr_ro else .cptr_ro_raw) else (if (mp_r.has_align) .cptr_mut else .cptr_mut_raw);
                                try t_eds.append(a, .{
                                    .edit = .{ .start = rv_sp2.start, .end = rv_sp2.end, .replacement = try std.fmt.allocPrint(a, "{s}({s}, {s})", .{ fn_hr, cp_r.elem_expr, arg_r }) },
                                    .tag = tg_hr,
                                });
                                continue;
                            }
                        }
                    }
                }
            }

            // 5. Comparisons of widened narrow integers: `@as(i32, x) OP LIT` / `@as(i32, x) OP @as(i32, y)` / `@as(i32, 0) != 0`
            switch (tree.nodeTag(nd)) {
                .equal_equal, .bang_equal, .less_than, .less_or_equal, .greater_than, .greater_or_equal => {
                    const cl_n, const cr_n = tree.nodeData(nd).node_and_node;
                    const ucl = unwrapGrouped(&tree, cl_n);
                    const ucr = unwrapGrouped(&tree, cr_n);

                    // Constant tautology `@as(IntT, C1) ==/!= C2`
                    var bb_cl: [2]Ast.Node.Index = undefined;
                    var bb_cr: [2]Ast.Node.Index = undefined;
                    const bcl_opt = viewBuiltinCall(&tree, &bb_cl, ucl);
                    const bcr_opt = viewBuiltinCall(&tree, &bb_cr, ucr);
                    if ((bcl_opt != null and std.mem.eql(u8, bcl_opt.?.name, "@as")) or (bcr_opt != null and std.mem.eql(u8, bcr_opt.?.name, "@as"))) {
                        if (evalConstInt28(&tree, ucl, &const_int_vals, 0)) |lv_c| {
                            if (evalConstInt28(&tree, ucr, &const_int_vals, 0)) |rv_c| {
                                if (tree.nodeTag(ucl) != .identifier and tree.nodeTag(ucr) != .identifier) {
                                    const res_b = switch (tree.nodeTag(nd)) {
                                        .equal_equal => lv_c == rv_c,
                                        .bang_equal => lv_c != rv_c,
                                        .less_than => lv_c < rv_c,
                                        .less_or_equal => lv_c <= rv_c,
                                        .greater_than => lv_c > rv_c,
                                        .greater_or_equal => lv_c >= rv_c,
                                        else => false,
                                    };
                                    try t_eds.append(a, .{ .edit = .{ .start = n_sp.start, .end = n_sp.end, .replacement = if (res_b) "true" else "false" }, .tag = .none });
                                    continue;
                                }
                            }
                        }
                    }

                    // Both sides `@as(i32, x) OP @as(i32, y)` with identical narrow type!
                    if (bcl_opt != null and bcr_opt != null and bcl_opt.?.params.len == 2 and bcr_opt.?.params.len == 2 and
                        std.mem.eql(u8, bcl_opt.?.name, "@as") and std.mem.eql(u8, bcr_opt.?.name, "@as") and
                        std.mem.eql(u8, mapFixedCInt28(tree.getNodeSource(bcl_opt.?.params[0])), "i32") and
                        std.mem.eql(u8, mapFixedCInt28(tree.getNodeSource(bcr_opt.?.params[0])), "i32"))
                    {
                        const xl = unwrapGrouped(&tree, bcl_opt.?.params[1]);
                        const xr = unwrapGrouped(&tree, bcr_opt.?.params[1]);
                        if (inferExprTy(&tree, xl, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |tl| {
                            if (inferExprTy(&tree, xr, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |tr_y| {
                                const ntl = c25NormTypeStr(tl, &raw_aliases);
                                const ntr = c25NormTypeStr(tr_y, &raw_aliases);
                                if (std.mem.eql(u8, ntl, ntr) and narrowIntBounds(ntl) != null) {
                                    const l_sp = nodeSpan(&tree, cl_n);
                                    const r_sp = nodeSpan(&tree, cr_n);
                                    const ls_r = std.mem.trim(u8, tree.getNodeSource(xl), " \t\r\n");
                                    const rs_r = std.mem.trim(u8, tree.getNodeSource(xr), " \t\r\n");
                                    try t_eds.append(a, .{ .edit = .{ .start = l_sp.start, .end = l_sp.end, .replacement = if (std.mem.indexOfAny(u8, ls_r, " +-*/%&|^<>=") != null) try std.fmt.allocPrint(a, "({s})", .{ls_r}) else ls_r }, .tag = .none });
                                    try t_eds.append(a, .{ .edit = .{ .start = r_sp.start, .end = r_sp.end, .replacement = if (std.mem.indexOfAny(u8, rs_r, " +-*/%&|^<>=") != null) try std.fmt.allocPrint(a, "({s})", .{rs_r}) else rs_r }, .tag = .none });
                                    continue;
                                }
                            }
                        }
                    }

                    // Single-side `@as(i32, x) OP LIT` or `LIT OP @as(i32, x)`
                    if (bcl_opt != null and bcl_opt.?.params.len == 2 and std.mem.eql(u8, bcl_opt.?.name, "@as") and
                        std.mem.eql(u8, mapFixedCInt28(tree.getNodeSource(bcl_opt.?.params[0])), "i32"))
                    {
                        const xl = unwrapGrouped(&tree, bcl_opt.?.params[1]);
                        if (inferExprTy(&tree, xl, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |tl| {
                            if (narrowIntBounds(c25NormTypeStr(tl, &raw_aliases))) |bds| {
                                if (tree.nodeTag(ucr) == .number_literal or tree.nodeTag(ucr) == .char_literal or (tree.nodeTag(ucr) == .negation and tree.nodeTag(unwrapGrouped(&tree, tree.nodeData(ucr).node)) == .number_literal)) {
                                    if (evalConstInt28(&tree, ucr, &const_int_vals, 0)) |rv_l| {
                                        if (rv_l >= bds.lo and rv_l <= bds.hi and !(rv_l == bds.lo and tree.nodeTag(nd) == .less_than) and !(rv_l == bds.hi and tree.nodeTag(nd) == .greater_than)) {
                                            const l_sp = nodeSpan(&tree, cl_n);
                                            const ls_r = std.mem.trim(u8, tree.getNodeSource(xl), " \t\r\n");
                                            try t_eds.append(a, .{ .edit = .{ .start = l_sp.start, .end = l_sp.end, .replacement = if (std.mem.indexOfAny(u8, ls_r, " +-*/%&|^<>=") != null) try std.fmt.allocPrint(a, "({s})", .{ls_r}) else ls_r }, .tag = .none });
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if (bcr_opt != null and bcr_opt.?.params.len == 2 and std.mem.eql(u8, bcr_opt.?.name, "@as") and
                        std.mem.eql(u8, mapFixedCInt28(tree.getNodeSource(bcr_opt.?.params[0])), "i32"))
                    {
                        const xr = unwrapGrouped(&tree, bcr_opt.?.params[1]);
                        if (inferExprTy(&tree, xr, &ltys, &struct_field_tys, &fn_ret_tys, &raw_aliases, 0)) |tr_y| {
                            if (narrowIntBounds(c25NormTypeStr(tr_y, &raw_aliases))) |bds| {
                                if (tree.nodeTag(ucl) == .number_literal or tree.nodeTag(ucl) == .char_literal or (tree.nodeTag(ucl) == .negation and tree.nodeTag(unwrapGrouped(&tree, tree.nodeData(ucl).node)) == .number_literal)) {
                                    if (evalConstInt28(&tree, ucl, &const_int_vals, 0)) |lv_l| {
                                        if (lv_l >= bds.lo and lv_l <= bds.hi) {
                                            const r_sp = nodeSpan(&tree, cr_n);
                                            const rs_r = std.mem.trim(u8, tree.getNodeSource(xr), " \t\r\n");
                                            try t_eds.append(a, .{ .edit = .{ .start = r_sp.start, .end = r_sp.end, .replacement = if (std.mem.indexOfAny(u8, rs_r, " +-*/%&|^<>=") != null) try std.fmt.allocPrint(a, "({s})", .{rs_r}) else rs_r }, .tag = .none });
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                    }
                },
                else => {},
            }

            // 6. Builtin calls: `@divExact(ptr_diff, @sizeOf(T))`, `@shuffle`, `@as([*c]T, @ptrCast(...))`, `@as(T, @bitCast(...))`, `@as(ScalarT, expr)` -> `c2zTo`
            var bbo: [2]Ast.Node.Index = undefined;
            const bco = viewBuiltinCall(&tree, &bbo, nd) orelse continue;

            if (std.mem.eql(u8, bco.name, "@divExact") and bco.params.len == 2) {
                var bb_sz: [2]Ast.Node.Index = undefined;
                if (viewBuiltinCall(&tree, &bb_sz, unwrapGrouped(&tree, bco.params[1]))) |bc_sz| {
                    if (std.mem.eql(u8, bc_sz.name, "@sizeOf") and bc_sz.params.len == 1) {
                        const elem_sz_s = mapFixedCInt28(tree.getNodeSource(bc_sz.params[0]));
                        var sub_d0 = unwrapGrouped(&tree, bco.params[0]);
                        var bb_d1: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(&tree, &bb_d1, sub_d0)) |bc_d1| {
                            if (std.mem.eql(u8, bc_d1.name, "@as") and bc_d1.params.len == 2) sub_d0 = unwrapGrouped(&tree, bc_d1.params[1]);
                        }
                        var bb_d2: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(&tree, &bb_d2, sub_d0)) |bc_d2| {
                            if (std.mem.eql(u8, bc_d2.name, "@bitCast") and bc_d2.params.len == 1) sub_d0 = unwrapGrouped(&tree, bc_d2.params[0]);
                        }
                        if (matchPtrSubInts(&tree, sub_d0)) |ps_el| {
                            try t_eds.append(a, .{
                                .edit = .{ .start = n_sp.start, .end = n_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zPtrElemDiff({s}, {s}, {s})", .{ elem_sz_s, ps_el.a_s, ps_el.b_s }) },
                                .tag = .ptr_ediff,
                            });
                            continue;
                        }
                    }
                }
            } else if (std.mem.eql(u8, bco.name, "@as") and bco.params.len == 2) {
                const raw_dst = std.mem.trim(u8, tree.getNodeSource(bco.params[0]), " \t\r\n");
                const u_val = unwrapGrouped(&tree, bco.params[1]);

                // 6A. `@as([*c](const )?Elem, @ptrCast(@alignCast(p)))` / `@as([*c](const )?Elem, @ptrCast(p))`
                if (try parseCPtrTarget(a, raw_dst, &raw_aliases, &opaque_types, isOpaqueOrBadElem)) |cp_as| {
                    if (matchPtrCastPair(&tree, u_val)) |mp_as| {
                        const arg_as = std.mem.trim(u8, tree.getNodeSource(mp_as.arg_n), " \t\r\n");
                        if (std.mem.indexOf(u8, arg_as, "@ptrCast") == null and std.mem.indexOf(u8, arg_as, "@alignCast") == null) {
                            const fn_has: []const u8 = if (cp_as.is_const) (if (mp_as.has_align) "c2zCPtrRo" else "c2zCPtrRoRaw") else (if (mp_as.has_align) "c2zCPtrMut" else "c2zCPtrMutRaw");
                            const tg_has: HelperTag = if (cp_as.is_const) (if (mp_as.has_align) .cptr_ro else .cptr_ro_raw) else (if (mp_as.has_align) .cptr_mut else .cptr_mut_raw);
                            try t_eds.append(a, .{
                                .edit = .{ .start = n_sp.start, .end = n_sp.end, .replacement = try std.fmt.allocPrint(a, "{s}({s}, {s})", .{ fn_has, cp_as.elem_expr, arg_as }) },
                                .tag = tg_has,
                            });
                            continue;
                        }
                    }
                }

                // 6B. `@as(T, @bitCast(x))` -> `c2zBitCast(MappedT, x)`
                const mapped_dst = mapFixedCInt28(raw_dst);
                if (std.mem.indexOf(u8, mapped_dst, "[*c]") == null and std.mem.indexOf(u8, mapped_dst, "c_") == null) {
                    var bb_b2: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(&tree, &bb_b2, u_val)) |bc_b2| {
                        if (std.mem.eql(u8, bc_b2.name, "@bitCast") and bc_b2.params.len == 1) {
                            if (canPassAnytype28(&tree, bc_b2.params[0], 0) and tree.nodeTag(unwrapGrouped(&tree, bc_b2.params[0])) != .number_literal) {
                                try t_eds.append(a, .{
                                    .edit = .{ .start = n_sp.start, .end = n_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zBitCast({s}, {s})", .{ mapped_dst, std.mem.trim(u8, tree.getNodeSource(bc_b2.params[0]), " \t\r\n") }) },
                                    .tag = .bit_cast,
                                });
                                continue;
                            }
                        }
                    }
                }

                // 6C. `@as(ScalarOrVecT, expr)` -> `c2zTo(MappedDst, expr)` (`0` Audit hits!)
                const allow_c_long_dst = std.mem.eql(u8, mapped_dst, "c_long") or std.mem.eql(u8, mapped_dst, "c_ulong");
                if (std.mem.indexOf(u8, mapped_dst, "[*c]") == null and (std.mem.indexOf(u8, mapped_dst, "c_") == null or allow_c_long_dst)) {
                    const norm_d = c25NormTypeStr(mapped_dst, &raw_aliases);
                    const is_supported_scalar = std.mem.eql(u8, norm_d, "i8") or std.mem.eql(u8, norm_d, "u8") or
                        std.mem.eql(u8, norm_d, "i16") or std.mem.eql(u8, norm_d, "u16") or
                        std.mem.eql(u8, norm_d, "i32") or std.mem.eql(u8, norm_d, "u32") or
                        std.mem.eql(u8, norm_d, "i64") or std.mem.eql(u8, norm_d, "u64") or
                        std.mem.eql(u8, norm_d, "i128") or std.mem.eql(u8, norm_d, "u128") or
                        std.mem.eql(u8, norm_d, "c_long") or std.mem.eql(u8, norm_d, "c_ulong") or
                        std.mem.eql(u8, norm_d, "isize") or std.mem.eql(u8, norm_d, "usize") or
                        std.mem.eql(u8, norm_d, "f32") or std.mem.eql(u8, norm_d, "f64") or
                        std.mem.eql(u8, norm_d, "bool");
                    if (is_supported_scalar and canPassAnytype28(&tree, u_val, 0)) {
                        try t_eds.append(a, .{
                            .edit = .{ .start = n_sp.start, .end = n_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zTo({s}, {s})", .{ mapped_dst, std.mem.trim(u8, tree.getNodeSource(u_val), " \t\r\n") }) },
                            .tag = .c2z_to,
                        });
                        continue;
                    }
                }
            }
        }
    }

    if (t_eds.items.len == 0) return null;
    std.mem.sort(TaggedEdit, t_eds.items, {}, struct {
        fn less(_: void, lhs: TaggedEdit, rhs: TaggedEdit) bool {
            if (lhs.edit.start != rhs.edit.start) return lhs.edit.start < rhs.edit.start;
            if (lhs.edit.end != rhs.edit.end) return lhs.edit.end > rhs.edit.end;
            return @intFromEnum(lhs.tag) < @intFromEnum(rhs.tag);
        }
    }.less);

    var disj_t: std.ArrayListUnmanaged(TaggedEdit) = .empty;
    var tag_counts: [11]usize = @splat(0);
    var last_end: usize = 0;
    for (t_eds.items) |te| {
        if (te.edit.start >= last_end and te.edit.end > te.edit.start) {
            try disj_t.append(a, te);
            tag_counts[@intFromEnum(te.tag)] += 1;
            last_end = te.edit.end;
        }
    }
    if (disj_t.items.len == 0) return null;

    const tagEnabled = struct {
        fn ok(tg: HelperTag, cnts: [11]usize, src: []const u8) bool {
            const c = cnts[@intFromEnum(tg)];
            if (c == 0) return false;
            return switch (tg) {
                .none, .c2z_to, .cptr_mut, .cptr_ro, .cptr_mut_raw, .cptr_ro_raw, .ptr_ediff => true,
                .cast_ptr => c >= 2 or std.mem.indexOf(u8, src, "fn c2zCastPtr(") != null,
                .cast_ptr_raw => c >= 2 or std.mem.indexOf(u8, src, "fn c2zCastPtrRaw(") != null,
                .bit_cast => c >= 2 or std.mem.indexOf(u8, src, "fn c2zBitCast(") != null,
                .ptr_bdiff => c >= 2 or std.mem.indexOf(u8, src, "fn c2zPtrByteDiff(") != null,
            };
        }
    }.ok;

    var final_eds: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var used_tags: [11]bool = @splat(false);
    for (disj_t.items) |te| {
        if (tagEnabled(te.tag, tag_counts, src_z)) {
            try final_eds.append(a, te.edit);
            used_tags[@intFromEnum(te.tag)] = true;
        }
    }
    if (final_eds.items.len == 0) return null;

    const body_out = (try renderWithSpanEdits(gpa, src_z, &.{}, final_eds.items)) orelse return null;
    defer gpa.free(body_out);

    var hdr: std.ArrayListUnmanaged(u8) = .empty;
    const any_cptr = used_tags[@intFromEnum(HelperTag.cptr_mut)] or used_tags[@intFromEnum(HelperTag.cptr_ro)] or used_tags[@intFromEnum(HelperTag.cptr_mut_raw)] or used_tags[@intFromEnum(HelperTag.cptr_ro_raw)] or std.mem.indexOf(u8, body_out, "C2zCPtr(") != null or std.mem.indexOf(u8, body_out, "C2zCPtrConst(") != null;
    if (any_cptr and std.mem.indexOf(u8, body_out, "fn C2zCPtr(") == null) {
        try hdr.appendSlice(a, "pub fn C2zCPtr(comptime T: type) type {\n    @setEvalBranchQuota(1000000);\n    return @Pointer(.c, .{ .@\"align\" = @alignOf(T) }, T, null);\n}\n");
    }
    if (any_cptr and std.mem.indexOf(u8, body_out, "fn C2zCPtrConst(") == null) {
        try hdr.appendSlice(a, "pub fn C2zCPtrConst(comptime T: type) type {\n    @setEvalBranchQuota(1000000);\n    return @Pointer(.c, .{ .@\"const\" = true, .@\"align\" = @alignOf(T) }, T, null);\n}\n");
    }
    if (used_tags[@intFromEnum(HelperTag.cptr_mut)] and std.mem.indexOf(u8, body_out, "fn c2zCPtrMut(") == null) {
        try hdr.appendSlice(a, "inline fn c2zCPtrMut(comptime T: type, p: anytype) C2zCPtr(T) {\n    return @ptrCast(@alignCast(p));\n}\n");
    }
    if (used_tags[@intFromEnum(HelperTag.cptr_ro)] and std.mem.indexOf(u8, body_out, "fn c2zCPtrRo(") == null) {
        try hdr.appendSlice(a, "inline fn c2zCPtrRo(comptime T: type, p: anytype) C2zCPtrConst(T) {\n    return @ptrCast(@alignCast(p));\n}\n");
    }
    if (used_tags[@intFromEnum(HelperTag.cptr_mut_raw)] and std.mem.indexOf(u8, body_out, "fn c2zCPtrMutRaw(") == null) {
        try hdr.appendSlice(a, "inline fn c2zCPtrMutRaw(comptime T: type, p: anytype) C2zCPtr(T) {\n    return @ptrCast(p);\n}\n");
    }
    if (used_tags[@intFromEnum(HelperTag.cptr_ro_raw)] and std.mem.indexOf(u8, body_out, "fn c2zCPtrRoRaw(") == null) {
        try hdr.appendSlice(a, "inline fn c2zCPtrRoRaw(comptime T: type, p: anytype) C2zCPtrConst(T) {\n    return @ptrCast(p);\n}\n");
    }
    if (used_tags[@intFromEnum(HelperTag.cast_ptr)] and std.mem.indexOf(u8, body_out, "fn c2zCastPtr(") == null) {
        try hdr.appendSlice(a, "inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT {\n    return @ptrCast(@alignCast(p));\n}\n");
    }
    if (used_tags[@intFromEnum(HelperTag.cast_ptr_raw)] and std.mem.indexOf(u8, body_out, "fn c2zCastPtrRaw(") == null) {
        try hdr.appendSlice(a, "inline fn c2zCastPtrRaw(comptime DstT: type, p: anytype) DstT {\n    return @ptrCast(p);\n}\n");
    }
    if (used_tags[@intFromEnum(HelperTag.bit_cast)] and std.mem.indexOf(u8, body_out, "fn c2zBitCast(") == null) {
        try hdr.appendSlice(a, "inline fn c2zBitCast(comptime T: type, v: anytype) T {\n    return @bitCast(v);\n}\n");
    }
    if ((used_tags[@intFromEnum(HelperTag.c2z_to)] or (used_c2z_to_force and used_tags[@intFromEnum(HelperTag.bit_cast)])) and std.mem.indexOf(u8, body_out, "fn c2zTo(") == null) {
        try hdr.appendSlice(a, "inline fn c2zTo(comptime T: type, v: anytype) T {\n    return v;\n}\n");
    }
    if (used_tags[@intFromEnum(HelperTag.ptr_bdiff)] and std.mem.indexOf(u8, body_out, "fn c2zPtrByteDiff(") == null) {
        try hdr.appendSlice(a, "inline fn c2zPtrByteDiff(a: anytype, b: anytype) usize {\n    return @subWithOverflow(@intFromPtr(a), @intFromPtr(b))[0];\n}\n");
    }
    if (used_tags[@intFromEnum(HelperTag.ptr_ediff)] and std.mem.indexOf(u8, body_out, "fn c2zPtrElemDiff(") == null) {
        try hdr.appendSlice(a, "inline fn c2zPtrElemDiff(comptime ElemT: type, a: anytype, b: anytype) isize {\n    const dU: usize = @subWithOverflow(@intFromPtr(a), @intFromPtr(b))[0];\n    const dI: isize = @bitCast(dU);\n    return @divExact(dI, @sizeOf(ElemT));\n}\n");
    }
    if (hdr.items.len == 0) return try gpa.dupeSentinel(u8, body_out, 0);
    try hdr.appendSlice(a, body_out);
    return try gpa.dupeSentinel(u8, hdr.items, 0);
}


fn c29LowerRemainingBuiltinsAndCastsOnce(gpa: Allocator, src_z: [:0]const u8) !?[:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return null;

    var raw_aliases: std.StringHashMapUnmanaged([]const u8) = .empty;
    var opaque_types: std.StringHashMapUnmanaged(void) = .empty;
    var fn_param_tys: std.StringHashMapUnmanaged([]const []const u8) = .empty;
    var variadic_fns: std.StringHashMapUnmanaged(void) = .empty;
    var struct_field_tys: std.StringHashMapUnmanaged([]const u8) = .empty;
    var named_struct_fields: std.StringHashMapUnmanaged([]const u8) = .empty;

    try opaque_types.put(a, "anyopaque", {});
    try opaque_types.put(a, "FILE", {});
    try opaque_types.put(a, "struct__IO_FILE", {});

    const parseFnPtrParams = struct {
        fn parse(alloc_fp: Allocator, raw_fty: []const u8) !?[]const []const u8 {
            const ft = std.mem.trim(u8, raw_fty, " \t\r\n");
            // Handle `C2zCFn(&.{ T0, T1 }, RetT)`
            if (std.mem.indexOf(u8, ft, "C2zCFn(")) |cf_pos| {
                const sub = ft[cf_pos..];
                const lb = std.mem.indexOfScalar(u8, sub, '{') orelse return null;
                var depth: usize = 1;
                var i: usize = lb + 1;
                var start: usize = i;
                var out: std.ArrayListUnmanaged([]const u8) = .empty;
                while (i < sub.len and depth > 0) : (i += 1) {
                    const ch = sub[i];
                    if (ch == '{' or ch == '(' or ch == '[') depth += 1
                    else if (ch == '}' or ch == ')' or ch == ']') {
                        depth -= 1;
                        if (depth == 0) {
                            const seg = std.mem.trim(u8, sub[start..i], " \t\r\n");
                            if (seg.len > 0) try out.append(alloc_fp, seg);
                            return try out.toOwnedSlice(alloc_fp);
                        }
                    } else if (ch == ',' and depth == 1) {
                        const seg = std.mem.trim(u8, sub[start..i], " \t\r\n");
                        if (seg.len > 0) try out.append(alloc_fp, seg);
                        start = i + 1;
                    }
                }
                return null;
            }
            // Handle `?*const fn (p0: T0, T1) ...`
            const fn_kw = std.mem.indexOf(u8, ft, "fn (") orelse std.mem.indexOf(u8, ft, "fn(") orelse return null;
            const lp_rel = std.mem.indexOfScalar(u8, ft[fn_kw..], '(') orelse return null;
            const lp = fn_kw + lp_rel;
            var depth: usize = 1;
            var i: usize = lp + 1;
            var start: usize = i;
            var out: std.ArrayListUnmanaged([]const u8) = .empty;
            while (i < ft.len and depth > 0) : (i += 1) {
                const ch = ft[i];
                if (ch == '(' or ch == '[' or ch == '{') depth += 1
                else if (ch == ')' or ch == ']' or ch == '}') {
                    depth -= 1;
                    if (depth == 0) {
                        const seg = std.mem.trim(u8, ft[start..i], " \t\r\n");
                        if (seg.len > 0) {
                            if (std.mem.eql(u8, seg, "...")) return null;
                            const ty_part = if (std.mem.indexOfScalar(u8, seg, ':')) |cl|
                                (if (cl + 1 < seg.len and seg[cl + 1] != '0') std.mem.trim(u8, seg[cl + 1 ..], " \t\r\n") else seg)
                            else
                                seg;
                            try out.append(alloc_fp, ty_part);
                        }
                        return try out.toOwnedSlice(alloc_fp);
                    }
                } else if (ch == ',' and depth == 1) {
                    const seg = std.mem.trim(u8, ft[start..i], " \t\r\n");
                    if (std.mem.eql(u8, seg, "...")) return null;
                    const ty_part = if (std.mem.indexOfScalar(u8, seg, ':')) |cl|
                        (if (cl + 1 < seg.len and seg[cl + 1] != '0') std.mem.trim(u8, seg[cl + 1 ..], " \t\r\n") else seg)
                    else
                        seg;
                    try out.append(alloc_fp, ty_part);
                    start = i + 1;
                }
            }
            return null;
        }
    }.parse;

    var fn_ptr_field_params: std.StringHashMapUnmanaged([]const []const u8) = .empty;
    var root_fn_ptr_vars: std.StringHashMapUnmanaged([]const []const u8) = .empty;

    for (tree.rootDecls()) |rd| {
        if (tree.fullVarDecl(rd)) |vd| {
            const ntok = vd.ast.mut_token + 1;
            if (tree.tokenTag(ntok) != .identifier) continue;
            const rnm = tree.tokenSlice(ntok);
            if (vd.ast.type_node.unwrap()) |tn_r| {
                const ts_r = std.mem.trim(u8, tree.getNodeSource(tn_r), " \t\r\n");
                if (try parseFnPtrParams(a, ts_r)) |fpp| try root_fn_ptr_vars.put(a, rnm, fpp);
            }
            if (tree.tokenTag(vd.ast.mut_token) == .keyword_const) {
                if (vd.ast.init_node.unwrap()) |in_n| {
                    const u_in = unwrapGrouped(&tree, in_n);
                    var cdb: [2]Ast.Node.Index = undefined;
                    if (tree.fullContainerDecl(&cdb, u_in)) |cd| {
                        if (tree.tokenTag(cd.ast.main_token) == .keyword_opaque) {
                            try opaque_types.put(a, rnm, {});
                        } else {
                            for (cd.ast.members) |m_n| {
                                if (tree.fullContainerField(m_n)) |cf| {
                                    if (!cf.ast.tuple_like) {
                                        if (cf.ast.type_expr.unwrap()) |fte| {
                                            const fnm = tree.tokenSlice(cf.ast.main_token);
                                            const fts = std.mem.trim(u8, tree.getNodeSource(fte), " \t\r\n");
                                            try named_struct_fields.put(a, try std.fmt.allocPrint(a, "{s}\x00{s}", .{ rnm, fnm }), fts);
                                            if (struct_field_tys.get(fnm)) |prev_f| {
                                                if (!std.mem.eql(u8, prev_f, fts)) try struct_field_tys.put(a, fnm, "");
                                            } else {
                                                try struct_field_tys.put(a, fnm, fts);
                                            }
                                            if (try parseFnPtrParams(a, fts)) |fpp_f| {
                                                if (!fn_ptr_field_params.contains(fnm)) {
                                                    try fn_ptr_field_params.put(a, fnm, fpp_f);
                                                } else {
                                                    try fn_ptr_field_params.put(a, fnm, &.{});
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    } else if (vd.ast.type_node == .none) {
                        const rhs_s = std.mem.trim(u8, tree.getNodeSource(in_n), " \t\r\n");
                        try raw_aliases.put(a, rnm, rhs_s);
                    }
                }
            }
        } else {
            const pnode = switch (tree.nodeTag(rd)) {
                .fn_decl => tree.nodeData(rd).node_and_node[0],
                .fn_proto, .fn_proto_simple, .fn_proto_one, .fn_proto_multi => rd,
                else => continue,
            };
            var fb: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&fb, pnode)) |fp| {
                if (fp.name_token) |nt| {
                    const fnm = tree.tokenSlice(nt);
                    var plist: std.ArrayListUnmanaged([]const u8) = .empty;
                    var pit = fp.iterate(&tree);
                    while (pit.next()) |pm| {
                        if (pm.type_expr) |pte| {
                            try plist.append(a, std.mem.trim(u8, tree.getNodeSource(pte), " \t\r\n"));
                        } else {
                            try plist.append(a, "");
                        }
                    }
                    try fn_param_tys.put(a, fnm, try plist.toOwnedSlice(a));
                    var vtk = fp.ast.fn_token;
                    const vlast = tree.lastToken(pnode);
                    while (vtk <= vlast) : (vtk += 1) {
                        if (tree.tokenTag(vtk) == .ellipsis3) {
                            try variadic_fns.put(a, fnm, {});
                            break;
                        }
                    }
                }
            }
        }
    }

    // Resolve typedef aliases of function-pointer types
    {
        var ait = raw_aliases.iterator();
        while (ait.next()) |ae| {
            if (try parseFnPtrParams(a, ae.value_ptr.*)) |fpp_a| {
                try root_fn_ptr_vars.put(a, ae.key_ptr.*, fpp_a);
            }
        }
    }

    var sw_case_ranges: std.ArrayListUnmanaged(Span) = .empty;
    var helper_fn_ranges: std.ArrayListUnmanaged(Span) = .empty;
    for (tree.rootDecls()) |rd_h| {
        if (tree.nodeTag(rd_h) == .fn_decl) {
            const pn_h, _ = tree.nodeData(rd_h).node_and_node;
            var fbh: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&fbh, pn_h)) |fph| {
                if (fph.name_token) |nth| {
                    const hnm = tree.tokenSlice(nth);
                    if (std.mem.startsWith(u8, hnm, "c2z") or std.mem.startsWith(u8, hnm, "C2z") or std.mem.startsWith(u8, hnm, "_mm_")) {
                        try helper_fn_ranges.append(a, nodeSpan(&tree, rd_h));
                    }
                }
            }
        }
    }
    {
        var ni_sw: u32 = 1;
        while (ni_sw < tree.nodes.len) : (ni_sw += 1) {
            const sn: Ast.Node.Index = @enumFromInt(ni_sw);
            if (tree.fullSwitchCase(sn)) |fsc| {
                for (fsc.ast.values) |vn| try sw_case_ranges.append(a, nodeSpan(&tree, vn));
            }
        }
    }

    const mapFixedCInt29 = struct {
        fn map(s: []const u8) []const u8 {
            const t = std.mem.trim(u8, s, " \t\r\n");
            if (std.mem.eql(u8, t, "c_short")) return "i16";
            if (std.mem.eql(u8, t, "c_ushort")) return "u16";
            if (std.mem.eql(u8, t, "c_int")) return "i32";
            if (std.mem.eql(u8, t, "c_uint")) return "u32";
            if (std.mem.eql(u8, t, "c_longlong")) return "i64";
            if (std.mem.eql(u8, t, "c_ulonglong")) return "u64";
            return t;
        }
    }.map;

    const isScalarInt29 = struct {
        fn ok(raw_t: []const u8, aliases: *const std.StringHashMapUnmanaged([]const u8)) bool {
            const nt = c25NormTypeStr(raw_t, aliases);
            return std.mem.eql(u8, nt, "i8") or std.mem.eql(u8, nt, "u8") or
                std.mem.eql(u8, nt, "i16") or std.mem.eql(u8, nt, "u16") or
                std.mem.eql(u8, nt, "i32") or std.mem.eql(u8, nt, "u32") or
                std.mem.eql(u8, nt, "i64") or std.mem.eql(u8, nt, "u64") or
                std.mem.eql(u8, nt, "i128") or std.mem.eql(u8, nt, "u128") or
                std.mem.eql(u8, nt, "isize") or std.mem.eql(u8, nt, "usize") or
                std.mem.eql(u8, nt, "c_long") or std.mem.eql(u8, nt, "c_ulong") or
                std.mem.eql(u8, nt, "c_int") or std.mem.eql(u8, nt, "c_uint") or
                std.mem.eql(u8, nt, "c_short") or std.mem.eql(u8, nt, "c_ushort") or
                std.mem.eql(u8, nt, "c_longlong") or std.mem.eql(u8, nt, "c_ulonglong");
        }
    }.ok;

    const canPassAnytype29 = struct {
        fn ok(t: *const Ast, raw_n: Ast.Node.Index, depth: usize) bool {
            if (depth > 8) return false;
            const u = unwrapGrouped(t, raw_n);
            const s = std.mem.trim(u8, t.getNodeSource(u), " \t\r\n");
            if (std.mem.eql(u8, s, "null") or std.mem.eql(u8, s, "undefined") or std.mem.startsWith(u8, s, ".{")) return false;
            if (std.mem.indexOf(u8, s, "@intCast") != null or
                std.mem.indexOf(u8, s, "@truncate") != null or
                std.mem.indexOf(u8, s, "@bitCast") != null or
                std.mem.indexOf(u8, s, "@ptrCast") != null or
                std.mem.indexOf(u8, s, "@alignCast") != null or
                std.mem.indexOf(u8, s, "@constCast") != null or
                std.mem.indexOf(u8, s, "@floatCast") != null or
                std.mem.indexOf(u8, s, "@floatFromInt") != null or
                std.mem.indexOf(u8, s, "@intFromFloat") != null or
                std.mem.indexOf(u8, s, "@enumFromInt") != null or
                std.mem.indexOf(u8, s, "@ptrFromInt") != null or
                std.mem.indexOf(u8, s, "@cVaArg") != null or
                std.mem.indexOf(u8, s, "@splat") != null or
                std.mem.indexOf(u8, s, "undefined") != null)
            {
                return false;
            }
            var bb: [2]Ast.Node.Index = undefined;
            if (viewBuiltinCall(t, &bb, u)) |bc| {
                return std.mem.eql(u8, bc.name, "@as") or std.mem.eql(u8, bc.name, "@sizeOf") or std.mem.eql(u8, bc.name, "@alignOf") or std.mem.eql(u8, bc.name, "@intFromEnum") or std.mem.eql(u8, bc.name, "@intFromPtr") or std.mem.eql(u8, bc.name, "@sqrt") or std.mem.eql(u8, bc.name, "@abs") or std.mem.eql(u8, bc.name, "@floor") or std.mem.eql(u8, bc.name, "@ceil") or std.mem.eql(u8, bc.name, "@round") or std.mem.eql(u8, bc.name, "@trunc");
            }
            if (t.fullIf(u) != null) return false;
            return switch (t.nodeTag(u)) {
                .identifier, .number_literal, .char_literal, .field_access, .array_access, .deref, .unwrap_optional, .call, .call_comma, .call_one, .call_one_comma, .block, .block_semicolon, .block_two, .block_two_semicolon => true,
                .negation, .negation_wrap, .bit_not, .bool_not => ok(t, t.nodeData(u).node, depth + 1),
                .add, .add_wrap, .sub, .sub_wrap, .mul, .mul_wrap, .div, .mod, .bit_and, .bit_or, .bit_xor, .shl, .shr, .equal_equal, .bang_equal, .less_than, .less_or_equal, .greater_than, .greater_or_equal, .bool_and, .bool_or => blk_b: {
                    const l, const r = t.nodeData(u).node_and_node;
                    break :blk_b ok(t, l, depth + 1) and ok(t, r, depth + 1);
                },
                else => false,
            };
        }
    }.ok;

    const isBadCPtrElem29 = struct {
        fn bad(raw_el: []const u8, aliases: *const std.StringHashMapUnmanaged([]const u8), opaques: *const std.StringHashMapUnmanaged(void)) bool {
            var cur_e = std.mem.trim(u8, raw_el, " \t\r\n");
            if (cur_e.len == 0) return true;
            if (std.mem.startsWith(u8, cur_e, "?*") or std.mem.startsWith(u8, cur_e, "*")) {
                return std.mem.indexOf(u8, cur_e, "fn (") != null or std.mem.indexOf(u8, cur_e, "fn(") != null or std.mem.indexOf(u8, cur_e, "callconv") != null or std.mem.indexOf(u8, cur_e, "allowzero") != null or std.mem.indexOf(u8, cur_e, "align(") != null or std.mem.indexOf(u8, cur_e, "volatile") != null or std.mem.indexOf(u8, cur_e, "c_") != null;
            }
            if (std.mem.indexOf(u8, cur_e, "fn (") != null or std.mem.indexOf(u8, cur_e, "fn(") != null or std.mem.indexOf(u8, cur_e, "callconv") != null or std.mem.indexOf(u8, cur_e, "opaque") != null or std.mem.indexOf(u8, cur_e, "allowzero") != null or std.mem.indexOf(u8, cur_e, "align(") != null or std.mem.indexOf(u8, cur_e, "volatile") != null or std.mem.indexOf(u8, cur_e, "c_") != null) {
                return true;
            }
            var d: usize = 0;
            while (d < 6) : (d += 1) {
                if (opaques.contains(cur_e) or std.mem.startsWith(u8, cur_e, "struct__IO_")) return true;
                if (aliases.get(cur_e)) |nx| cur_e = std.mem.trim(u8, nx, " \t\r\n") else break;
            }
            return opaques.contains(cur_e) or (std.mem.indexOf(u8, cur_e, "opaque") != null and !std.mem.startsWith(u8, cur_e, "?*"));
        }
    }.bad;

    const CPtrParsed29 = struct { is_const: bool, elem_expr: []const u8 };
    const parseCPtr29 = struct {
        fn parse(alloc_p: Allocator, raw_ty: []const u8, aliases: *const std.StringHashMapUnmanaged([]const u8), opaques: *const std.StringHashMapUnmanaged(void), badFn: anytype) !?CPtrParsed29 {
            const ts = std.mem.trim(u8, raw_ty, " \t\r\n");
            var is_c = false;
            var rest: []const u8 = "";
            if (std.mem.startsWith(u8, ts, "[*c]const ")) {
                is_c = true;
                rest = std.mem.trim(u8, ts[10..], " \t\r\n");
            } else if (std.mem.startsWith(u8, ts, "[*c]")) {
                rest = std.mem.trim(u8, ts[4..], " \t\r\n");
            } else return null;
            if (std.mem.startsWith(u8, rest, "[*c]const ")) {
                const in_el = std.mem.trim(u8, rest[10..], " \t\r\n");
                if (in_el.len == 0 or in_el[0] == '[' or badFn(in_el, aliases, opaques)) return null;
                return .{ .is_const = is_c, .elem_expr = try std.fmt.allocPrint(alloc_p, "C2zCPtrConst({s})", .{in_el}) };
            } else if (std.mem.startsWith(u8, rest, "[*c]")) {
                const in_el = std.mem.trim(u8, rest[4..], " \t\r\n");
                if (in_el.len == 0 or in_el[0] == '[' or badFn(in_el, aliases, opaques)) return null;
                return .{ .is_const = is_c, .elem_expr = try std.fmt.allocPrint(alloc_p, "C2zCPtr({s})", .{in_el}) };
            }
            if (rest.len == 0 or (rest[0] == '[' and std.mem.startsWith(u8, rest, "[*")) or badFn(rest, aliases, opaques)) return null;
            return .{ .is_const = is_c, .elem_expr = rest };
        }
    }.parse;

    const PtrChain29 = struct { has_ptr: bool, has_align: bool, has_const: bool, arg_n: Ast.Node.Index };
    const matchPtrChain29 = struct {
        fn match(t: *const Ast, raw_n: Ast.Node.Index) ?PtrChain29 {
            var cur = unwrapGrouped(t, raw_n);
            var hp = false;
            var ha = false;
            var hc = false;
            var steps: usize = 0;
            while (steps < 3) : (steps += 1) {
                var bb: [2]Ast.Node.Index = undefined;
                const bc = viewBuiltinCall(t, &bb, cur) orelse break;
                if (bc.params.len != 1) break;
                if (std.mem.eql(u8, bc.name, "@ptrCast")) {
                    hp = true;
                    cur = unwrapGrouped(t, bc.params[0]);
                } else if (std.mem.eql(u8, bc.name, "@alignCast")) {
                    ha = true;
                    cur = unwrapGrouped(t, bc.params[0]);
                } else if (std.mem.eql(u8, bc.name, "@constCast")) {
                    hc = true;
                    cur = unwrapGrouped(t, bc.params[0]);
                } else break;
            }
            if (!hp or hc) return null; // keep @constCast conservative unless paired cleanly below
            return .{ .has_ptr = hp, .has_align = ha, .has_const = hc, .arg_n = cur };
        }
    }.match;

    const isPureLval29 = struct {
        fn ok(t: *const Ast, raw_n: Ast.Node.Index, depth: usize) bool {
            if (depth > 8) return false;
            const u = unwrapGrouped(t, raw_n);
            return switch (t.nodeTag(u)) {
                .identifier => true,
                .field_access => ok(t, t.nodeData(u).node_and_token[0], depth + 1),
                .deref => ok(t, t.nodeData(u).node, depth + 1),
                .unwrap_optional => ok(t, t.nodeData(u).node_and_token[0], depth + 1),
                .array_access => blk_a: {
                    const ba, const idx_n = t.nodeData(u).node_and_node;
                    const idx_s = t.getNodeSource(idx_n);
                    if (std.mem.indexOf(u8, idx_s, "blk:") != null or std.mem.indexOf(u8, idx_s, "@as(") != null or std.mem.indexOf(u8, idx_s, "@ptrCast") != null) break :blk_a false;
                    break :blk_a ok(t, ba, depth + 1);
                },
                else => false,
            };
        }
    }.ok;

    const Tag29 = enum {
        none,
        shift_amt,
        loop_bound,
        c2z_to,
        trunc_int,
        ptr_addr_combo,
        ptr_addr_single,
        cptr_mut,
        cptr_ro,
        cptr_mut_raw,
        cptr_ro_raw,
        cast_ptr,
        cast_ptr_raw,
        bit_cast,
    };
    const TaggedEdit29 = struct { edit: SpanEdit, tag: Tag29 };
    var t_eds: std.ArrayListUnmanaged(TaggedEdit29) = .empty;

    // Pre-build per-function local function-pointer parameter map (`f_initSec`, `c2z_p7`, etc.)
    var node_fn_ptr_params: std.AutoHashMapUnmanaged(u32, []const []const u8) = .empty;
    {
        const fbuckets = try buildSortedFnNodeBuckets(a, &tree);
        for (fbuckets) |fbk| {
            var local_fp_map: std.StringHashMapUnmanaged([]const []const u8) = .empty;
            var vit = root_fn_ptr_vars.iterator();
            while (vit.next()) |ve| try local_fp_map.put(a, ve.key_ptr.*, ve.value_ptr.*);
            const fbk_proto, _ = tree.nodeData(fbk.decl).node_and_node;
            var fbp: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&fbp, fbk_proto)) |fp_l| {
                var pit_l = fp_l.iterate(&tree);
                while (pit_l.next()) |pm_l| {
                    if (pm_l.name_token) |pnt_l| {
                        if (pm_l.type_expr) |pte_l| {
                            const pts_l = std.mem.trim(u8, tree.getNodeSource(pte_l), " \t\r\n");
                            if (try parseFnPtrParams(a, pts_l)) |fpp_p| {
                                try local_fp_map.put(a, tree.tokenSlice(pnt_l), fpp_p);
                            } else if (root_fn_ptr_vars.get(pts_l)) |fpp_al| {
                                try local_fp_map.put(a, tree.tokenSlice(pnt_l), fpp_al);
                            }
                        }
                    }
                }
            }
            for (fbk.nodes.items) |nd_l| {
                if (tree.fullVarDecl(nd_l)) |vd_l| {
                    const ntl = vd_l.ast.mut_token + 1;
                    if (tree.tokenTag(ntl) == .identifier) {
                        if (vd_l.ast.type_node.unwrap()) |tn_l| {
                            const ts_l = std.mem.trim(u8, tree.getNodeSource(tn_l), " \t\r\n");
                            if (try parseFnPtrParams(a, ts_l)) |fpp_v| {
                                try local_fp_map.put(a, tree.tokenSlice(ntl), fpp_v);
                            } else if (root_fn_ptr_vars.get(ts_l)) |fpp_va| {
                                try local_fp_map.put(a, tree.tokenSlice(ntl), fpp_va);
                            }
                        }
                    }
                }
            }
            for (fbk.nodes.items) |nd_c| {
                switch (tree.nodeTag(nd_c)) {
                    .call, .call_comma, .call_one, .call_one_comma => {
                        var cbc: [1]Ast.Node.Index = undefined;
                        if (tree.fullCall(&cbc, nd_c)) |fcc| {
                            var fn_ex = unwrapGrouped(&tree, fcc.ast.fn_expr);
                            if (tree.nodeTag(fn_ex) == .unwrap_optional) {
                                fn_ex = unwrapGrouped(&tree, tree.nodeData(fn_ex).node_and_token[0]);
                            }
                            if (tree.nodeTag(fn_ex) == .identifier) {
                                if (local_fp_map.get(tree.getNodeSource(fn_ex))) |ptys_fp| {
                                    if (ptys_fp.len > 0) try node_fn_ptr_params.put(a, @intFromEnum(nd_c), ptys_fp);
                                }
                            } else if (tree.nodeTag(fn_ex) == .field_access) {
                                _, const ftk = tree.nodeData(fn_ex).node_and_token;
                                if (fn_ptr_field_params.get(tree.tokenSlice(ftk))) |ptys_ff| {
                                    if (ptys_ff.len > 0) try node_fn_ptr_params.put(a, @intFromEnum(nd_c), ptys_ff);
                                }
                            }
                        }
                    },
                    else => {},
                }
            }
        }
    }

    const lowerSinkExprRec = struct {
        fn run(
            alloc_s: Allocator,
            t: *const Ast,
            expr_n: Ast.Node.Index,
            raw_dst_ty: []const u8,
            aliases: *const std.StringHashMapUnmanaged([]const u8),
            opaques: *const std.StringHashMapUnmanaged(void),
            eds_out: *std.ArrayListUnmanaged(TaggedEdit29),
            parseCPtrFn: anytype,
            badElemFn: anytype,
            matchPtrFn: anytype,
            isIntFn: anytype,
            canAnyFn: anytype,
            mapCIntFn: anytype,
            depth: usize,
        ) !void {
            if (depth > 5 or raw_dst_ty.len == 0) return;
            const u = unwrapGrouped(t, expr_n);
            if (t.fullIf(u)) |fif| {
                if (fif.ast.else_expr.unwrap()) |el_n| {
                    try run(alloc_s, t, fif.ast.then_expr, raw_dst_ty, aliases, opaques, eds_out, parseCPtrFn, badElemFn, matchPtrFn, isIntFn, canAnyFn, mapCIntFn, depth + 1);
                    try run(alloc_s, t, el_n, raw_dst_ty, aliases, opaques, eds_out, parseCPtrFn, badElemFn, matchPtrFn, isIntFn, canAnyFn, mapCIntFn, depth + 1);
                    return;
                }
            }
            const sp = nodeSpan(t, expr_n);
            const dst_mapped = mapCIntFn(raw_dst_ty);

            if (matchPtrFn(t, u)) |pc| {
                const arg_s = std.mem.trim(u8, t.getNodeSource(pc.arg_n), " \t\r\n");
                if (std.mem.indexOf(u8, arg_s, "@ptrCast") == null and std.mem.indexOf(u8, arg_s, "@alignCast") == null and canAnyFn(t, pc.arg_n, 0)) {
                    if (try parseCPtrFn(alloc_s, dst_mapped, aliases, opaques, badElemFn)) |cp| {
                        const fn_h: []const u8 = if (cp.is_const) (if (pc.has_align) "c2zCPtrRo" else "c2zCPtrRoRaw") else (if (pc.has_align) "c2zCPtrMut" else "c2zCPtrMutRaw");
                        const tg_h: Tag29 = if (cp.is_const) (if (pc.has_align) .cptr_ro else .cptr_ro_raw) else (if (pc.has_align) .cptr_mut else .cptr_mut_raw);
                        try eds_out.append(alloc_s, .{
                            .edit = .{ .start = sp.start, .end = sp.end, .replacement = try std.fmt.allocPrint(alloc_s, "{s}({s}, {s})", .{ fn_h, cp.elem_expr, arg_s }) },
                            .tag = tg_h,
                        });
                        return;
                    } else if (std.mem.startsWith(u8, dst_mapped, "@TypeOf(") or (std.mem.indexOf(u8, dst_mapped, "[*c]") == null and std.mem.indexOf(u8, dst_mapped, "c_") == null and (std.mem.startsWith(u8, dst_mapped, "*") or std.mem.startsWith(u8, dst_mapped, "?*")))) {
                        const fn_h2: []const u8 = if (pc.has_align) "c2zCastPtr" else "c2zCastPtrRaw";
                        const tg_h2: Tag29 = if (pc.has_align) .cast_ptr else .cast_ptr_raw;
                        try eds_out.append(alloc_s, .{
                            .edit = .{ .start = sp.start, .end = sp.end, .replacement = try std.fmt.allocPrint(alloc_s, "{s}({s}, {s})", .{ fn_h2, dst_mapped, arg_s }) },
                            .tag = tg_h2,
                        });
                        return;
                    }
                }
            }

            var bb: [2]Ast.Node.Index = undefined;
            if (viewBuiltinCall(t, &bb, u)) |bc| {
                if (std.mem.eql(u8, bc.name, "@truncate") and bc.params.len == 1) {
                    const tr_in = unwrapGrouped(t, bc.params[0]);
                    if ((std.mem.startsWith(u8, dst_mapped, "@TypeOf(") or (isIntFn(dst_mapped, aliases) and std.mem.indexOf(u8, dst_mapped, "c_") == null)) and canAnyFn(t, tr_in, 0)) {
                        try eds_out.append(alloc_s, .{
                            .edit = .{ .start = sp.start, .end = sp.end, .replacement = try std.fmt.allocPrint(alloc_s, "c2zTruncInt({s}, {s})", .{ dst_mapped, std.mem.trim(u8, t.getNodeSource(tr_in), " \t\r\n") }) },
                            .tag = .trunc_int,
                        });
                        return;
                    }
                } else if (std.mem.eql(u8, bc.name, "@bitCast") and bc.params.len == 1) {
                    const bc_in = unwrapGrouped(t, bc.params[0]);
                    if ((std.mem.startsWith(u8, dst_mapped, "@TypeOf(") or (std.mem.indexOf(u8, dst_mapped, "[*c]") == null and std.mem.indexOf(u8, dst_mapped, "c_") == null and !std.mem.eql(u8, dst_mapped, "anyopaque"))) and
                        canAnyFn(t, bc_in, 0) and t.nodeTag(bc_in) != .number_literal and t.nodeTag(bc_in) != .negation)
                    {
                        try eds_out.append(alloc_s, .{
                            .edit = .{ .start = sp.start, .end = sp.end, .replacement = try std.fmt.allocPrint(alloc_s, "c2zBitCast({s}, {s})", .{ dst_mapped, std.mem.trim(u8, t.getNodeSource(bc_in), " \t\r\n") }) },
                            .tag = .bit_cast,
                        });
                        return;
                    }
                }
            }
        }
    }.run;

    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const nd: Ast.Node.Index = @enumFromInt(ni);
        const n_sp = nodeSpan(&tree, nd);
        var skip_n = false;
        for (sw_case_ranges.items) |scr| {
            if (n_sp.start < scr.end and n_sp.end > scr.start) {
                skip_n = true;
                break;
            }
        }
        if (!skip_n) {
            for (helper_fn_ranges.items) |hfr| {
                if (n_sp.start >= hfr.start and n_sp.end <= hfr.end) {
                    skip_n = true;
                    break;
                }
            }
        }
        if (skip_n) continue;

        // 1. Shift RHS `@intCast(amt)` -> `c2zShiftAmt(@TypeOf(lhs), amt)` (`0` Audit hits!)
        switch (tree.nodeTag(nd)) {
            .shl, .shr, .assign_shl, .assign_shr => {
                const sl_n, const sr_n = tree.nodeData(nd).node_and_node;
                const usl = unwrapGrouped(&tree, sl_n);
                const lhs_is_lit = (tree.nodeTag(usl) == .number_literal or tree.nodeTag(usl) == .char_literal or
                    (tree.nodeTag(usl) == .negation and tree.nodeTag(unwrapGrouped(&tree, tree.nodeData(usl).node)) == .number_literal));
                if (!lhs_is_lit) {
                    const usr = unwrapGrouped(&tree, sr_n);
                    var bbs: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(&tree, &bbs, usr)) |bcs| {
                        if (std.mem.eql(u8, bcs.name, "@intCast") and bcs.params.len == 1) {
                            var amt_n = unwrapGrouped(&tree, bcs.params[0]);
                            var bba: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(&tree, &bba, amt_n)) |bca| {
                                if (std.mem.eql(u8, bca.name, "@as") and bca.params.len == 2 and isScalarInt29(tree.getNodeSource(bca.params[0]), &raw_aliases)) {
                                    amt_n = unwrapGrouped(&tree, bca.params[1]);
                                }
                            }
                            if (canPassAnytype29(&tree, amt_n, 0)) {
                                const sr_sp = nodeSpan(&tree, sr_n);
                                const lhs_s = std.mem.trim(u8, tree.getNodeSource(usl), " \t\r\n");
                                const amt_s = std.mem.trim(u8, tree.getNodeSource(amt_n), " \t\r\n");
                                try t_eds.append(a, .{
                                    .edit = .{ .start = sr_sp.start, .end = sr_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zShiftAmt(@TypeOf({s}), {s})", .{ lhs_s, amt_s }) },
                                    .tag = .shift_amt,
                                });
                                continue;
                            }
                        }
                    }
                }
            },
            // 2. `for (lo..@intCast(hi))` -> `for (lo..c2zLoopBound(hi))`
            .for_range => {
                const r_lo, const r_hi_opt = tree.nodeData(nd).node_and_opt_node;
                for ([_]?Ast.Node.Index{ r_lo, r_hi_opt.unwrap() }) |end_opt| {
                    if (end_opt) |en_n| {
                        const uen = unwrapGrouped(&tree, en_n);
                        var bbr: [2]Ast.Node.Index = undefined;
                        if (viewBuiltinCall(&tree, &bbr, uen)) |bcr| {
                            if (std.mem.eql(u8, bcr.name, "@intCast") and bcr.params.len == 1) {
                                var bound_in = unwrapGrouped(&tree, bcr.params[0]);
                                var bbr2: [2]Ast.Node.Index = undefined;
                                if (viewBuiltinCall(&tree, &bbr2, bound_in)) |bcr2| {
                                    if (std.mem.eql(u8, bcr2.name, "@as") and bcr2.params.len == 2 and isScalarInt29(tree.getNodeSource(bcr2.params[0]), &raw_aliases)) {
                                        bound_in = unwrapGrouped(&tree, bcr2.params[1]);
                                    }
                                }
                                if (canPassAnytype29(&tree, bound_in, 0)) {
                                    const esp = nodeSpan(&tree, en_n);
                                    try t_eds.append(a, .{
                                        .edit = .{ .start = esp.start, .end = esp.end, .replacement = try std.fmt.allocPrint(a, "c2zLoopBound({s})", .{std.mem.trim(u8, tree.getNodeSource(bound_in), " \t\r\n")}) },
                                        .tag = .loop_bound,
                                    });
                                }
                            }
                        }
                    }
                }
                continue;
            },
            // 3. `lhs ++ @as([M]ElemT, @splat(zero_expr))` -> `lhs ++ ([1]ElemT{zero_expr} ** M)`
            .array_cat => {
                _, const acr_n = tree.nodeData(nd).node_and_node;
                const uacr = unwrapGrouped(&tree, acr_n);
                var bb_ac: [2]Ast.Node.Index = undefined;
                if (viewBuiltinCall(&tree, &bb_ac, uacr)) |bc_ac| {
                    if (std.mem.eql(u8, bc_ac.name, "@as") and bc_ac.params.len == 2) {
                        const arr_ts = std.mem.trim(u8, tree.getNodeSource(bc_ac.params[0]), " \t\r\n");
                        if (arr_ts.len > 3 and arr_ts[0] == '[' and !std.mem.startsWith(u8, arr_ts, "[*") and !std.mem.startsWith(u8, arr_ts, "[]") and std.mem.indexOf(u8, arr_ts, "c_") == null and std.mem.indexOf(u8, arr_ts, "[*c]") == null) {
                            if (std.mem.indexOfScalar(u8, arr_ts, ']')) |rb_ac| {
                                const m_str = std.mem.trim(u8, arr_ts[1..rb_ac], " \t\r\n");
                                const el_str = std.mem.trim(u8, arr_ts[rb_ac + 1 ..], " \t\r\n");
                                if (std.fmt.parseInt(usize, m_str, 10) catch null) |m_cnt| {
                                    if (m_cnt >= 1 and m_cnt <= 64 and el_str.len > 0) {
                                        var bb_sp: [2]Ast.Node.Index = undefined;
                                        if (viewBuiltinCall(&tree, &bb_sp, unwrapGrouped(&tree, bc_ac.params[1]))) |bc_sp| {
                                            if (std.mem.eql(u8, bc_sp.name, "@splat") and bc_sp.params.len == 1) {
                                                const z_s = std.mem.trim(u8, tree.getNodeSource(bc_sp.params[0]), " \t\r\n");
                                                const acr_sp = nodeSpan(&tree, acr_n);
                                                try t_eds.append(a, .{
                                                    .edit = .{ .start = acr_sp.start, .end = acr_sp.end, .replacement = try std.fmt.allocPrint(a, "([1]{s}{{ {s} }} ** {d})", .{ el_str, z_s, m_cnt }) },
                                                    .tag = .none,
                                                });
                                                continue;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            },
            else => {},
        }

        // 4. Typed `var_decl` (`if`/`else` branches + root `const`/`var` float literal peels)
        if (tree.fullVarDecl(nd)) |vd_s| {
            if (vd_s.ast.align_node == .none) {
                if (vd_s.ast.type_node.unwrap()) |tn_s| {
                    if (vd_s.ast.init_node.unwrap()) |in_s| {
                        const raw_vt = std.mem.trim(u8, tree.getNodeSource(tn_s), " \t\r\n");
                        const norm_vt = c25NormTypeStr(raw_vt, &raw_aliases);
                        const u_ins = unwrapGrouped(&tree, in_s);
                        if (std.mem.eql(u8, norm_vt, "f32") or std.mem.eql(u8, norm_vt, "f64")) {
                            var bb_fl: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(&tree, &bb_fl, u_ins)) |bc_fl| {
                                if (bc_fl.params.len == 1 and std.mem.eql(u8, bc_fl.name, "@floatCast")) {
                                    var bb_fl2: [2]Ast.Node.Index = undefined;
                                    if (viewBuiltinCall(&tree, &bb_fl2, unwrapGrouped(&tree, bc_fl.params[0]))) |bc_fl2| {
                                        if (bc_fl2.params.len == 2 and std.mem.eql(u8, bc_fl2.name, "@as")) {
                                            const fl_lit = unwrapGrouped(&tree, bc_fl2.params[1]);
                                            if (tree.nodeTag(fl_lit) == .number_literal) {
                                                const fl_str = std.mem.trim(u8, tree.getNodeSource(fl_lit), " \t\r\n");
                                                if (std.mem.indexOfScalar(u8, fl_str, '.') != null and !std.mem.startsWith(u8, fl_str, "0x")) {
                                                    const isp = nodeSpan(&tree, in_s);
                                                    try t_eds.append(a, .{ .edit = .{ .start = isp.start, .end = isp.end, .replacement = fl_str }, .tag = .none });
                                                    continue;
                                                }
                                            }
                                        }
                                    }
                                } else if (bc_fl.params.len == 1 and std.mem.eql(u8, bc_fl.name, "@floatFromInt")) {
                                    var bb_fi: [2]Ast.Node.Index = undefined;
                                    if (viewBuiltinCall(&tree, &bb_fi, unwrapGrouped(&tree, bc_fl.params[0]))) |bc_fi| {
                                        if (bc_fi.params.len == 2 and std.mem.eql(u8, bc_fi.name, "@as")) {
                                            const il_n = unwrapGrouped(&tree, bc_fi.params[1]);
                                            if (tree.nodeTag(il_n) == .number_literal) {
                                                if (std.fmt.parseInt(i64, std.mem.trim(u8, tree.getNodeSource(il_n), " \t\r\n"), 0) catch null) |iv_f| {
                                                    if (iv_f >= -16777216 and iv_f <= 16777216) {
                                                        const isp = nodeSpan(&tree, in_s);
                                                        try t_eds.append(a, .{ .edit = .{ .start = isp.start, .end = isp.end, .replacement = try std.fmt.allocPrint(a, "{d}.0", .{iv_f}) }, .tag = .none });
                                                        continue;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        try lowerSinkExprRec(a, &tree, in_s, raw_vt, &raw_aliases, &opaque_types, &t_eds, parseCPtr29, isBadCPtrElem29, matchPtrChain29, isScalarInt29, canPassAnytype29, mapFixedCInt29, 0);
                    }
                }
            }
        }

        // 5. Assignments (`lhs = ...`, `lhs += ...`, `lhs -= ...`, `lhs |= ...`) with `@TypeOf(lhs)` sink propagation
        switch (tree.nodeTag(nd)) {
            .assign, .assign_add, .assign_sub, .assign_bit_or, .assign_bit_and, .assign_bit_xor, .assign_add_wrap, .assign_sub_wrap => {
                const al_n, const ar_n = tree.nodeData(nd).node_and_node;
                if (isPureLval29(&tree, al_n, 0)) {
                    const lhs_s = std.mem.trim(u8, tree.getNodeSource(al_n), " \t\r\n");
                    if (!std.mem.eql(u8, lhs_s, "_")) {
                        const ty_of_lhs = try std.fmt.allocPrint(a, "@TypeOf({s})", .{lhs_s});
                        try lowerSinkExprRec(a, &tree, ar_n, ty_of_lhs, &raw_aliases, &opaque_types, &t_eds, parseCPtr29, isBadCPtrElem29, matchPtrChain29, isScalarInt29, canPassAnytype29, mapFixedCInt29, 0);
                    }
                }
            },
            // 6. Direct calls + Function-pointer `.?(...)` calls
            .call, .call_comma, .call_one, .call_one_comma => {
                var cbc2: [1]Ast.Node.Index = undefined;
                if (tree.fullCall(&cbc2, nd)) |fcc2| {
                    var opt_ptys: ?[]const []const u8 = node_fn_ptr_params.get(@intFromEnum(nd));
                    const ufn2 = unwrapGrouped(&tree, fcc2.ast.fn_expr);
                    if (opt_ptys == null and tree.nodeTag(ufn2) == .identifier) {
                        const fnm2 = tree.getNodeSource(ufn2);
                        if (!variadic_fns.contains(fnm2) and !std.mem.startsWith(u8, fnm2, "c2z")) {
                            opt_ptys = fn_param_tys.get(fnm2);
                        }
                    }
                    if (opt_ptys) |ptys2| {
                        for (fcc2.ast.params, 0..) |pa2, pi2| {
                            if (pi2 >= ptys2.len) break;
                            const dst_p = std.mem.trim(u8, ptys2[pi2], " \t\r\n");
                            if (dst_p.len > 0 and std.mem.indexOf(u8, dst_p, "anytype") == null) {
                                try lowerSinkExprRec(a, &tree, pa2, dst_p, &raw_aliases, &opaque_types, &t_eds, parseCPtr29, isBadCPtrElem29, matchPtrChain29, isScalarInt29, canPassAnytype29, mapFixedCInt29, 0);
                            }
                        }
                    }
                }
            },
            else => {},
        }

        // 7. Typed struct init `StructT{ .f = @floatFromInt(@as(i32, 0)) / @ptrCast(...) }`
        {
            var sib29: [2]Ast.Node.Index = undefined;
            if (tree.fullStructInit(&sib29, nd)) |si29| {
                if (si29.ast.type_expr.unwrap()) |ste29| {
                    const st_nm = c25NormTypeStr(tree.getNodeSource(ste29), &raw_aliases);
                    for (si29.ast.fields) |fin29| {
                        const fft = tree.firstToken(fin29);
                        if (fft >= 2 and tree.tokenTag(fft - 1) == .equal and tree.tokenTag(fft - 2) == .identifier) {
                            const fnm29 = tree.tokenSlice(fft - 2);
                            const fty_opt = named_struct_fields.get(try std.fmt.allocPrint(a, "{s}\x00{s}", .{ st_nm, fnm29 })) orelse struct_field_tys.get(fnm29);
                            if (fty_opt) |fty_s| {
                                if (fty_s.len > 0) {
                                    const n_fty = c25NormTypeStr(fty_s, &raw_aliases);
                                    const u_fin = unwrapGrouped(&tree, fin29);
                                    if (std.mem.eql(u8, n_fty, "f32") or std.mem.eql(u8, n_fty, "f64")) {
                                        var bbfi: [2]Ast.Node.Index = undefined;
                                        if (viewBuiltinCall(&tree, &bbfi, u_fin)) |bcfi| {
                                            if (bcfi.params.len == 1 and std.mem.eql(u8, bcfi.name, "@floatFromInt")) {
                                                var bbfi2: [2]Ast.Node.Index = undefined;
                                                if (viewBuiltinCall(&tree, &bbfi2, unwrapGrouped(&tree, bcfi.params[0]))) |bcfi2| {
                                                    if (bcfi2.params.len == 2 and std.mem.eql(u8, bcfi2.name, "@as")) {
                                                        const il29 = unwrapGrouped(&tree, bcfi2.params[1]);
                                                        if (tree.nodeTag(il29) == .number_literal) {
                                                            if (std.fmt.parseInt(i64, std.mem.trim(u8, tree.getNodeSource(il29), " \t\r\n"), 0) catch null) |iv29| {
                                                                if (iv29 >= -16777216 and iv29 <= 16777216) {
                                                                    const fsp = nodeSpan(&tree, fin29);
                                                                    try t_eds.append(a, .{ .edit = .{ .start = fsp.start, .end = fsp.end, .replacement = try std.fmt.allocPrint(a, "{d}.0", .{iv29}) }, .tag = .none });
                                                                    continue;
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    try lowerSinkExprRec(a, &tree, fin29, fty_s, &raw_aliases, &opaque_types, &t_eds, parseCPtr29, isBadCPtrElem29, matchPtrChain29, isScalarInt29, canPassAnytype29, mapFixedCInt29, 0);
                                }
                            }
                        }
                    }
                }
            }
        }

        // 8. Builtins: `@as(IntT, @intCast(@intFromPtr(p)))` -> `c2zPtrAddrAs(IntT, p)`, bare `@intFromPtr(p)`, and top-level `@as(ScalarT, expr)` -> `c2zTo`
        var bb29: [2]Ast.Node.Index = undefined;
        if (viewBuiltinCall(&tree, &bb29, nd)) |bc29| {
            if (std.mem.eql(u8, bc29.name, "@as") and bc29.params.len == 2) {
                const raw_dst = std.mem.trim(u8, tree.getNodeSource(bc29.params[0]), " \t\r\n");
                const mapped_dst = mapFixedCInt29(raw_dst);
                const u_val = unwrapGrouped(&tree, bc29.params[1]);

                // 8A. `@as(IntT, @intCast(@intFromPtr(p)))` -> `c2zPtrAddrAs(MappedDst, p)` (`3 -> 0` hits!)
                if (isScalarInt29(mapped_dst, &raw_aliases) and (std.mem.indexOf(u8, mapped_dst, "c_") == null or std.mem.eql(u8, mapped_dst, "c_ulong") or std.mem.eql(u8, mapped_dst, "c_long"))) {
                    var bb_ic: [2]Ast.Node.Index = undefined;
                    if (viewBuiltinCall(&tree, &bb_ic, u_val)) |bc_ic| {
                        if (std.mem.eql(u8, bc_ic.name, "@intCast") and bc_ic.params.len == 1) {
                            var bb_ip: [2]Ast.Node.Index = undefined;
                            if (viewBuiltinCall(&tree, &bb_ip, unwrapGrouped(&tree, bc_ic.params[0]))) |bc_ip| {
                                if (std.mem.eql(u8, bc_ip.name, "@intFromPtr") and bc_ip.params.len == 1 and canPassAnytype29(&tree, bc_ip.params[0], 0)) {
                                    const p_str = std.mem.trim(u8, tree.getNodeSource(bc_ip.params[0]), " \t\r\n");
                                    try t_eds.append(a, .{
                                        .edit = .{ .start = n_sp.start, .end = n_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zPtrAddrAs({s}, {s})", .{ mapped_dst, p_str }) },
                                        .tag = .ptr_addr_combo,
                                    });
                                    continue;
                                }
                            }
                        }
                    }
                }

                // 8B. `@as(ScalarT, expr)` anywhere (including root const/var & struct defaults) -> `c2zTo(MappedDst, expr)`
                const allow_cl = std.mem.eql(u8, mapped_dst, "c_long") or std.mem.eql(u8, mapped_dst, "c_ulong");
                if (std.mem.indexOf(u8, mapped_dst, "[*c]") == null and (std.mem.indexOf(u8, mapped_dst, "c_") == null or allow_cl)) {
                    const norm_d = c25NormTypeStr(mapped_dst, &raw_aliases);
                    const ok_sc = isScalarInt29(norm_d, &raw_aliases) or std.mem.eql(u8, norm_d, "f32") or std.mem.eql(u8, norm_d, "f64") or std.mem.eql(u8, norm_d, "bool");
                    if (ok_sc and canPassAnytype29(&tree, u_val, 0)) {
                        try t_eds.append(a, .{
                            .edit = .{ .start = n_sp.start, .end = n_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zTo({s}, {s})", .{ mapped_dst, std.mem.trim(u8, tree.getNodeSource(u_val), " \t\r\n") }) },
                            .tag = .c2z_to,
                        });
                        continue;
                    }
                }
            } else if (std.mem.eql(u8, bc29.name, "@intFromPtr") and bc29.params.len == 1) {
                const p_arg = unwrapGrouped(&tree, bc29.params[0]);
                // Skip `@intFromPtr(&@as(*allowzero ...))` offsetof idioms (`allowzero` cannot bind clean anytype if invalid)
                const pa_s = std.mem.trim(u8, tree.getNodeSource(p_arg), " \t\r\n");
                if (std.mem.indexOf(u8, pa_s, "allowzero") == null and canPassAnytype29(&tree, p_arg, 0) and tree.nodeTag(p_arg) != .string_literal) {
                    try t_eds.append(a, .{
                        .edit = .{ .start = n_sp.start, .end = n_sp.end, .replacement = try std.fmt.allocPrint(a, "c2zPtrAddrAs(usize, {s})", .{pa_s}) },
                        .tag = .ptr_addr_single,
                    });
                }
            }
        }
    }

    if (t_eds.items.len == 0) return null;
    std.mem.sort(TaggedEdit29, t_eds.items, {}, struct {
        fn less(_: void, lhs: TaggedEdit29, rhs: TaggedEdit29) bool {
            if (lhs.edit.start != rhs.edit.start) return lhs.edit.start < rhs.edit.start;
            if (lhs.edit.end != rhs.edit.end) return lhs.edit.end > rhs.edit.end;
            return @intFromEnum(lhs.tag) < @intFromEnum(rhs.tag);
        }
    }.less);

    const N_TAGS: usize = 14;
    var disj: std.ArrayListUnmanaged(TaggedEdit29) = .empty;
    var counts: [N_TAGS]usize = @splat(0);
    var last_end: usize = 0;
    for (t_eds.items) |te| {
        if (te.edit.start >= last_end and te.edit.end > te.edit.start) {
            try disj.append(a, te);
            counts[@intFromEnum(te.tag)] += 1;
            last_end = te.edit.end;
        }
    }
    if (disj.items.len == 0) return null;

    const total_ptr_addr = counts[@intFromEnum(Tag29.ptr_addr_combo)] + counts[@intFromEnum(Tag29.ptr_addr_single)];
    const ptr_addr_enabled = (counts[@intFromEnum(Tag29.ptr_addr_combo)] >= 1) or (total_ptr_addr >= 2) or (std.mem.indexOf(u8, src_z, "fn c2zPtrAddrAs(") != null);

    var final_eds: std.ArrayListUnmanaged(SpanEdit) = .empty;
    var used: [N_TAGS]bool = @splat(false);
    for (disj.items) |te| {
        const c = counts[@intFromEnum(te.tag)];
        const en = switch (te.tag) {
            .none, .shift_amt, .loop_bound, .c2z_to, .trunc_int, .cptr_mut, .cptr_ro, .cptr_mut_raw, .cptr_ro_raw => c >= 1,
            .ptr_addr_combo, .ptr_addr_single => ptr_addr_enabled,
            .cast_ptr => c >= 2 or std.mem.indexOf(u8, src_z, "fn c2zCastPtr(") != null,
            .cast_ptr_raw => c >= 2 or std.mem.indexOf(u8, src_z, "fn c2zCastPtrRaw(") != null,
            .bit_cast => c >= 2 or std.mem.indexOf(u8, src_z, "fn c2zBitCast(") != null,
        };
        if (en) {
            try final_eds.append(a, te.edit);
            used[@intFromEnum(te.tag)] = true;
        }
    }
    if (final_eds.items.len == 0) return null;

    const body_out = (try renderWithSpanEdits(gpa, src_z, &.{}, final_eds.items)) orelse return null;
    defer gpa.free(body_out);

    var hdr: std.ArrayListUnmanaged(u8) = .empty;
    const any_cptr = used[@intFromEnum(Tag29.cptr_mut)] or used[@intFromEnum(Tag29.cptr_ro)] or used[@intFromEnum(Tag29.cptr_mut_raw)] or used[@intFromEnum(Tag29.cptr_ro_raw)];
    if (any_cptr and std.mem.indexOf(u8, body_out, "fn C2zCPtr(") == null) {
        try hdr.appendSlice(a, "pub fn C2zCPtr(comptime T: type) type {\n    @setEvalBranchQuota(1000000);\n    return @Pointer(.c, .{ .@\"align\" = @alignOf(T) }, T, null);\n}\n");
    }
    if (any_cptr and std.mem.indexOf(u8, body_out, "fn C2zCPtrConst(") == null) {
        try hdr.appendSlice(a, "pub fn C2zCPtrConst(comptime T: type) type {\n    @setEvalBranchQuota(1000000);\n    return @Pointer(.c, .{ .@\"const\" = true, .@\"align\" = @alignOf(T) }, T, null);\n}\n");
    }
    if (used[@intFromEnum(Tag29.cptr_mut)] and std.mem.indexOf(u8, body_out, "fn c2zCPtrMut(") == null) {
        try hdr.appendSlice(a, "inline fn c2zCPtrMut(comptime T: type, p: anytype) C2zCPtr(T) {\n    return @ptrCast(@alignCast(p));\n}\n");
    }
    if (used[@intFromEnum(Tag29.cptr_ro)] and std.mem.indexOf(u8, body_out, "fn c2zCPtrRo(") == null) {
        try hdr.appendSlice(a, "inline fn c2zCPtrRo(comptime T: type, p: anytype) C2zCPtrConst(T) {\n    return @ptrCast(@alignCast(p));\n}\n");
    }
    if (used[@intFromEnum(Tag29.cptr_mut_raw)] and std.mem.indexOf(u8, body_out, "fn c2zCPtrMutRaw(") == null) {
        try hdr.appendSlice(a, "inline fn c2zCPtrMutRaw(comptime T: type, p: anytype) C2zCPtr(T) {\n    return @ptrCast(p);\n}\n");
    }
    if (used[@intFromEnum(Tag29.cptr_ro_raw)] and std.mem.indexOf(u8, body_out, "fn c2zCPtrRoRaw(") == null) {
        try hdr.appendSlice(a, "inline fn c2zCPtrRoRaw(comptime T: type, p: anytype) C2zCPtrConst(T) {\n    return @ptrCast(p);\n}\n");
    }
    if (used[@intFromEnum(Tag29.cast_ptr)] and std.mem.indexOf(u8, body_out, "fn c2zCastPtr(") == null) {
        try hdr.appendSlice(a, "inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT {\n    return @ptrCast(@alignCast(p));\n}\n");
    }
    if (used[@intFromEnum(Tag29.cast_ptr_raw)] and std.mem.indexOf(u8, body_out, "fn c2zCastPtrRaw(") == null) {
        try hdr.appendSlice(a, "inline fn c2zCastPtrRaw(comptime DstT: type, p: anytype) DstT {\n    return @ptrCast(p);\n}\n");
    }
    if (used[@intFromEnum(Tag29.bit_cast)] and std.mem.indexOf(u8, body_out, "fn c2zBitCast(") == null) {
        try hdr.appendSlice(a, "inline fn c2zBitCast(comptime T: type, v: anytype) T {\n    return @bitCast(v);\n}\n");
    }
    if (used[@intFromEnum(Tag29.c2z_to)] and std.mem.indexOf(u8, body_out, "fn c2zTo(") == null) {
        try hdr.appendSlice(a, "inline fn c2zTo(comptime T: type, v: anytype) T {\n    return v;\n}\n");
    }
    if (used[@intFromEnum(Tag29.shift_amt)] and std.mem.indexOf(u8, body_out, "fn c2zShiftAmt(") == null) {
        try hdr.appendSlice(a, "inline fn c2zShiftAmt(comptime LhsT: type, amt: anytype) @import(\"std\").math.Log2Int(LhsT) {\n    return (@import(\"std\").math.cast(@import(\"std\").math.Log2Int(LhsT), amt)).?;\n}\n");
    }
    if (used[@intFromEnum(Tag29.loop_bound)] and std.mem.indexOf(u8, body_out, "fn c2zLoopBound(") == null) {
        try hdr.appendSlice(a, "inline fn c2zLoopBound(n: anytype) usize {\n    return @import(\"std\").math.cast(usize, n) orelse 0;\n}\n");
    }
    if ((used[@intFromEnum(Tag29.ptr_addr_combo)] or used[@intFromEnum(Tag29.ptr_addr_single)]) and std.mem.indexOf(u8, body_out, "fn c2zPtrAddrAs(") == null) {
        try hdr.appendSlice(a, "inline fn c2zPtrAddrAs(comptime DstT: type, p: anytype) DstT {\n    return if (@TypeOf(p) == @TypeOf(null)) 0 else (@import(\"std\").math.cast(DstT, @intFromPtr(p)) orelse 0);\n}\n");
    }
    if (used[@intFromEnum(Tag29.trunc_int)] and std.mem.indexOf(u8, body_out, "fn c2zTruncInt(") == null) {
        try hdr.appendSlice(
            a,
            "fn c2zTruncInt(comptime DstT: type, v: anytype) DstT {\n" ++
                "    const dstInfo = @typeInfo(DstT).int;\n" ++
                "    const bits = dstInfo.bits;\n" ++
                "    if (comptime bits == 0) return 0;\n" ++
                "    if (comptime bits >= 128) {\n" ++
                "        return if (@import(\"std\").math.cast(DstT, v)) |c2zP| c2zP else ~(@import(\"std\").math.cast(DstT, ~v) orelse 0);\n" ++
                "    }\n" ++
                "    const rawV = if (comptime @typeInfo(@TypeOf(v)) == .@\"enum\") @intFromEnum(v) else if (comptime @typeInfo(@TypeOf(v)) == .bool) c2zB: { const oneB: u1 = 1; const zeroB: u1 = 0; break :c2zB if (v) oneB else zeroB; } else v;\n" ++
                "    const oneI: i128 = 1;\n" ++
                "    const modV: i128 = oneI << bits;\n" ++
                "    const uval: i128 = if (comptime (@typeInfo(@TypeOf(rawV)) == .comptime_int or @typeInfo(@TypeOf(rawV)).int.signedness == .signed)) c2zS: {\n" ++
                "        const wideS: i128 = rawV;\n" ++
                "        break :c2zS @mod(wideS, modV);\n" ++
                "    } else c2zU: {\n" ++
                "        const oneU: u128 = 1;\n" ++
                "        const maskU: u128 = (oneU << bits) - 1;\n" ++
                "        const wideU: u128 = rawV;\n" ++
                "        break :c2zU @import(\"std\").math.cast(i128, wideU & maskU) orelse 0;\n" ++
                "    };\n" ++
                "    const sval: i128 = if (comptime dstInfo.signedness == .signed)\n" ++
                "        (if (uval >= (oneI << (bits - 1))) uval - modV else uval)\n" ++
                "    else\n" ++
                "        uval;\n" ++
                "    return @import(\"std\").math.cast(DstT, sval) orelse 0;\n" ++
                "}\n",
        );
    }

    if (hdr.items.len == 0) return try gpa.dupeSentinel(u8, body_out, 0);
    try hdr.appendSlice(a, body_out);
    return try gpa.dupeSentinel(u8, hdr.items, 0);
}

pub fn peelFloatPromotionSandwichesAndPtrCastsInRam(gpa: Allocator, source_z: [:0]const u8) ![:0]u8 {
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, source_z, 0);
    errdefer gpa.free(cur);

    var pass: usize = 0;
    while (pass < 2) : (pass += 1) {
        if (try c25PeelFloatAndPtrPassOnce(gpa, cur)) |nxt| {
            const same = std.mem.eql(u8, nxt, cur);
            gpa.free(cur);
            cur = nxt;
            if (same) break;
        } else break;
    }
    if (try c26LowerRemainingFloatAsBuiltinsOnce(gpa, cur)) |fnxt| {
        gpa.free(cur);
        cur = fnxt;
    }
    for (0..2) |_| {
        if (try c27PeelByteOffsetPtrSandwichesAndConstFloatsOnce(gpa, cur)) |bnxt| {
            const bsame = std.mem.eql(u8, bnxt, cur);
            gpa.free(cur);
            cur = bnxt;
            if (bsame) break;
        } else break;
    }
    if (try c28FoldSimdPtrCastsAndNarrowWideningOnce(gpa, cur)) |cnxt| {
        gpa.free(cur);
        cur = cnxt;
    }
    for (0..2) |_| {
        if (try c29LowerRemainingBuiltinsAndCastsOnce(gpa, cur)) |c29nxt| {
            const same29 = std.mem.eql(u8, c29nxt, cur);
            gpa.free(cur);
            cur = c29nxt;
            if (same29) break;
        } else break;
    }
    return cur;
}

test "Cycle 25: non-adjacent undefined sink, plain block unwrap, straight-line SSA, f32 sandwich peel, and &arr ptrCast peel" {
    const gpa = std.testing.allocator;

    const sample: [:0]const u8 =
        \\pub const REAL = f64;
        \\pub extern fn scale_exp(elen: i32, e: [*c]REAL, b: REAL, h: [*c]REAL) i32;
        \\pub fn demoKernel(ax: f32, bx: f32, flag: bool) f32 {
        \\    var sr: u32 = undefined;
        \\    _ = &sr;
        \\    var temp_arr: [8]REAL = undefined;
        \\    var h_arr: [16]REAL = undefined;
        \\    _ = scale_exp(8, @as([*c]REAL, @ptrCast(@alignCast(&temp_arr))), 2.0, @ptrCast(@alignCast(&h_arr)));
        \\    {
        \\        var t: u32 = 10;
        \\        t += 5;
        \\        sr = if (flag) t else 0;
        \\    }
        \\    {
        \\        var t: u32 = 20;
        \\        sr += t;
        \\    }
        \\    var out: f32 = @as(f32, @floatCast((@as(f64, ax) * 0.5) + (@as(f64, bx) * 0.25)));
        \\    if (@as(f64, out) < 0.0) {
        \\        return 0.0;
        \\    }
        \\    return out + @as(f32, @floatFromInt(sr));
        \\}
    ;

    const s1 = try sinkNonAdjacentUndefinedAndDemoteInRam(gpa, sample);
    defer gpa.free(s1);
    const s2 = try peelFloatPromotionSandwichesAndPtrCastsInRam(gpa, s1);
    defer gpa.free(s2);

    try std.testing.expect(std.mem.indexOf(u8, s2, "var sr") == null);
    try std.testing.expect(std.mem.indexOf(u8, s2, "@ptrCast") == null);
    try std.testing.expect(std.mem.indexOf(u8, s2, "@floatCast") == null);
    try std.testing.expect(std.mem.indexOf(u8, s2, "&temp_arr") != null);
    try std.testing.expect(std.mem.indexOf(u8, s2, "&h_arr") != null);

    const aud = try audit.auditSource(gpa, s2);
    try std.testing.expectEqual(@as(usize, 0), aud.count(.N05));
    try std.testing.expectEqual(@as(usize, 0), aud.count(.N03));
}


test "Cycle 26: two-branch multi-var SSA, union punning, range/countdown for loops, align(1) alias peel, and c2zFloatFromInt" {
    const gpa = std.testing.allocator;

    const sample: [:0]const u8 =
        \\pub const GLbyte = i8;
        \\pub const GLfloat = f32;
        \\pub fn demoC26(arg_a: i32, arg_b: i32, n: i32, raw_p: ?*anyopaque) f32 {
        \\    const union_pun = extern union { f: f32, i: i32 };
        \\    var u: union_pun = undefined;
        \\    u.i = arg_a;
        \\    var p0 = arg_a;
        \\    var p1 = arg_b;
        \\    if (p1 < p0) {
        \\        const t: i32 = p0;
        \\        p0 = p1;
        \\        p1 = t;
        \\    }
        \\    var acc: i32 = 0;
        \\    var i: i32 = 0;
        \\    while (i < n) : (i += 1) {
        \\        acc += p1 - p0 + i;
        \\    }
        \\    var rem: i32 = 4;
        \\    while (rem > 0) {
        \\        rem -= 1;
        \\        acc += 1;
        \\    }
        \\    const bp: [*c]GLbyte = @ptrCast(@alignCast(raw_p));
        \\    if (@as(?*anyopaque, @ptrCast(@alignCast(bp))) == @as(?*anyopaque, null)) {
        \\        return 0.0;
        \\    }
        \\    return u.f + (@as(GLfloat, @floatFromInt(acc)) * 0.5);
        \\}
    ;

    const s1 = try sinkNonAdjacentUndefinedAndDemoteInRam(gpa, sample);
    defer gpa.free(s1);
    const s2 = try peelFloatPromotionSandwichesAndPtrCastsInRam(gpa, s1);
    defer gpa.free(s2);

    try std.testing.expect(std.mem.indexOf(u8, s2, "var u") == null);
    try std.testing.expect(std.mem.indexOf(u8, s2, "var p0") == null);
    try std.testing.expect(std.mem.indexOf(u8, s2, "var p1") == null);
    try std.testing.expect(std.mem.indexOf(u8, s2, "var i:") == null);
    try std.testing.expect(std.mem.indexOf(u8, s2, "var rem:") == null);
    try std.testing.expect(std.mem.indexOf(u8, s2, "@alignCast") == null);
    try std.testing.expect(std.mem.indexOf(u8, s2, "@as(") == null);

    const aud = try audit.auditSource(gpa, s2);
    try std.testing.expectEqual(@as(usize, 0), aud.count(.N04));
    try std.testing.expectEqual(@as(usize, 0), aud.count(.N13));
    try std.testing.expectEqual(@as(usize, 0), aud.count(.N14));
}


test "Cycle 27: byte-offset pointer sandwich peel, field-array @ptrCast peel, and @intFromFloat / f32 literal folding" {
    const gpa = std.testing.allocator;

    const sample: [:0]const u8 =
        \\pub const GLbyte = i8;
        \\pub const GLuint = u32;
        \\pub const PIXEL = GLuint;
        \\pub const Proxy = extern struct { points: [8]f32 };
        \\pub fn sampleTex(texture: [*c]PIXEL, byte_off: i32, proxy: *const Proxy, f: f32) PIXEL {
        \\    const pts: [*c]const f32 = @ptrCast(@alignCast(&proxy.*.points));
        \\    _ = pts;
        \\    const k: i32 = @as(i32, @intFromFloat(f * @floatCast(@as(f64, 0.577350269189626))));
        \\    return (@as([*c]PIXEL, @ptrCast(@alignCast(@as([*c]GLbyte, @ptrCast(texture)) + byte_off)))).* + @as(u32, @intCast(if (k > 0) k else 0));
        \\}
    ;

    const out = try peelFloatPromotionSandwichesAndPtrCastsInRam(gpa, sample);
    defer gpa.free(out);

    try std.testing.expect(std.mem.indexOf(u8, out, "c2zPtrStepBytes(texture, byte_off).*") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "&proxy.*.points") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "c2zIntFromFloat(i32,") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "@ptrCast") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "@alignCast") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "@floatCast") == null);

    const aud = try audit.auditSource(gpa, out);
    try std.testing.expectEqual(@as(usize, 0), aud.count(.N05));
}


test "Cycle 28: @Pointer(.c) cast lowering, narrow-int comparison peel, c2zTo widening, and pointer-diff folding" {
    const gpa = std.testing.allocator;

    const sample: [:0]const u8 =
        \\pub const fastObjUInt = u32;
        \\pub fn demoC28(ptr: ?*anyopaque, s: [*c]const u8) u32 {
        \\    const sz: fastObjUInt = if (ptr != null) (@as([*c]fastObjUInt, @ptrCast(@alignCast(ptr))) - 2)[0] else 0;
        \\    const cap: fastObjUInt = if (ptr != null) (@as([*c]fastObjUInt, @ptrCast(@alignCast(ptr))) - 2)[1] else 0;
        \\    if ((@as(i32, s[0]) >= '0') and (@as(i32, s[0]) <= '9')) {
        \\        const wide: i32 = (@as(i32, s[0]) << 8) + @as(i32, s[1]);
        \\        return sz + cap + @as(u32, @intCast(wide));
        \\    }
        \\    return sz + cap;
        \\}
    ;

    const out = try peelFloatPromotionSandwichesAndPtrCastsInRam(gpa, sample);
    defer gpa.free(out);

    try std.testing.expect(std.mem.indexOf(u8, out, "c2zCPtrMut(fastObjUInt, ptr)") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "s[0] >= '0'") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "c2zTo(i32, s[0])") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "@as(i32,") == null);

    const aud = try audit.auditSource(gpa, out);
    try std.testing.expectEqual(@as(usize, 1), aud.count(.N02));
    try std.testing.expectEqual(@as(usize, 2), aud.count(.N05));
}


test "Cycle 29: shift @intCast -> c2zShiftAmt, for-range c2zLoopBound, c2zPtrAddrAs, branch/fn-ptr @ptrCast & @truncate lowering, and pub export var guard" {
    const gpa = std.testing.allocator;

    const sample: [:0]const u8 =
        \\pub export var screenwidth: i32 = 0;
        \\pub const PIXEL = u32;
        \\pub const uptrval = usize;
        \\pub const InitCb = ?*const fn (dst: ?*u8, seed: u64) callconv(.c) void;
        \\pub fn demoC29(p0: [*c]PIXEL, p1: [*c]PIXEL, cond: bool, bit_pos: i32, count: i32, cb: InitCb, slot: *u8) u64 {
        \\    var secret: [16]u8 = @splat(0);
        \\    cb.?(@ptrCast(@alignCast(&secret)), 42);
        \\    const chosen: [*c]PIXEL = if (cond) (@ptrCast(@alignCast(p0))) else p1;
        \\    slot.* = @truncate(@as(usize, slot.*) | (@as(usize, 1) << @intCast(bit_pos)));
        \\    var acc: u64 = @as(uptrval, @intCast(@intFromPtr(chosen)));
        \\    for (0..@intCast(count)) |i| {
        \\        acc ^= (@as(u64, 1) << @intCast(bit_pos)) + i;
        \\    }
        \\    return acc;
        \\}
    ;

    const out = try peelFloatPromotionSandwichesAndPtrCastsInRam(gpa, sample);
    defer gpa.free(out);

    try std.testing.expect(std.mem.indexOf(u8, out, "pub export var screenwidth: i32 = 0;") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "c2zShiftAmt(") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "c2zLoopBound(count)") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "c2zPtrAddrAs(uptrval, chosen)") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "c2zTruncInt(@TypeOf(slot.*),") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "@intCast") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "@truncate") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "@as(") == null);

    const aud = try audit.auditSource(gpa, out);
    try std.testing.expectEqual(@as(usize, 0), aud.count(.N03));
    try std.testing.expectEqual(@as(usize, 0), aud.count(.N04));
    try std.testing.expectEqual(@as(usize, 0), aud.count(.N06));
}
