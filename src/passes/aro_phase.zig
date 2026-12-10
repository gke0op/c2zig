//! c_phase1.zig — Pure-Zig 0.17 Phase 1 C Pre-Normalizer for `zig translate-c` (Aro)
//!
//! Resolves the three structural C constructs that Zig 0.17's Aro `translate-c` frontend otherwise
//! demotes to `opaque {}` or `pub extern fn` (`0%` body translation):
//!   1. GNU / C11 Atomics (`#include <stdatomic.h>`, `_Atomic`, `atomic_*`, `__atomic_*`, `__sync_*`)
//!      -> width-polymorphic ISO C11 `_Generic` typed inline shims across all 12 standard C scalar
//!      types and 5 memory orders that `c2zig.zig` upgrades directly into hardware Zig 0.17
//!      `@atomicLoad`, `@atomicStore`, `@atomicRmw`, `@cmpxchgStrong`, `@cmpxchgWeak`, and fences.
//!   2. C Bitfield Structs (`struct S { ... };`, `typedef struct { ... } T;`, and
//!      `typedef struct S { ... } T;`, signed & unsigned `1..64`-bit widths, unnamed `: N` / `: 0`
//!      padding, `p->field` AND `s.field` reads, writes, and compound assignments) -> ABI-packed
//!      `uint32_t` / `uint64_t` storage words with UB-free mask/shift/sign-extend inline helpers.
//!   3. Arbitrary C `goto` Control Flow (both forward error-cleanup `goto fail;` inside nested loops
//!      and backward/forward multi-label state-machine DFAs) -> zero-fallthrough `while (1) { switch (__c2z_pc) }`
//!      dispatchers with automatic top-level local variable hoisting and nested-loop `__c2z_jmp` unwinding.

const std = @import("std");
const Allocator = std.mem.Allocator;

fn isIdentStart(c: u8) bool {
    return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or c == '_';
}

fn isIdentChar(c: u8) bool {
    return isIdentStart(c) or (c >= '0' and c <= '9');
}

fn isSpace(c: u8) bool {
    return c == ' ' or c == '\t' or c == '\r' or c == '\n';
}

fn skipStringOrComment(src: []const u8, idx: usize) usize {
    if (idx >= src.len) return idx;
    if (idx + 1 < src.len and src[idx] == '/' and src[idx + 1] == '/') {
        var i = idx + 2;
        while (i < src.len and src[i] != '\n') : (i += 1) {}
        return i;
    }
    if (idx + 1 < src.len and src[idx] == '/' and src[idx + 1] == '*') {
        var i = idx + 2;
        while (i + 1 < src.len) : (i += 1) {
            if (src[i] == '*' and src[i + 1] == '/') return i + 2;
        }
        return src.len;
    }
    if (src[idx] == '"' or src[idx] == '\'') {
        const q = src[idx];
        var i = idx + 1;
        while (i < src.len) : (i += 1) {
            if (src[i] == '\\' and i + 1 < src.len) {
                i += 1;
                continue;
            }
            if (src[i] == q) return i + 1;
        }
        return src.len;
    }
    return idx;
}

fn findMatchingDelim(src: []const u8, open_pos: usize, open_ch: u8, close_ch: u8) ?usize {
    if (open_pos >= src.len or src[open_pos] != open_ch) return null;
    var depth: usize = 1;
    var i = open_pos + 1;
    while (i < src.len) {
        const next_i = skipStringOrComment(src, i);
        if (next_i > i) {
            i = next_i;
            continue;
        }
        if (src[i] == open_ch) {
            depth += 1;
        } else if (src[i] == close_ch) {
            depth -= 1;
            if (depth == 0) return i;
        }
        i += 1;
    }
    return null;
}

fn splitCallArgs(alloc: Allocator, inside_parens: []const u8) ![]const []const u8 {
    var args: std.ArrayListUnmanaged([]const u8) = .empty;
    var depth_p: usize = 0;
    var depth_b: usize = 0;
    var depth_c: usize = 0;
    var start: usize = 0;
    var i: usize = 0;
    while (i < inside_parens.len) {
        const next_i = skipStringOrComment(inside_parens, i);
        if (next_i > i) {
            i = next_i;
            continue;
        }
        const ch = inside_parens[i];
        if (ch == '(') depth_p += 1 else if (ch == ')' and depth_p > 0) depth_p -= 1 else if (ch == '[') depth_b += 1 else if (ch == ']' and depth_b > 0) depth_b -= 1 else if (ch == '{') depth_c += 1 else if (ch == '}' and depth_c > 0) depth_c -= 1 else if (ch == ',' and depth_p == 0 and depth_b == 0 and depth_c == 0) {
            try args.append(alloc, std.mem.trim(u8, inside_parens[start..i], " \t\r\n"));
            start = i + 1;
        }
        i += 1;
    }
    const tail = std.mem.trim(u8, inside_parens[start..], " \t\r\n");
    if (tail.len > 0) try args.append(alloc, tail);
    return args.toOwnedSlice(alloc);
}

// ============================================================================
// 1. Width-Polymorphic ISO C11 / GNU Atomic Pre-Normalizer
// ============================================================================

const AtomicScalarType = struct {
    c_type: []const u8,
    code: []const u8,
};

// All 12 mutually-distinct ISO C11 standard integer types (never collide in `_Generic` on LP64 or ILP32)
const ATOMIC_SCALAR_TYPES = [_]AtomicScalarType{
    .{ .c_type = "_Bool", .code = "b" },
    .{ .c_type = "char", .code = "c" },
    .{ .c_type = "signed char", .code = "i8" },
    .{ .c_type = "unsigned char", .code = "u8" },
    .{ .c_type = "short", .code = "i16" },
    .{ .c_type = "unsigned short", .code = "u16" },
    .{ .c_type = "int", .code = "i32" },
    .{ .c_type = "unsigned int", .code = "u32" },
    .{ .c_type = "long", .code = "il" },
    .{ .c_type = "unsigned long", .code = "ul" },
    .{ .c_type = "long long", .code = "i64" },
    .{ .c_type = "unsigned long long", .code = "u64" },
};

const MemOrd = enum {
    monotonic,
    acquire,
    release,
    acq_rel,
    seq_cst,

    fn tag(self: MemOrd) []const u8 {
        return switch (self) {
            .monotonic => "mon",
            .acquire => "acq",
            .release => "rel",
            .acq_rel => "ar",
            .seq_cst => "sc",
        };
    }
};

fn parseCMemOrder(raw_arg: []const u8, default_ord: MemOrd) MemOrd {
    const s = std.mem.trim(u8, raw_arg, " \t\r\n()");
    if (std.mem.indexOf(u8, s, "RELAXED") != null or std.mem.indexOf(u8, s, "relaxed") != null or std.mem.eql(u8, s, "0")) return .monotonic;
    if (std.mem.indexOf(u8, s, "ACQ_REL") != null or std.mem.indexOf(u8, s, "acq_rel") != null or std.mem.eql(u8, s, "4")) return .acq_rel;
    if (std.mem.indexOf(u8, s, "ACQUIRE") != null or std.mem.indexOf(u8, s, "CONSUME") != null or
        std.mem.indexOf(u8, s, "acquire") != null or std.mem.indexOf(u8, s, "consume") != null or
        std.mem.eql(u8, s, "1") or std.mem.eql(u8, s, "2")) return .acquire;
    if (std.mem.indexOf(u8, s, "RELEASE") != null or std.mem.indexOf(u8, s, "release") != null or std.mem.eql(u8, s, "3")) return .release;
    if (std.mem.indexOf(u8, s, "SEQ_CST") != null or std.mem.indexOf(u8, s, "seq_cst") != null or std.mem.eql(u8, s, "5")) return .seq_cst;
    return default_ord;
}

const AtomicOpKind = enum {
    load,
    store,
    xchg,
    add,
    sub,
    bit_and,
    bit_or,
    bit_xor,
    nand,
    addf,
    subf,
    andf,
    orf,
    xorf,
    cas,
    casw,
    bcas,
    vcas,
    fence,
    sfence,

    fn name(self: AtomicOpKind) []const u8 {
        return switch (self) {
            .load => "load",
            .store => "store",
            .xchg => "xchg",
            .add => "add",
            .sub => "sub",
            .bit_and => "and",
            .bit_or => "or",
            .bit_xor => "xor",
            .nand => "nand",
            .addf => "addf",
            .subf => "subf",
            .andf => "andf",
            .orf => "orf",
            .xorf => "xorf",
            .cas => "cas",
            .casw => "casw",
            .bcas => "bcas",
            .vcas => "vcas",
            .fence => "fence",
            .sfence => "sfence",
        };
    }
};

const AtomicComboKey = struct {
    op: AtomicOpKind,
    ord: MemOrd,
};

fn recordCombo(alloc: Allocator, list: *std.ArrayListUnmanaged(AtomicComboKey), key: AtomicComboKey) !void {
    for (list.items) |it| {
        if (it.op == key.op and it.ord == key.ord) return;
    }
    try list.append(alloc, key);
}

fn emitAtomicShimGroup(alloc: Allocator, buf: *std.ArrayListUnmanaged(u8), key: AtomicComboKey) !void {
    const op_s = key.op.name();
    const ord_s = key.ord.tag();

    if (key.op == .fence or key.op == .sfence) {
        try buf.appendSlice(alloc, try std.fmt.allocPrint(
            alloc,
            "static inline void __c2z_atm_{s}_void_{s}(void) {{}}\n",
            .{ op_s, ord_s },
        ));
        return;
    }

    for (ATOMIC_SCALAR_TYPES) |st| {
        const fn_base = try std.fmt.allocPrint(alloc, "__c2z_atm_{s}_{s}_{s}", .{ op_s, st.code, ord_s });
        switch (key.op) {
            .load => try buf.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "static inline {s} {s}(const volatile {s} *__p) {{ return *__p; }}\n",
                .{ st.c_type, fn_base, st.c_type },
            )),
            .store => try buf.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "static inline void {s}(volatile {s} *__p, {s} __v) {{ *__p = __v; }}\n",
                .{ fn_base, st.c_type, st.c_type },
            )),
            .xchg => try buf.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "static inline {s} {s}(volatile {s} *__p, {s} __v) {{ {s} __o = *__p; *__p = __v; return __o; }}\n",
                .{ st.c_type, fn_base, st.c_type, st.c_type, st.c_type },
            )),
            .add, .sub, .bit_and, .bit_or, .bit_xor, .nand => {
                const c_op = switch (key.op) {
                    .add => "+",
                    .sub => "-",
                    .bit_and => "&",
                    .bit_or => "|",
                    .bit_xor => "^",
                    .nand => "&",
                    else => unreachable,
                };
                const inv = if (key.op == .nand) "~" else "";
                try buf.appendSlice(alloc, try std.fmt.allocPrint(
                    alloc,
                    "static inline {s} {s}(volatile {s} *__p, {s} __v) {{ {s} __o = *__p; *__p = ({s}){s}(__o {s} __v); return __o; }}\n",
                    .{ st.c_type, fn_base, st.c_type, st.c_type, st.c_type, st.c_type, inv, c_op },
                ));
            },
            .addf, .subf, .andf, .orf, .xorf => {
                const c_op = switch (key.op) {
                    .addf => "+",
                    .subf => "-",
                    .andf => "&",
                    .orf => "|",
                    .xorf => "^",
                    else => unreachable,
                };
                try buf.appendSlice(alloc, try std.fmt.allocPrint(
                    alloc,
                    "static inline {s} {s}(volatile {s} *__p, {s} __v) {{ {s} __n = ({s})(*__p {s} __v); *__p = __n; return __n; }}\n",
                    .{ st.c_type, fn_base, st.c_type, st.c_type, st.c_type, st.c_type, c_op },
                ));
            },
            .cas, .casw => try buf.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "static inline _Bool {s}(volatile {s} *__p, {s} *__exp, {s} __des) {{ if (*__p == *__exp) {{ *__p = __des; return 1; }} *__exp = *__p; return 0; }}\n",
                .{ fn_base, st.c_type, st.c_type, st.c_type },
            )),
            .bcas => try buf.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "static inline _Bool {s}(volatile {s} *__p, {s} __old, {s} __des) {{ if (*__p == __old) {{ *__p = __des; return 1; }} return 0; }}\n",
                .{ fn_base, st.c_type, st.c_type, st.c_type },
            )),
            .vcas => try buf.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "static inline {s} {s}(volatile {s} *__p, {s} __old, {s} __des) {{ {s} __c = *__p; if (__c == __old) *__p = __des; return __c; }}\n",
                .{ st.c_type, fn_base, st.c_type, st.c_type, st.c_type, st.c_type },
            )),
            .fence, .sfence => unreachable,
        }
    }

    const macro_name = try std.fmt.allocPrint(alloc, "__C2Z_GEN_{s}_{s}", .{ op_s, ord_s });
    var assoc_buf: std.ArrayListUnmanaged(u8) = .empty;
    for (ATOMIC_SCALAR_TYPES, 0..) |st, idx| {
        const comma = if (idx + 1 < ATOMIC_SCALAR_TYPES.len) ", " else "";
        try assoc_buf.appendSlice(alloc, try std.fmt.allocPrint(
            alloc,
            "{s}: __c2z_atm_{s}_{s}_{s}{s}",
            .{ st.c_type, op_s, st.code, ord_s, comma },
        ));
    }

    switch (key.op) {
        .load => try buf.appendSlice(alloc, try std.fmt.allocPrint(
            alloc,
            "#define {s}(__p) _Generic(*(__p), {s})(__p)\n",
            .{ macro_name, assoc_buf.items },
        )),
        .store, .xchg, .add, .sub, .bit_and, .bit_or, .bit_xor, .nand, .addf, .subf, .andf, .orf, .xorf => try buf.appendSlice(alloc, try std.fmt.allocPrint(
            alloc,
            "#define {s}(__p, __v) _Generic(*(__p), {s})((__p), (__v))\n",
            .{ macro_name, assoc_buf.items },
        )),
        .cas, .casw, .bcas, .vcas => try buf.appendSlice(alloc, try std.fmt.allocPrint(
            alloc,
            "#define {s}(__p, __a, __b) _Generic(*(__p), {s})((__p), (__a), (__b))\n",
            .{ macro_name, assoc_buf.items },
        )),
        .fence, .sfence => unreachable,
    }
}

const STDATOMIC_TYPEDEF_PREAMBLE =
    \\typedef _Bool __c2z_atomic_bool;
    \\typedef char __c2z_atomic_char;
    \\typedef signed char __c2z_atomic_schar;
    \\typedef unsigned char __c2z_atomic_uchar;
    \\typedef short __c2z_atomic_short;
    \\typedef unsigned short __c2z_atomic_ushort;
    \\typedef int __c2z_atomic_int;
    \\typedef unsigned int __c2z_atomic_uint;
    \\typedef long __c2z_atomic_long;
    \\typedef unsigned long __c2z_atomic_ulong;
    \\typedef long long __c2z_atomic_llong;
    \\typedef unsigned long long __c2z_atomic_ullong;
    \\typedef unsigned char __c2z_atomic_flag;
    \\#ifndef ATOMIC_VAR_INIT
    \\#define ATOMIC_VAR_INIT(v) (v)
    \\#endif
    \\#ifndef ATOMIC_FLAG_INIT
    \\#define ATOMIC_FLAG_INIT 0
    \\#endif
    \\
;

fn mapStdatomicAlias(ident: []const u8) ?[]const u8 {
    if (std.mem.eql(u8, ident, "atomic_bool")) return "__c2z_atomic_bool";
    if (std.mem.eql(u8, ident, "atomic_char")) return "__c2z_atomic_char";
    if (std.mem.eql(u8, ident, "atomic_schar")) return "__c2z_atomic_schar";
    if (std.mem.eql(u8, ident, "atomic_uchar")) return "__c2z_atomic_uchar";
    if (std.mem.eql(u8, ident, "atomic_short")) return "__c2z_atomic_short";
    if (std.mem.eql(u8, ident, "atomic_ushort")) return "__c2z_atomic_ushort";
    if (std.mem.eql(u8, ident, "atomic_int") or std.mem.eql(u8, ident, "atomic_int_fast32_t") or std.mem.eql(u8, ident, "atomic_int_least32_t")) return "__c2z_atomic_int";
    if (std.mem.eql(u8, ident, "atomic_uint") or std.mem.eql(u8, ident, "atomic_uint_fast32_t") or std.mem.eql(u8, ident, "atomic_uint_least32_t")) return "__c2z_atomic_uint";
    if (std.mem.eql(u8, ident, "atomic_long") or std.mem.eql(u8, ident, "atomic_ptrdiff_t") or std.mem.eql(u8, ident, "atomic_intptr_t")) return "__c2z_atomic_long";
    if (std.mem.eql(u8, ident, "atomic_ulong") or std.mem.eql(u8, ident, "atomic_size_t") or std.mem.eql(u8, ident, "atomic_uintptr_t")) return "__c2z_atomic_ulong";
    if (std.mem.eql(u8, ident, "atomic_llong") or std.mem.eql(u8, ident, "atomic_intmax_t") or std.mem.eql(u8, ident, "atomic_int_fast64_t")) return "__c2z_atomic_llong";
    if (std.mem.eql(u8, ident, "atomic_ullong") or std.mem.eql(u8, ident, "atomic_uintmax_t") or std.mem.eql(u8, ident, "atomic_uint_fast64_t")) return "__c2z_atomic_ullong";
    if (std.mem.eql(u8, ident, "atomic_flag")) return "__c2z_atomic_flag";
    return null;
}

fn classifyAtomicCall(ident: []const u8, args: []const []const u8) ?struct { key: AtomicComboKey, arg_count: u8 } {
    // 1. Loads
    if ((std.mem.eql(u8, ident, "__atomic_load_n") or std.mem.eql(u8, ident, "atomic_load_explicit")) and args.len >= 2)
        return .{ .key = .{ .op = .load, .ord = parseCMemOrder(args[1], .seq_cst) }, .arg_count = 1 };
    if (std.mem.eql(u8, ident, "atomic_load") and args.len >= 1)
        return .{ .key = .{ .op = .load, .ord = .seq_cst }, .arg_count = 1 };

    // 2. Stores
    if ((std.mem.eql(u8, ident, "__atomic_store_n") or std.mem.eql(u8, ident, "atomic_store_explicit")) and args.len >= 3)
        return .{ .key = .{ .op = .store, .ord = parseCMemOrder(args[2], .seq_cst) }, .arg_count = 2 };
    if (std.mem.eql(u8, ident, "atomic_store") and args.len >= 2)
        return .{ .key = .{ .op = .store, .ord = .seq_cst }, .arg_count = 2 };

    // 3. Exchanges & flag / lock ops
    if ((std.mem.eql(u8, ident, "__atomic_exchange_n") or std.mem.eql(u8, ident, "atomic_exchange_explicit")) and args.len >= 3)
        return .{ .key = .{ .op = .xchg, .ord = parseCMemOrder(args[2], .seq_cst) }, .arg_count = 2 };
    if (std.mem.eql(u8, ident, "atomic_exchange") and args.len >= 2)
        return .{ .key = .{ .op = .xchg, .ord = .seq_cst }, .arg_count = 2 };
    if (std.mem.eql(u8, ident, "__sync_lock_test_and_set") and args.len >= 2)
        return .{ .key = .{ .op = .xchg, .ord = .acquire }, .arg_count = 2 };

    // 4. Fetch-and-op (returns previous value)
    const FetchEntry = struct { name: []const u8, op: AtomicOpKind, explicit_idx: ?usize };
    const fetch_table = [_]FetchEntry{
        .{ .name = "__atomic_fetch_add", .op = .add, .explicit_idx = 2 },
        .{ .name = "atomic_fetch_add_explicit", .op = .add, .explicit_idx = 2 },
        .{ .name = "atomic_fetch_add", .op = .add, .explicit_idx = null },
        .{ .name = "__sync_fetch_and_add", .op = .add, .explicit_idx = null },
        .{ .name = "__atomic_fetch_sub", .op = .sub, .explicit_idx = 2 },
        .{ .name = "atomic_fetch_sub_explicit", .op = .sub, .explicit_idx = 2 },
        .{ .name = "atomic_fetch_sub", .op = .sub, .explicit_idx = null },
        .{ .name = "__sync_fetch_and_sub", .op = .sub, .explicit_idx = null },
        .{ .name = "__atomic_fetch_and", .op = .bit_and, .explicit_idx = 2 },
        .{ .name = "atomic_fetch_and_explicit", .op = .bit_and, .explicit_idx = 2 },
        .{ .name = "atomic_fetch_and", .op = .bit_and, .explicit_idx = null },
        .{ .name = "__sync_fetch_and_and", .op = .bit_and, .explicit_idx = null },
        .{ .name = "__atomic_fetch_or", .op = .bit_or, .explicit_idx = 2 },
        .{ .name = "atomic_fetch_or_explicit", .op = .bit_or, .explicit_idx = 2 },
        .{ .name = "atomic_fetch_or", .op = .bit_or, .explicit_idx = null },
        .{ .name = "__sync_fetch_and_or", .op = .bit_or, .explicit_idx = null },
        .{ .name = "__atomic_fetch_xor", .op = .bit_xor, .explicit_idx = 2 },
        .{ .name = "atomic_fetch_xor_explicit", .op = .bit_xor, .explicit_idx = 2 },
        .{ .name = "atomic_fetch_xor", .op = .bit_xor, .explicit_idx = null },
        .{ .name = "__sync_fetch_and_xor", .op = .bit_xor, .explicit_idx = null },
        .{ .name = "__atomic_fetch_nand", .op = .nand, .explicit_idx = 2 },
        .{ .name = "__sync_fetch_and_nand", .op = .nand, .explicit_idx = null },
        // Op-and-fetch (returns updated value)
        .{ .name = "__atomic_add_fetch", .op = .addf, .explicit_idx = 2 },
        .{ .name = "__sync_add_and_fetch", .op = .addf, .explicit_idx = null },
        .{ .name = "__atomic_sub_fetch", .op = .subf, .explicit_idx = 2 },
        .{ .name = "__sync_sub_and_fetch", .op = .subf, .explicit_idx = null },
        .{ .name = "__atomic_and_fetch", .op = .andf, .explicit_idx = 2 },
        .{ .name = "__sync_and_and_fetch", .op = .andf, .explicit_idx = null },
        .{ .name = "__atomic_or_fetch", .op = .orf, .explicit_idx = 2 },
        .{ .name = "__sync_or_and_fetch", .op = .orf, .explicit_idx = null },
        .{ .name = "__atomic_xor_fetch", .op = .xorf, .explicit_idx = 2 },
        .{ .name = "__sync_xor_and_fetch", .op = .xorf, .explicit_idx = null },
    };
    for (fetch_table) |fe| {
        if (std.mem.eql(u8, ident, fe.name) and args.len >= 2) {
            const ord = if (fe.explicit_idx) |oi| (if (oi < args.len) parseCMemOrder(args[oi], .seq_cst) else .seq_cst) else .seq_cst;
            return .{ .key = .{ .op = fe.op, .ord = ord }, .arg_count = 2 };
        }
    }

    // 5. Compare-and-exchange
    if (std.mem.eql(u8, ident, "__atomic_compare_exchange_n") and args.len >= 6) {
        const w_str = std.mem.trim(u8, args[3], " \t\r\n()");
        const is_weak = std.mem.eql(u8, w_str, "1") or std.mem.eql(u8, w_str, "true");
        const ord = parseCMemOrder(args[4], .seq_cst);
        return .{ .key = .{ .op = if (is_weak) .casw else .cas, .ord = ord }, .arg_count = 3 };
    }
    if (std.mem.eql(u8, ident, "atomic_compare_exchange_strong_explicit") and args.len >= 5)
        return .{ .key = .{ .op = .cas, .ord = parseCMemOrder(args[3], .seq_cst) }, .arg_count = 3 };
    if (std.mem.eql(u8, ident, "atomic_compare_exchange_strong") and args.len >= 3)
        return .{ .key = .{ .op = .cas, .ord = .seq_cst }, .arg_count = 3 };
    if (std.mem.eql(u8, ident, "atomic_compare_exchange_weak_explicit") and args.len >= 5)
        return .{ .key = .{ .op = .casw, .ord = parseCMemOrder(args[3], .seq_cst) }, .arg_count = 3 };
    if (std.mem.eql(u8, ident, "atomic_compare_exchange_weak") and args.len >= 3)
        return .{ .key = .{ .op = .casw, .ord = .seq_cst }, .arg_count = 3 };
    if (std.mem.eql(u8, ident, "__sync_bool_compare_and_swap") and args.len >= 3)
        return .{ .key = .{ .op = .bcas, .ord = .seq_cst }, .arg_count = 3 };
    if (std.mem.eql(u8, ident, "__sync_val_compare_and_swap") and args.len >= 3)
        return .{ .key = .{ .op = .vcas, .ord = .seq_cst }, .arg_count = 3 };

    // 6. Fences
    if ((std.mem.eql(u8, ident, "__atomic_thread_fence") or std.mem.eql(u8, ident, "atomic_thread_fence")) and args.len >= 1)
        return .{ .key = .{ .op = .fence, .ord = parseCMemOrder(args[0], .seq_cst) }, .arg_count = 0 };
    if (std.mem.eql(u8, ident, "__sync_synchronize"))
        return .{ .key = .{ .op = .fence, .ord = .seq_cst }, .arg_count = 0 };
    if ((std.mem.eql(u8, ident, "__atomic_signal_fence") or std.mem.eql(u8, ident, "atomic_signal_fence")) and args.len >= 1)
        return .{ .key = .{ .op = .sfence, .ord = parseCMemOrder(args[0], .seq_cst) }, .arg_count = 0 };

    return null;
}

fn normalizeAtomics(alloc: Allocator, src: []const u8) ![]u8 {
    const has_stdatomic = std.mem.indexOf(u8, src, "stdatomic.h") != null or std.mem.indexOf(u8, src, "_Atomic") != null;
    const has_builtins = std.mem.indexOf(u8, src, "__atomic_") != null or std.mem.indexOf(u8, src, "__sync_") != null or std.mem.indexOf(u8, src, "atomic_") != null;
    if (!has_stdatomic and !has_builtins) return alloc.dupe(u8, src);

    var cleaned: std.ArrayListUnmanaged(u8) = .empty;
    var line_it = std.mem.splitScalar(u8, src, '\n');
    var stripped_header = false;
    while (line_it.next()) |line| {
        const tr = std.mem.trim(u8, line, " \t\r");
        if (std.mem.startsWith(u8, tr, "#include") and std.mem.indexOf(u8, tr, "stdatomic.h") != null) {
            stripped_header = true;
            continue;
        }
        try cleaned.appendSlice(alloc, line);
        try cleaned.append(alloc, '\n');
    }

    const step1 = cleaned.items;
    var body_out: std.ArrayListUnmanaged(u8) = .empty;
    var combos: std.ArrayListUnmanaged(AtomicComboKey) = .empty;
    var used_stdatomic_types = stripped_header;

    var i: usize = 0;
    while (i < step1.len) {
        const next_i = skipStringOrComment(step1, i);
        if (next_i > i) {
            try body_out.appendSlice(alloc, step1[i..next_i]);
            i = next_i;
            continue;
        }
        if (isIdentStart(step1[i])) {
            var j = i + 1;
            while (j < step1.len and isIdentChar(step1[j])) : (j += 1) {}
            const ident = step1[i..j];
            var k = j;
            while (k < step1.len and isSpace(step1[k])) : (k += 1) {}

            // Lower `_Atomic(T)` -> `T` and `_Atomic T` -> `T`
            if (std.mem.eql(u8, ident, "_Atomic")) {
                used_stdatomic_types = true;
                if (k < step1.len and step1[k] == '(') {
                    if (findMatchingDelim(step1, k, '(', ')')) |close_p| {
                        try body_out.appendSlice(alloc, std.mem.trim(u8, step1[k + 1 .. close_p], " \t\r\n"));
                        i = close_p + 1;
                        continue;
                    }
                }
                i = k;
                continue;
            }

            if (mapStdatomicAlias(ident)) |alias_c| {
                used_stdatomic_types = true;
                try body_out.appendSlice(alloc, alias_c);
                i = j;
                continue;
            }

            if (k < step1.len and step1[k] == '(') {
                if (findMatchingDelim(step1, k, '(', ')')) |close_p| {
                    const call_args = try splitCallArgs(alloc, step1[k + 1 .. close_p]);

                    // Special zero-overhead cases (`atomic_init`, `__sync_lock_release`, `atomic_flag_*`)
                    if (std.mem.eql(u8, ident, "atomic_init") and call_args.len >= 2) {
                        used_stdatomic_types = true;
                        try body_out.appendSlice(alloc, try std.fmt.allocPrint(alloc, "(*({s}) = ({s}))", .{ call_args[0], call_args[1] }));
                        i = close_p + 1;
                        continue;
                    }
                    if (std.mem.eql(u8, ident, "__sync_lock_release") and call_args.len >= 1) {
                        const key = AtomicComboKey{ .op = .store, .ord = .release };
                        try recordCombo(alloc, &combos, key);
                        try body_out.appendSlice(alloc, try std.fmt.allocPrint(alloc, "__C2Z_GEN_store_rel(({s}), 0)", .{call_args[0]}));
                        i = close_p + 1;
                        continue;
                    }
                    if ((std.mem.eql(u8, ident, "atomic_flag_test_and_set") or std.mem.eql(u8, ident, "atomic_flag_test_and_set_explicit")) and call_args.len >= 1) {
                        const ord = if (call_args.len >= 2) parseCMemOrder(call_args[1], .seq_cst) else .seq_cst;
                        const key = AtomicComboKey{ .op = .xchg, .ord = ord };
                        try recordCombo(alloc, &combos, key);
                        try body_out.appendSlice(alloc, try std.fmt.allocPrint(alloc, "(__C2Z_GEN_xchg_{s}(({s}), 1) != 0)", .{ ord.tag(), call_args[0] }));
                        i = close_p + 1;
                        continue;
                    }
                    if ((std.mem.eql(u8, ident, "atomic_flag_clear") or std.mem.eql(u8, ident, "atomic_flag_clear_explicit")) and call_args.len >= 1) {
                        const ord = if (call_args.len >= 2) parseCMemOrder(call_args[1], .seq_cst) else .seq_cst;
                        const key = AtomicComboKey{ .op = .store, .ord = ord };
                        try recordCombo(alloc, &combos, key);
                        try body_out.appendSlice(alloc, try std.fmt.allocPrint(alloc, "__C2Z_GEN_store_{s}(({s}), 0)", .{ ord.tag(), call_args[0] }));
                        i = close_p + 1;
                        continue;
                    }

                    if (classifyAtomicCall(ident, call_args)) |cl| {
                        try recordCombo(alloc, &combos, cl.key);
                        const op_s = cl.key.op.name();
                        const ord_s = cl.key.ord.tag();
                        const repl = switch (cl.arg_count) {
                            0 => try std.fmt.allocPrint(alloc, "__c2z_atm_{s}_void_{s}()", .{ op_s, ord_s }),
                            1 => try std.fmt.allocPrint(alloc, "__C2Z_GEN_{s}_{s}({s})", .{ op_s, ord_s, call_args[0] }),
                            2 => try std.fmt.allocPrint(alloc, "__C2Z_GEN_{s}_{s}({s}, {s})", .{ op_s, ord_s, call_args[0], call_args[1] }),
                            3 => try std.fmt.allocPrint(alloc, "__C2Z_GEN_{s}_{s}({s}, {s}, {s})", .{ op_s, ord_s, call_args[0], call_args[1], call_args[2] }),
                            else => unreachable,
                        };
                        try body_out.appendSlice(alloc, repl);
                        i = close_p + 1;
                        continue;
                    }
                }
            }

            try body_out.appendSlice(alloc, ident);
            i = j;
            continue;
        }
        try body_out.append(alloc, step1[i]);
        i += 1;
    }

    if (!used_stdatomic_types and combos.items.len == 0) {
        return alloc.dupe(u8, src);
    }

    var final_out: std.ArrayListUnmanaged(u8) = .empty;
    if (used_stdatomic_types) {
        try final_out.appendSlice(alloc, STDATOMIC_TYPEDEF_PREAMBLE);
    }
    for (combos.items) |ck| {
        try emitAtomicShimGroup(alloc, &final_out, ck);
    }
    try final_out.appendSlice(alloc, body_out.items);
    return final_out.toOwnedSlice(alloc);
}

// ============================================================================
// 2. Generalized C Bitfield Lowering (`struct S`, `typedef struct { ... } T`)
// ============================================================================

const BitfieldSpec = struct {
    helper_id: []const u8,
    c_ptr_type: []const u8,
    field_name: []const u8,
    word_idx: usize,
    word_bits: u7, // 32 or 64
    bit_offset: u6,
    width: u7, // 1..64
    is_signed: bool,
    is_bool: bool,
};

fn isAllDigits(s: []const u8) bool {
    if (s.len == 0) return false;
    for (s) |c| {
        if (c < '0' or c > '9') return false;
    }
    return true;
}

fn isCControlKeyword(id: []const u8) bool {
    return std.mem.eql(u8, id, "return") or
        std.mem.eql(u8, id, "if") or
        std.mem.eql(u8, id, "while") or
        std.mem.eql(u8, id, "for") or
        std.mem.eql(u8, id, "switch") or
        std.mem.eql(u8, id, "case") or
        std.mem.eql(u8, id, "sizeof") or
        std.mem.eql(u8, id, "_Alignof") or
        std.mem.eql(u8, id, "else") or
        std.mem.eql(u8, id, "do");
}

fn extractTrailingBaseExprLen(buf: []const u8) usize {
    var pos = buf.len;
    while (pos > 0 and isSpace(buf[pos - 1])) : (pos -= 1) {}
    if (pos == 0) return 0;

    while (pos > 0) {
        while (pos > 0 and isSpace(buf[pos - 1])) : (pos -= 1) {}
        if (pos == 0) break;
        const ch = buf[pos - 1];
        if (isIdentChar(ch)) {
            const id_end = pos;
            while (pos > 0 and isIdentChar(buf[pos - 1])) : (pos -= 1) {}
            const id = buf[pos..id_end];
            if (isCControlKeyword(id)) {
                pos = id_end;
                break;
            }
            // In C grammar, after stepping left across an identifier primary, ONLY `.` or `->`
            // can continue a postfix chain (`(Type)id.field` has `)` to the left of `id` and MUST stop at `id`).
            var peek = pos;
            while (peek > 0 and isSpace(buf[peek - 1])) : (peek -= 1) {}
            if (peek > 0 and buf[peek - 1] == '.') {
                pos = peek - 1;
                continue;
            }
            if (peek >= 2 and buf[peek - 1] == '>' and buf[peek - 2] == '-') {
                pos = peek - 2;
                continue;
            }
            break;
        } else if (ch == ']') {
            var depth: usize = 1;
            pos -= 1;
            while (pos > 0 and depth > 0) {
                pos -= 1;
                if (buf[pos] == ']') depth += 1 else if (buf[pos] == '[') depth -= 1;
            }
            continue;
        } else if (ch == ')') {
            var depth: usize = 1;
            pos -= 1;
            while (pos > 0 and depth > 0) {
                pos -= 1;
                if (buf[pos] == ')') depth += 1 else if (buf[pos] == '(') depth -= 1;
            }
            var peek = pos;
            while (peek > 0 and isSpace(buf[peek - 1])) : (peek -= 1) {}
            if (peek > 0 and isIdentChar(buf[peek - 1])) {
                var id_s = peek;
                while (id_s > 0 and isIdentChar(buf[id_s - 1])) : (id_s -= 1) {}
                if (!isCControlKeyword(buf[id_s..peek])) {
                    continue;
                }
            } else if (peek > 0 and buf[peek - 1] == ']') {
                continue;
            }
            break;
        } else {
            break;
        }
    }
    while (pos < buf.len and isSpace(buf[pos])) : (pos += 1) {}
    const len = buf.len - pos;
    if (len == 0 or isAllDigits(std.mem.trim(u8, buf[pos..], " \t\r\n"))) return 0;
    return len;
}

fn matchMemberAccessAt(src: []const u8, idx: usize) ?struct { is_arrow: bool, fname: []const u8, after_field: usize } {
    if (idx + 2 < src.len and src[idx] == '-' and src[idx + 1] == '>' and isIdentStart(src[idx + 2])) {
        var f_end = idx + 2;
        while (f_end < src.len and isIdentChar(src[f_end])) : (f_end += 1) {}
        return .{ .is_arrow = true, .fname = src[idx + 2 .. f_end], .after_field = f_end };
    }
    if (idx + 1 < src.len and src[idx] == '.' and isIdentStart(src[idx + 1])) {
        if (idx == 0) return null;
        const prev = src[idx - 1];
        if (!isIdentChar(prev) and prev != ')' and prev != ']') return null;
        var f_end = idx + 1;
        while (f_end < src.len and isIdentChar(src[f_end])) : (f_end += 1) {}
        return .{ .is_arrow = false, .fname = src[idx + 1 .. f_end], .after_field = f_end };
    }
    return null;
}

fn bitfieldValCType(sp: BitfieldSpec) []const u8 {
    if (sp.is_bool) return "_Bool";
    if (sp.word_bits == 64) return if (sp.is_signed) "long long" else "unsigned long long";
    return if (sp.is_signed) "int" else "unsigned int";
}

fn matchCompoundAssignOp(src: []const u8, pos: usize) ?struct { op: []const u8, after_op: usize } {
    if (pos + 2 < src.len) {
        const s3 = src[pos .. pos + 3];
        if (std.mem.eql(u8, s3, "<<=") or std.mem.eql(u8, s3, ">>=")) {
            return .{ .op = s3[0..2], .after_op = pos + 3 };
        }
    }
    if (pos + 1 < src.len and src[pos + 1] == '=') {
        const c0 = src[pos];
        if (c0 == '+' or c0 == '-' or c0 == '|' or c0 == '&' or c0 == '^' or c0 == '*') {
            return .{ .op = src[pos .. pos + 1], .after_op = pos + 2 };
        }
    }
    return null;
}

fn bitfieldStructPrimaryIdent(c_ptr_type: []const u8) []const u8 {
    const t = std.mem.trim(u8, c_ptr_type, " \t\r\n*");
    if (std.mem.startsWith(u8, t, "struct ")) {
        return std.mem.trim(u8, t[7..], " \t\r\n");
    }
    return t;
}

fn baseExprConflictsWithBitfieldStruct(src: []const u8, access_idx: usize, base_expr_raw: []const u8, sp: BitfieldSpec) bool {
    const base_expr = std.mem.trim(u8, base_expr_raw, " \t\r\n");
    if (base_expr.len == 0) return false;
    for (base_expr) |ch| {
        if (!isIdentChar(ch)) return false;
    }
    const expected_type_id = bitfieldStructPrimaryIdent(sp.c_ptr_type);
    if (expected_type_id.len == 0) return false;

    // Walk backward to enclosing top-level `{` of current C function, plus its `( ... )` parameter list
    var pos = access_idx;
    var brace_depth: usize = 0;
    var fn_open_brace: ?usize = null;
    while (pos > 0) {
        pos -= 1;
        if (src[pos] == '}') {
            brace_depth += 1;
        } else if (src[pos] == '{') {
            if (brace_depth == 0) {
                fn_open_brace = pos;
                break;
            }
            brace_depth -= 1;
        }
    }
    const open_b = fn_open_brace orelse return false;
    var scan_start = open_b;
    var p_pos = open_b;
    while (p_pos > 0 and isSpace(src[p_pos - 1])) : (p_pos -= 1) {}
    if (p_pos > 0 and src[p_pos - 1] == ')') {
        var p_depth: usize = 1;
        p_pos -= 1;
        while (p_pos > 0 and p_depth > 0) {
            p_pos -= 1;
            if (src[p_pos] == ')') p_depth += 1 else if (src[p_pos] == '(') p_depth -= 1;
        }
        scan_start = p_pos;
    }

    const scope = src[scan_start..access_idx];
    var k: usize = 0;
    while (k < scope.len) {
        const nk = skipStringOrComment(scope, k);
        if (nk > k) {
            k = nk;
            continue;
        }
        if (isIdentStart(scope[k])) {
            const id_s = k;
            while (k < scope.len and isIdentChar(scope[k])) : (k += 1) {}
            const word = scope[id_s..k];
            if (std.mem.eql(u8, word, base_expr)) {
                // Check character immediately after `base_expr`: in a C declaration, followed by `=`, `;`, `,`, `)`, or `[`
                var aft = k;
                while (aft < scope.len and isSpace(scope[aft])) : (aft += 1) {}
                if (aft < scope.len and (scope[aft] == '=' or scope[aft] == ';' or scope[aft] == ',' or scope[aft] == ')')) {
                    if (aft + 1 < scope.len and scope[aft] == '=' and scope[aft + 1] == '=') continue;
                    // Walk left across `*`, spaces, and C qualifiers (`const`, `volatile`, `restrict`) to find declared type identifier!
                    var bef = id_s;
                    var saw_star_or_space = false;
                    while (bef > 0 and (isSpace(scope[bef - 1]) or scope[bef - 1] == '*')) : (bef -= 1) {
                        saw_star_or_space = true;
                    }
                    if (!saw_star_or_space or bef == 0 or !isIdentChar(scope[bef - 1])) continue;
                    var ty_s = bef;
                    while (ty_s > 0 and isIdentChar(scope[ty_s - 1])) : (ty_s -= 1) {}
                    var ty_word = scope[ty_s..bef];
                    while (std.mem.eql(u8, ty_word, "const") or std.mem.eql(u8, ty_word, "volatile") or std.mem.eql(u8, ty_word, "restrict")) {
                        bef = ty_s;
                        while (bef > 0 and (isSpace(scope[bef - 1]) or scope[bef - 1] == '*')) : (bef -= 1) {}
                        if (bef == 0 or !isIdentChar(scope[bef - 1])) {
                            ty_word = "";
                            break;
                        }
                        ty_s = bef;
                        while (ty_s > 0 and isIdentChar(scope[ty_s - 1])) : (ty_s -= 1) {}
                        ty_word = scope[ty_s..bef];
                    }
                    if (ty_word.len == 0 or isCControlKeyword(ty_word)) continue;
                    return !std.mem.eql(u8, ty_word, expected_type_id) and !std.mem.eql(u8, ty_word, sp.helper_id);
                }
            }
            continue;
        }
        k += 1;
    }
    return false;
}

fn rewriteBitfieldWrites(alloc: Allocator, src: []const u8, specs: []const BitfieldSpec) ![]u8 {
    var cur = try alloc.dupe(u8, src);
    var changed = true;
    while (changed) {
        changed = false;
        var out: std.ArrayListUnmanaged(u8) = .empty;
        var i: usize = 0;
        while (i < cur.len) {
            const next_i = skipStringOrComment(cur, i);
            if (next_i > i) {
                try out.appendSlice(alloc, cur[i..next_i]);
                i = next_i;
                continue;
            }
            if (matchMemberAccessAt(cur, i)) |ma| {
                const b_len = extractTrailingBaseExprLen(out.items);
                var matched_spec: ?BitfieldSpec = null;
                if (b_len > 0) {
                    const cand_base = out.items[out.items.len - b_len ..];
                    for (specs) |sp| {
                        if (std.mem.eql(u8, sp.field_name, ma.fname) and !baseExprConflictsWithBitfieldStruct(cur, i, cand_base, sp)) {
                            matched_spec = sp;
                            break;
                        }
                    }
                }
                if (matched_spec) |sp| {
                    var op_pos = ma.after_field;
                    while (op_pos < cur.len and isSpace(cur[op_pos])) : (op_pos += 1) {}
                    if (b_len > 0) {
                        const base_expr = try alloc.dupe(u8, out.items[out.items.len - b_len ..]);
                        const ptr_expr = if (ma.is_arrow) base_expr else try std.fmt.allocPrint(alloc, "&({s})", .{base_expr});
                        const v_ty = bitfieldValCType(sp);

                        // Post-inc / post-dec `s.f++;` or `p->f--;` as statement
                        if (op_pos + 1 < cur.len and ((cur[op_pos] == '+' and cur[op_pos + 1] == '+') or (cur[op_pos] == '-' and cur[op_pos + 1] == '-'))) {
                            var semi_p = op_pos + 2;
                            while (semi_p < cur.len and isSpace(cur[semi_p])) : (semi_p += 1) {}
                            if (semi_p < cur.len and cur[semi_p] == ';') {
                                out.shrinkRetainingCapacity(out.items.len - b_len);
                                const step_op: u8 = cur[op_pos];
                                const call_s = try std.fmt.allocPrint(
                                    alloc,
                                    "(void)__c2z_bf_set_{s}_{s}({s}, ({s})(__c2z_bf_get_{s}_{s}({s}) {c} 1));",
                                    .{ sp.helper_id, sp.field_name, ptr_expr, v_ty, sp.helper_id, sp.field_name, ptr_expr, step_op },
                                );
                                try out.appendSlice(alloc, call_s);
                                i = semi_p + 1;
                                changed = true;
                                continue;
                            }
                        }

                        // Simple `=` or compound `+=`, `|=`, etc.
                        const is_simple_eq = op_pos < cur.len and cur[op_pos] == '=' and (op_pos + 1 >= cur.len or cur[op_pos + 1] != '=');
                        const comp = if (!is_simple_eq) matchCompoundAssignOp(cur, op_pos) else null;
                        if (is_simple_eq or comp != null) {
                            const rhs_start = if (is_simple_eq) op_pos + 1 else comp.?.after_op;
                            var r_end = rhs_start;
                            var p_depth: usize = 0;
                            while (r_end < cur.len) {
                                const nr = skipStringOrComment(cur, r_end);
                                if (nr > r_end) {
                                    r_end = nr;
                                    continue;
                                }
                                if (cur[r_end] == '(') p_depth += 1 else if (cur[r_end] == ')' and p_depth > 0) p_depth -= 1 else if (cur[r_end] == ';' and p_depth == 0) break;
                                r_end += 1;
                            }
                            if (r_end < cur.len and cur[r_end] == ';') {
                                out.shrinkRetainingCapacity(out.items.len - b_len);
                                const rhs_str = std.mem.trim(u8, cur[rhs_start..r_end], " \t\r\n");
                                const call_s = if (is_simple_eq)
                                    try std.fmt.allocPrint(
                                        alloc,
                                        "(void)__c2z_bf_set_{s}_{s}({s}, ({s})({s}));",
                                        .{ sp.helper_id, sp.field_name, ptr_expr, v_ty, rhs_str },
                                    )
                                else
                                    try std.fmt.allocPrint(
                                        alloc,
                                        "(void)__c2z_bf_set_{s}_{s}({s}, ({s})(__c2z_bf_get_{s}_{s}({s}) {s} ({s})));",
                                        .{ sp.helper_id, sp.field_name, ptr_expr, v_ty, sp.helper_id, sp.field_name, ptr_expr, comp.?.op, rhs_str },
                                    );
                                try out.appendSlice(alloc, call_s);
                                i = r_end + 1;
                                changed = true;
                                continue;
                            }
                        }
                    }
                }
            }
            try out.append(alloc, cur[i]);
            i += 1;
        }
        cur = try out.toOwnedSlice(alloc);
    }
    return cur;
}

fn rewriteBitfieldReads(alloc: Allocator, src: []const u8, specs: []const BitfieldSpec) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    var i: usize = 0;
    while (i < src.len) {
        const next_i = skipStringOrComment(src, i);
        if (next_i > i) {
            try out.appendSlice(alloc, src[i..next_i]);
            i = next_i;
            continue;
        }
        if (matchMemberAccessAt(src, i)) |ma| {
            var op_pos = ma.after_field;
            while (op_pos < src.len and isSpace(src[op_pos])) : (op_pos += 1) {}
            const is_fn_ptr_call = op_pos < src.len and src[op_pos] == '(';
            const b_len = if (!is_fn_ptr_call) extractTrailingBaseExprLen(out.items) else 0;
            var matched_spec: ?BitfieldSpec = null;
            if (b_len > 0) {
                const cand_base = out.items[out.items.len - b_len ..];
                for (specs) |sp| {
                    if (std.mem.eql(u8, sp.field_name, ma.fname) and !baseExprConflictsWithBitfieldStruct(src, i, cand_base, sp)) {
                        matched_spec = sp;
                        break;
                    }
                }
            }
            if (matched_spec) |sp| {
                if (b_len > 0) {
                    const base_expr = try alloc.dupe(u8, out.items[out.items.len - b_len ..]);
                    const ptr_expr = if (ma.is_arrow) base_expr else try std.fmt.allocPrint(alloc, "&({s})", .{base_expr});
                    out.shrinkRetainingCapacity(out.items.len - b_len);
                    const call_s = try std.fmt.allocPrint(
                        alloc,
                        "__c2z_bf_get_{s}_{s}({s})",
                        .{ sp.helper_id, sp.field_name, ptr_expr },
                    );
                    try out.appendSlice(alloc, call_s);
                    i = ma.after_field;
                    continue;
                }
            }
        }
        try out.append(alloc, src[i]);
        i += 1;
    }
    return out.toOwnedSlice(alloc);
}

const DeferredHelperInsert = struct {
    marker: []const u8,
    helpers_code: []const u8,
};

fn classifyBitfieldDeclType(lhs_type_part: []const u8, width: usize) struct { word_bits: u7, is_signed: bool, is_bool: bool } {
    const t = std.mem.trim(u8, lhs_type_part, " \t\r\n");
    if (std.mem.indexOf(u8, t, "_Bool") != null or std.mem.eql(u8, t, "bool")) {
        return .{ .word_bits = 32, .is_signed = false, .is_bool = true };
    }
    const is_64 = width > 32 or
        std.mem.indexOf(u8, t, "64") != null or
        std.mem.indexOf(u8, t, "long long") != null or
        std.mem.indexOf(u8, t, "size_t") != null or
        std.mem.indexOf(u8, t, "uintptr_t") != null or
        std.mem.indexOf(u8, t, "intptr_t") != null;
    const wb: u7 = if (is_64) 64 else 32;

    const is_unsigned = std.mem.indexOf(u8, t, "unsigned") != null or
        std.mem.indexOf(u8, t, "uint") != null or
        std.mem.indexOf(u8, t, "size_t") != null;
    if (is_unsigned) return .{ .word_bits = wb, .is_signed = false, .is_bool = false };

    const is_signed = std.mem.indexOf(u8, t, "signed") != null or
        std.mem.indexOf(u8, t, "int") != null or
        std.mem.indexOf(u8, t, "short") != null or
        std.mem.indexOf(u8, t, "long") != null;
    return .{ .word_bits = wb, .is_signed = is_signed, .is_bool = false };
}

fn emitSingleBitfieldHelperPair(alloc: Allocator, helpers_buf: *std.ArrayListUnmanaged(u8), sp: BitfieldSpec) !void {
    const v_ty = bitfieldValCType(sp);
    if (sp.word_bits == 32) {
        const mask_u32: u32 = if (sp.width >= 32) 0xFFFF_FFFF else (@as(u32, 1) << @intCast(sp.width)) - 1;
        const shifted_clear: u32 = if (sp.width >= 32) 0 else ~(mask_u32 << @intCast(sp.bit_offset));
        if (sp.is_bool) {
            try helpers_buf.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "static inline _Bool __c2z_bf_get_{s}_{s}(const {s} *__p) {{ return ((__p->__bf_w{d} >> {d}U) & 0x1U) != 0U; }}\n" ++
                    "static inline void __c2z_bf_set_{s}_{s}({s} *__p, _Bool __v) {{ __p->__bf_w{d} = (__p->__bf_w{d} & 0x{X}U) | (((unsigned int)(__v ? 1U : 0U)) << {d}U); }}\n",
                .{
                    sp.helper_id, sp.field_name, sp.c_ptr_type, sp.word_idx, sp.bit_offset,
                    sp.helper_id, sp.field_name, sp.c_ptr_type, sp.word_idx, sp.word_idx,
                    shifted_clear, sp.bit_offset,
                },
            ));
        } else if (sp.is_signed and sp.width < 32) {
            const sign_bit: u32 = @as(u32, 1) << @intCast(sp.width - 1);
            try helpers_buf.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "static inline int __c2z_bf_get_{s}_{s}(const {s} *__p) {{ unsigned int __u = (__p->__bf_w{d} >> {d}U) & 0x{X}U; return (int)((__u ^ 0x{X}U) - 0x{X}U); }}\n" ++
                    "static inline void __c2z_bf_set_{s}_{s}({s} *__p, int __v) {{ __p->__bf_w{d} = (__p->__bf_w{d} & 0x{X}U) | (((unsigned int)__v & 0x{X}U) << {d}U); }}\n",
                .{
                    sp.helper_id, sp.field_name, sp.c_ptr_type, sp.word_idx, sp.bit_offset, mask_u32, sign_bit, sign_bit,
                    sp.helper_id, sp.field_name, sp.c_ptr_type, sp.word_idx, sp.word_idx, shifted_clear, mask_u32, sp.bit_offset,
                },
            ));
        } else {
            try helpers_buf.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "static inline {s} __c2z_bf_get_{s}_{s}(const {s} *__p) {{ return ({s})((__p->__bf_w{d} >> {d}U) & 0x{X}U); }}\n" ++
                    "static inline void __c2z_bf_set_{s}_{s}({s} *__p, {s} __v) {{ __p->__bf_w{d} = (__p->__bf_w{d} & 0x{X}U) | (((unsigned int)__v & 0x{X}U) << {d}U); }}\n",
                .{
                    v_ty, sp.helper_id, sp.field_name, sp.c_ptr_type, v_ty, sp.word_idx, sp.bit_offset, mask_u32,
                    sp.helper_id, sp.field_name, sp.c_ptr_type, v_ty, sp.word_idx, sp.word_idx, shifted_clear, mask_u32, sp.bit_offset,
                },
            ));
        }
    } else {
        const mask_u64: u64 = if (sp.width >= 64) 0xFFFF_FFFF_FFFF_FFFF else (@as(u64, 1) << @intCast(sp.width)) - 1;
        const shifted_clear64: u64 = if (sp.width >= 64) 0 else ~(mask_u64 << @intCast(sp.bit_offset));
        if (sp.is_signed and sp.width < 64) {
            const sign_bit64: u64 = @as(u64, 1) << @intCast(sp.width - 1);
            try helpers_buf.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "static inline long long __c2z_bf_get_{s}_{s}(const {s} *__p) {{ unsigned long long __u = (__p->__bf_w{d} >> {d}ULL) & 0x{X}ULL; return (long long)((__u ^ 0x{X}ULL) - 0x{X}ULL); }}\n" ++
                    "static inline void __c2z_bf_set_{s}_{s}({s} *__p, long long __v) {{ __p->__bf_w{d} = (__p->__bf_w{d} & 0x{X}ULL) | (((unsigned long long)__v & 0x{X}ULL) << {d}ULL); }}\n",
                .{
                    sp.helper_id, sp.field_name, sp.c_ptr_type, sp.word_idx, sp.bit_offset, mask_u64, sign_bit64, sign_bit64,
                    sp.helper_id, sp.field_name, sp.c_ptr_type, sp.word_idx, sp.word_idx, shifted_clear64, mask_u64, sp.bit_offset,
                },
            ));
        } else {
            try helpers_buf.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "static inline {s} __c2z_bf_get_{s}_{s}(const {s} *__p) {{ return ({s})((__p->__bf_w{d} >> {d}ULL) & 0x{X}ULL); }}\n" ++
                    "static inline void __c2z_bf_set_{s}_{s}({s} *__p, {s} __v) {{ __p->__bf_w{d} = (__p->__bf_w{d} & 0x{X}ULL) | (((unsigned long long)__v & 0x{X}ULL) << {d}ULL); }}\n",
                .{
                    v_ty, sp.helper_id, sp.field_name, sp.c_ptr_type, v_ty, sp.word_idx, sp.bit_offset, mask_u64,
                    sp.helper_id, sp.field_name, sp.c_ptr_type, v_ty, sp.word_idx, sp.word_idx, shifted_clear64, mask_u64, sp.bit_offset,
                },
            ));
        }
    }
}

fn lowerCBitfields(alloc: Allocator, src: []const u8) ![]u8 {
    var specs: std.ArrayListUnmanaged(BitfieldSpec) = .empty;
    var deferred_helpers: std.ArrayListUnmanaged(DeferredHelperInsert) = .empty;
    var rewritten_structs: std.ArrayListUnmanaged(u8) = .empty;
    var struct_seq: usize = 0;

    var i: usize = 0;
    while (i < src.len) {
        const next_i = skipStringOrComment(src, i);
        if (next_i > i) {
            try rewritten_structs.appendSlice(alloc, src[i..next_i]);
            i = next_i;
            continue;
        }

        // Match either `typedef struct [Tag] { ... } Alias;` OR `struct Tag { ... };`
        var is_typedef = false;
        var p = i;
        if (i + 7 < src.len and std.mem.eql(u8, src[i .. i + 7], "typedef") and
            (i == 0 or !isIdentChar(src[i - 1])) and isSpace(src[i + 7]))
        {
            var q = i + 7;
            while (q < src.len and isSpace(src[q])) : (q += 1) {}
            if (q + 6 < src.len and std.mem.eql(u8, src[q .. q + 6], "struct") and
                (q + 6 < src.len and (isSpace(src[q + 6]) or src[q + 6] == '{')))
            {
                is_typedef = true;
                p = q + 6;
            }
        } else if (i + 6 < src.len and std.mem.eql(u8, src[i .. i + 6], "struct") and
            (i == 0 or !isIdentChar(src[i - 1])) and (isSpace(src[i + 6]) or src[i + 6] == '{'))
        {
            p = i + 6;
        }

        if (p > i) {
            while (p < src.len and isSpace(src[p])) : (p += 1) {}
            var opt_tag: []const u8 = "";
            if (p < src.len and isIdentStart(src[p])) {
                const tag_start = p;
                while (p < src.len and isIdentChar(src[p])) : (p += 1) {}
                opt_tag = src[tag_start..p];
                while (p < src.len and isSpace(src[p])) : (p += 1) {}
            }
            if (p < src.len and src[p] == '{') {
                if (findMatchingDelim(src, p, '{', '}')) |close_b| {
                    var after_b = close_b + 1;
                    while (after_b < src.len and isSpace(src[after_b])) : (after_b += 1) {}
                    var opt_typedef_name: []const u8 = "";
                    if (is_typedef and after_b < src.len and isIdentStart(src[after_b])) {
                        const tn_start = after_b;
                        while (after_b < src.len and isIdentChar(src[after_b])) : (after_b += 1) {}
                        opt_typedef_name = src[tn_start..after_b];
                        while (after_b < src.len and isSpace(src[after_b])) : (after_b += 1) {}
                    }
                    if (after_b < src.len and src[after_b] == ';' and (opt_tag.len > 0 or opt_typedef_name.len > 0)) {
                        const body = src[p + 1 .. close_b];
                        if (std.mem.indexOfScalar(u8, body, ':') != null) {
                            const helper_id = if (opt_tag.len > 0) opt_tag else opt_typedef_name;
                            const c_ptr_type = if (opt_typedef_name.len > 0)
                                opt_typedef_name
                            else
                                try std.fmt.allocPrint(alloc, "struct {s}", .{opt_tag});

                            var word_idx: usize = 0;
                            var bit_off: usize = 0;
                            var cur_word_bits: u7 = 32;
                            var struct_fields_buf: std.ArrayListUnmanaged(u8) = .empty;
                            var helpers_buf: std.ArrayListUnmanaged(u8) = .empty;
                            var local_specs: std.ArrayListUnmanaged(BitfieldSpec) = .empty;
                            var has_open_word = false;
                            var any_bitfield_parsed = false;

                            var decl_it = std.mem.splitScalar(u8, body, ';');
                            while (decl_it.next()) |raw_decl| {
                                const d = std.mem.trim(u8, raw_decl, " \t\r\n");
                                if (d.len == 0) continue;
                                if (std.mem.indexOfScalar(u8, d, ':')) |colon_idx| {
                                    const lhs = std.mem.trim(u8, d[0..colon_idx], " \t\r\n");
                                    const rhs_w = std.mem.trim(u8, d[colon_idx + 1 ..], " \t\r\n");
                                    var w_end: usize = 0;
                                    while (w_end < rhs_w.len and rhs_w[w_end] >= '0' and rhs_w[w_end] <= '9') : (w_end += 1) {}
                                    const width_usize = std.fmt.parseInt(usize, rhs_w[0..w_end], 10) catch continue;
                                    if (width_usize == 0) {
                                        // Zero-width unnamed bitfield forces alignment to next storage word
                                        if (has_open_word) {
                                            const w_c = if (cur_word_bits == 64) "unsigned long long" else "unsigned int";
                                            try struct_fields_buf.appendSlice(alloc, try std.fmt.allocPrint(alloc, "    {s} __bf_w{d};\n", .{ w_c, word_idx }));
                                            word_idx += 1;
                                            bit_off = 0;
                                            has_open_word = false;
                                        }
                                        any_bitfield_parsed = true;
                                        continue;
                                    }
                                    if (width_usize <= 64) {
                                        var fn_start = lhs.len;
                                        while (fn_start > 0 and isIdentChar(lhs[fn_start - 1])) : (fn_start -= 1) {}
                                        const cand_name = lhs[fn_start..];
                                        const is_unnamed_pad = std.mem.eql(u8, cand_name, "int") or
                                            std.mem.eql(u8, cand_name, "unsigned") or
                                            std.mem.eql(u8, cand_name, "signed") or
                                            std.mem.eql(u8, cand_name, "short") or
                                            std.mem.eql(u8, cand_name, "long") or
                                            std.mem.endsWith(u8, cand_name, "_t") or
                                            cand_name.len == 0;
                                        const type_part = if (is_unnamed_pad) lhs else lhs[0..fn_start];
                                        const cls = classifyBitfieldDeclType(type_part, width_usize);

                                        if (has_open_word and (cls.word_bits != cur_word_bits or bit_off + width_usize > cls.word_bits)) {
                                            const w_c = if (cur_word_bits == 64) "unsigned long long" else "unsigned int";
                                            try struct_fields_buf.appendSlice(alloc, try std.fmt.allocPrint(alloc, "    {s} __bf_w{d};\n", .{ w_c, word_idx }));
                                            word_idx += 1;
                                            bit_off = 0;
                                            has_open_word = false;
                                        }
                                        cur_word_bits = cls.word_bits;
                                        has_open_word = true;
                                        any_bitfield_parsed = true;

                                        if (!is_unnamed_pad) {
                                            const sp = BitfieldSpec{
                                                .helper_id = helper_id,
                                                .c_ptr_type = c_ptr_type,
                                                .field_name = cand_name,
                                                .word_idx = word_idx,
                                                .word_bits = cls.word_bits,
                                                .bit_offset = @intCast(bit_off),
                                                .width = @intCast(width_usize),
                                                .is_signed = cls.is_signed,
                                                .is_bool = cls.is_bool,
                                            };
                                            try local_specs.append(alloc, sp);
                                            try specs.append(alloc, sp);
                                        }
                                        bit_off += width_usize;
                                    }
                                } else {
                                    if (has_open_word) {
                                        const w_c = if (cur_word_bits == 64) "unsigned long long" else "unsigned int";
                                        try struct_fields_buf.appendSlice(alloc, try std.fmt.allocPrint(alloc, "    {s} __bf_w{d};\n", .{ w_c, word_idx }));
                                        word_idx += 1;
                                        bit_off = 0;
                                        has_open_word = false;
                                    }
                                    try struct_fields_buf.appendSlice(alloc, try std.fmt.allocPrint(alloc, "    {s};\n", .{d}));
                                }
                            }
                            if (any_bitfield_parsed) {
                                if (has_open_word) {
                                    const w_c = if (cur_word_bits == 64) "unsigned long long" else "unsigned int";
                                    try struct_fields_buf.appendSlice(alloc, try std.fmt.allocPrint(alloc, "    {s} __bf_w{d};\n", .{ w_c, word_idx }));
                                }

                                for (local_specs.items) |sp| {
                                    try emitSingleBitfieldHelperPair(alloc, &helpers_buf, sp);
                                }

                                struct_seq += 1;
                                const marker = try std.fmt.allocPrint(alloc, "/*__C2Z_BF_HELPERS_{d}__*/", .{struct_seq});
                                try deferred_helpers.append(alloc, .{
                                    .marker = marker,
                                    .helpers_code = try helpers_buf.toOwnedSlice(alloc),
                                });

                                if (is_typedef) {
                                    const actual_tag = if (opt_tag.len > 0) opt_tag else try std.fmt.allocPrint(alloc, "__c2z_anon_bf_{s}", .{opt_typedef_name});
                                    try rewritten_structs.appendSlice(alloc, try std.fmt.allocPrint(
                                        alloc,
                                        "typedef struct {s} {{\n{s}}} {s};\n{s}\n",
                                        .{ actual_tag, struct_fields_buf.items, opt_typedef_name, marker },
                                    ));
                                } else {
                                    try rewritten_structs.appendSlice(alloc, try std.fmt.allocPrint(
                                        alloc,
                                        "struct {s} {{\n{s}}};\n{s}\n",
                                        .{ opt_tag, struct_fields_buf.items, marker },
                                    ));
                                }
                                i = after_b + 1;
                                continue;
                            }
                        }
                    }
                }
            }
        }
        try rewritten_structs.append(alloc, src[i]);
        i += 1;
    }

    if (specs.items.len == 0) return rewritten_structs.toOwnedSlice(alloc);
    const after_writes = try rewriteBitfieldWrites(alloc, rewritten_structs.items, specs.items);
    var cur_res = try rewriteBitfieldReads(alloc, after_writes, specs.items);

    // Splice helper bodies into markers AFTER user reads/writes are rewritten so helper bodies stay pristine
    for (deferred_helpers.items) |dh| {
        if (std.mem.indexOf(u8, cur_res, dh.marker)) |m_idx| {
            cur_res = try std.fmt.allocPrint(
                alloc,
                "{s}{s}{s}",
                .{ cur_res[0..m_idx], dh.helpers_code, cur_res[m_idx + dh.marker.len ..] },
            );
        }
    }
    return cur_res;
}

// ============================================================================
// 3. Arbitrary C `goto` Control-Flow Lowering
// ============================================================================

fn containsWordToken(src: []const u8, word: []const u8) bool {
    var i: usize = 0;
    while (i < src.len) {
        const next_i = skipStringOrComment(src, i);
        if (next_i > i) {
            i = next_i;
            continue;
        }
        if (isIdentStart(src[i])) {
            var j = i + 1;
            while (j < src.len and isIdentChar(src[j])) : (j += 1) {}
            if (std.mem.eql(u8, src[i..j], word)) return true;
            i = j;
            continue;
        }
        i += 1;
    }
    return false;
}

fn isCNonDeclKeyword(w: []const u8) bool {
    const KWS = [_][]const u8{
        "return", "goto", "break", "continue", "if", "for", "while", "do",
        "switch", "case", "default", "sizeof", "else", "typedef", "static",
        "extern", "__asm", "__asm__", "asm",
    };
    for (KWS) |kw| {
        if (std.mem.eql(u8, w, kw)) return true;
    }
    return false;
}

fn isCPureQualifierOrTag(w: []const u8) bool {
    const QS = [_][]const u8{
        "const", "volatile", "register", "restrict", "__restrict", "__restrict__",
        "struct", "union", "enum",
    };
    for (QS) |q| {
        if (std.mem.eql(u8, w, q)) return true;
    }
    return false;
}

fn isCTypeContinuationWord(w: []const u8) bool {
    if (isCPureQualifierOrTag(w)) return true;
    const TS = [_][]const u8{
        "unsigned", "signed", "short", "long", "int", "char",
        "float", "double", "_Bool", "bool",
    };
    for (TS) |t| {
        if (std.mem.eql(u8, w, t)) return true;
    }
    return false;
}

const SplitCDeclParts = struct {
    base_type: []const u8,
    decls_rest: []const u8,
};

fn splitCBaseTypeAndDeclarators(no_semi: []const u8) ?SplitCDeclParts {
    const tr = std.mem.trim(u8, no_semi, " \t\r\n");
    if (tr.len == 0 or !isIdentStart(tr[0])) return null;

    var j: usize = 1;
    while (j < tr.len and isIdentChar(tr[j])) : (j += 1) {}
    const w0 = tr[0..j];
    if (isCNonDeclKeyword(w0)) return null;

    var prev_word = w0;
    var pos = j;
    while (true) {
        while (pos < tr.len and isSpace(tr[pos])) : (pos += 1) {}
        if (pos >= tr.len) return null;
        if (tr[pos] == '*') {
            return .{
                .base_type = std.mem.trim(u8, tr[0..pos], " \t\r\n"),
                .decls_rest = std.mem.trim(u8, tr[pos..], " \t\r\n"),
            };
        }
        if (isIdentStart(tr[pos])) {
            var ne = pos + 1;
            while (ne < tr.len and isIdentChar(tr[ne])) : (ne += 1) {}
            const w_next = tr[pos..ne];
            if (isCPureQualifierOrTag(prev_word) or isCTypeContinuationWord(w_next)) {
                prev_word = w_next;
                pos = ne;
                continue;
            }
            return .{
                .base_type = std.mem.trim(u8, tr[0..pos], " \t\r\n"),
                .decls_rest = std.mem.trim(u8, tr[pos..], " \t\r\n"),
            };
        }
        return null;
    }
}

fn findTopLevelAssignEq(s: []const u8) ?usize {
    var p_depth: usize = 0;
    var b_depth: usize = 0;
    var i: usize = 0;
    while (i < s.len) {
        const ns = skipStringOrComment(s, i);
        if (ns > i) {
            i = ns;
            continue;
        }
        const ch = s[i];
        if (ch == '(') {
            p_depth += 1;
        } else if (ch == ')' and p_depth > 0) {
            p_depth -= 1;
        } else if (ch == '[') {
            b_depth += 1;
        } else if (ch == ']' and b_depth > 0) {
            b_depth -= 1;
        } else if (ch == '=' and p_depth == 0 and b_depth == 0) {
            const prev_eq = i > 0 and (s[i - 1] == '=' or s[i - 1] == '!' or s[i - 1] == '<' or s[i - 1] == '>');
            const next_eq = (i + 1 < s.len and s[i + 1] == '=');
            if (!prev_eq and !next_eq) return i;
        }
        i += 1;
    }
    return null;
}

fn extractDeclaratorVarName(lhs_raw: []const u8) ?[]const u8 {
    var p: usize = 0;
    const s = std.mem.trim(u8, lhs_raw, " \t\r\n");
    if (s.len == 0) return null;
    if (std.mem.indexOfScalar(u8, s, '(') != null or std.mem.indexOfScalar(u8, s, '[') != null) return null;
    while (p < s.len) {
        while (p < s.len and (isSpace(s[p]) or s[p] == '*')) : (p += 1) {}
        if (p >= s.len or !isIdentStart(s[p])) return null;
        var e = p + 1;
        while (e < s.len and isIdentChar(s[e])) : (e += 1) {}
        const w = s[p..e];
        const rest = std.mem.trim(u8, s[e..], " \t\r\n");
        if (rest.len == 0) {
            if (isCNonDeclKeyword(w) or isCTypeContinuationWord(w)) return null;
            return w;
        }
        if (std.mem.eql(u8, w, "const") or std.mem.eql(u8, w, "volatile") or
            std.mem.eql(u8, w, "restrict") or std.mem.eql(u8, w, "__restrict") or std.mem.eql(u8, w, "__restrict__"))
        {
            p = e;
            continue;
        }
        return null;
    }
    return null;
}

fn tryHoistCLocalDecl(
    alloc: Allocator,
    st: []const u8,
    hoisted_decls: *std.ArrayListUnmanaged(u8),
    switch_cases: *std.ArrayListUnmanaged(u8),
) !bool {
    if (st.len < 2 or st[st.len - 1] != ';') return false;
    if (std.mem.indexOfScalar(u8, st, '{') != null) return false;
    const no_semi = st[0 .. st.len - 1];
    const split = splitCBaseTypeAndDeclarators(no_semi) orelse return false;
    const parts = try splitCallArgs(alloc, split.decls_rest);
    if (parts.len == 0) return false;

    const ParsedItem = struct {
        lhs_decl: []const u8,
        var_name: []const u8,
        opt_rhs: ?[]const u8,
    };
    var parsed: std.ArrayListUnmanaged(ParsedItem) = .empty;
    for (parts) |raw_d| {
        const eq_opt = findTopLevelAssignEq(raw_d);
        const lhs_d = if (eq_opt) |eq_i| std.mem.trim(u8, raw_d[0..eq_i], " \t\r\n") else std.mem.trim(u8, raw_d, " \t\r\n");
        const opt_rhs = if (eq_opt) |eq_i| std.mem.trim(u8, raw_d[eq_i + 1 ..], " \t\r\n") else null;
        const vname = extractDeclaratorVarName(lhs_d) orelse return false;
        try parsed.append(alloc, .{
            .lhs_decl = lhs_d,
            .var_name = vname,
            .opt_rhs = opt_rhs,
        });
    }

    for (parsed.items) |pi| {
        try hoisted_decls.appendSlice(alloc, try std.fmt.allocPrint(alloc, "    {s} {s};\n", .{ split.base_type, pi.lhs_decl }));
        if (pi.opt_rhs) |rhs| {
            try switch_cases.appendSlice(alloc, try std.fmt.allocPrint(alloc, "            {s} = {s};\n", .{ pi.var_name, rhs }));
        }
    }
    return true;
}

const LabelId = struct {
    name: []const u8,
    id: usize,
};

fn lookupLabelId(labels: []const LabelId, name: []const u8) ?usize {
    for (labels) |l| {
        if (std.mem.eql(u8, l.name, name)) return l.id;
    }
    return null;
}

fn flattenIfElseLeadingLabels(alloc: Allocator, body: []const u8) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    var i: usize = 0;
    var b_depth: usize = 0;
    var p_depth: usize = 0;
    var seq: usize = 0;
    var prev_word: []const u8 = "";

    while (i < body.len) {
        const ns = skipStringOrComment(body, i);
        if (ns > i) {
            try out.appendSlice(alloc, body[i..ns]);
            i = ns;
            continue;
        }
        const ch = body[i];
        if (ch == '(') {
            p_depth += 1;
            prev_word = "";
            try out.append(alloc, ch);
            i += 1;
            continue;
        }
        if (ch == ')' and p_depth > 0) {
            p_depth -= 1;
            prev_word = "";
            try out.append(alloc, ch);
            i += 1;
            continue;
        }
        if (ch == '{') {
            b_depth += 1;
            prev_word = "";
            try out.append(alloc, ch);
            i += 1;
            continue;
        }
        if (ch == '}' and b_depth > 0) {
            b_depth -= 1;
            prev_word = "";
            try out.append(alloc, ch);
            i += 1;
            continue;
        }
        if (b_depth == 0 and p_depth == 0 and isIdentStart(ch)) {
            var j = i + 1;
            while (j < body.len and isIdentChar(body[j])) : (j += 1) {}
            const word = body[i..j];
            if (std.mem.eql(u8, word, "if") and !std.mem.eql(u8, prev_word, "else")) {
                var k = j;
                while (k < body.len and isSpace(body[k])) : (k += 1) {}
                if (k < body.len and body[k] == '(') {
                    if (findMatchingDelim(body, k, '(', ')')) |close_cond| {
                        var tb = close_cond + 1;
                        while (tb < body.len and isSpace(body[tb])) : (tb += 1) {}
                        if (tb < body.len and body[tb] == '{') {
                            if (findMatchingDelim(body, tb, '{', '}')) |close_then| {
                                var el = close_then + 1;
                                while (el < body.len and isSpace(body[el])) : (el += 1) {}
                                if (el + 4 <= body.len and std.mem.eql(u8, body[el .. el + 4], "else") and
                                    (el + 4 == body.len or !isIdentChar(body[el + 4])))
                                {
                                    var eb = el + 4;
                                    while (eb < body.len and isSpace(body[eb])) : (eb += 1) {}
                                    if (eb < body.len and body[eb] == '{') {
                                        if (findMatchingDelim(body, eb, '{', '}')) |close_else| {
                                            const else_inner = body[eb + 1 .. close_else];
                                            var li: usize = 0;
                                            while (li < else_inner.len) {
                                                while (li < else_inner.len and isSpace(else_inner[li])) : (li += 1) {}
                                                const n_sc = skipStringOrComment(else_inner, li);
                                                if (n_sc > li) {
                                                    li = n_sc;
                                                    continue;
                                                }
                                                break;
                                            }
                                            if (li < else_inner.len and isIdentStart(else_inner[li])) {
                                                var le = li + 1;
                                                while (le < else_inner.len and isIdentChar(else_inner[le])) : (le += 1) {}
                                                const cand_lbl = else_inner[li..le];
                                                var col = le;
                                                while (col < else_inner.len and (else_inner[col] == ' ' or else_inner[col] == '\t')) : (col += 1) {}
                                                if (col < else_inner.len and else_inner[col] == ':' and
                                                    !std.mem.eql(u8, cand_lbl, "case") and !std.mem.eql(u8, cand_lbl, "default"))
                                                {
                                                    seq += 1;
                                                    const after_lbl = try std.fmt.allocPrint(alloc, "__c2z_after_else_{d}", .{seq});
                                                    const cond_s = body[k .. close_cond + 1];
                                                    const then_s = body[tb + 1 .. close_then];
                                                    try out.appendSlice(alloc, try std.fmt.allocPrint(
                                                        alloc,
                                                        "if {s} {{\n{s}\n goto {s};\n}}\n{s}\n{s}: ;\n",
                                                        .{ cond_s, then_s, after_lbl, else_inner, after_lbl },
                                                    ));
                                                    prev_word = "";
                                                    i = close_else + 1;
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
            prev_word = word;
            try out.appendSlice(alloc, word);
            i = j;
            continue;
        }
        if (!isSpace(ch)) prev_word = "";
        try out.append(alloc, ch);
        i += 1;
    }
    return out.toOwnedSlice(alloc);
}

fn rewriteStmtGotosAndLoops(alloc: Allocator, stmt: []const u8, labels: []const LabelId, loop_depth: usize) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    var i: usize = 0;
    while (i < stmt.len) {
        const next_i = skipStringOrComment(stmt, i);
        if (next_i > i) {
            try out.appendSlice(alloc, stmt[i..next_i]);
            i = next_i;
            continue;
        }
        if (isIdentStart(stmt[i])) {
            var j = i + 1;
            while (j < stmt.len and isIdentChar(stmt[j])) : (j += 1) {}
            const word = stmt[i..j];

            if (std.mem.eql(u8, word, "goto")) {
                var k = j;
                while (k < stmt.len and isSpace(stmt[k])) : (k += 1) {}
                var l_end = k;
                while (l_end < stmt.len and isIdentChar(stmt[l_end])) : (l_end += 1) {}
                const target = stmt[k..l_end];
                var semi = l_end;
                while (semi < stmt.len and isSpace(stmt[semi])) : (semi += 1) {}
                if (semi < stmt.len and stmt[semi] == ';') {
                    if (lookupLabelId(labels, target)) |lid| {
                        if (loop_depth == 0) {
                            try out.appendSlice(alloc, try std.fmt.allocPrint(alloc, "{{ __c2z_pc = {d}; break; }}", .{lid}));
                        } else {
                            try out.appendSlice(alloc, try std.fmt.allocPrint(alloc, "{{ __c2z_pc = {d}; __c2z_jmp = 1; break; }}", .{lid}));
                        }
                        i = semi + 1;
                        continue;
                    }
                }
            }

            if (std.mem.eql(u8, word, "while") or std.mem.eql(u8, word, "for") or std.mem.eql(u8, word, "switch")) {
                var k = j;
                while (k < stmt.len and isSpace(stmt[k])) : (k += 1) {}
                if (k < stmt.len and stmt[k] == '(') {
                    if (findMatchingDelim(stmt, k, '(', ')')) |close_p| {
                        var b = close_p + 1;
                        while (b < stmt.len and isSpace(stmt[b])) : (b += 1) {}
                        if (b < stmt.len and stmt[b] == '{') {
                            if (findMatchingDelim(stmt, b, '{', '}')) |close_b| {
                                const inner_rewritten = try rewriteStmtGotosAndLoops(alloc, stmt[b + 1 .. close_b], labels, loop_depth + 1);
                                try out.appendSlice(alloc, stmt[i .. b + 1]);
                                try out.appendSlice(alloc, inner_rewritten);
                                try out.append(alloc, '}');
                                try out.appendSlice(alloc, "\n            if (__c2z_jmp != 0) { break; }");
                                i = close_b + 1;
                                continue;
                            }
                        }
                    }
                }
            }

            if (std.mem.eql(u8, word, "do")) {
                var b = j;
                while (b < stmt.len and isSpace(stmt[b])) : (b += 1) {}
                if (b < stmt.len and stmt[b] == '{') {
                    if (findMatchingDelim(stmt, b, '{', '}')) |close_b| {
                        var w = close_b + 1;
                        while (w < stmt.len and isSpace(stmt[w])) : (w += 1) {}
                        if (w + 5 <= stmt.len and std.mem.eql(u8, stmt[w .. w + 5], "while") and
                            (w + 5 == stmt.len or !isIdentChar(stmt[w + 5])))
                        {
                            var wp = w + 5;
                            while (wp < stmt.len and isSpace(stmt[wp])) : (wp += 1) {}
                            if (wp < stmt.len and stmt[wp] == '(') {
                                if (findMatchingDelim(stmt, wp, '(', ')')) |close_wp| {
                                    var semi_w = close_wp + 1;
                                    while (semi_w < stmt.len and isSpace(stmt[semi_w])) : (semi_w += 1) {}
                                    if (semi_w < stmt.len and stmt[semi_w] == ';') {
                                        const inner_do = try rewriteStmtGotosAndLoops(alloc, stmt[b + 1 .. close_b], labels, loop_depth + 1);
                                        try out.appendSlice(alloc, stmt[i .. b + 1]);
                                        try out.appendSlice(alloc, inner_do);
                                        try out.appendSlice(alloc, stmt[close_b .. semi_w + 1]);
                                        try out.appendSlice(alloc, " if (__c2z_jmp != 0) { break; }");
                                        i = semi_w + 1;
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            try out.appendSlice(alloc, word);
            i = j;
            continue;
        }
        try out.append(alloc, stmt[i]);
        i += 1;
    }
    return out.toOwnedSlice(alloc);
}

const BodyItem = union(enum) {
    label: []const u8,
    pp_directive: []const u8,
    stmt: []const u8,
};

fn isAtLineStart(src: []const u8, idx: usize) bool {
    var k = idx;
    while (k > 0) {
        k -= 1;
        if (src[k] == '\n') return true;
        if (src[k] != ' ' and src[k] != '\t' and src[k] != '\r') return false;
    }
    return true;
}

fn splitTopLevelItemsAndLabels(alloc: Allocator, body: []const u8) ![]const BodyItem {
    var items: std.ArrayListUnmanaged(BodyItem) = .empty;
    var i: usize = 0;
    while (i < body.len) {
        while (i < body.len and isSpace(body[i])) : (i += 1) {}
        if (i >= body.len) break;
        const nc = skipStringOrComment(body, i);
        if (nc > i) {
            i = nc;
            continue;
        }

        if (body[i] == '#' and isAtLineStart(body, i)) {
            var line_end = i;
            while (true) {
                while (line_end < body.len and body[line_end] != '\n') : (line_end += 1) {}
                var back = line_end;
                while (back > i and (body[back - 1] == '\r' or body[back - 1] == ' ' or body[back - 1] == '\t')) : (back -= 1) {}
                if (back > i and body[back - 1] == '\\' and line_end < body.len) {
                    line_end += 1;
                    continue;
                }
                break;
            }
            try items.append(alloc, .{ .pp_directive = std.mem.trimEnd(u8, body[i..line_end], "\r") });
            i = if (line_end < body.len) line_end + 1 else body.len;
            continue;
        }

        if (isIdentStart(body[i])) {
            var j = i + 1;
            while (j < body.len and isIdentChar(body[j])) : (j += 1) {}
            const word = body[i..j];
            var k = j;
            while (k < body.len and (body[k] == ' ' or body[k] == '\t')) : (k += 1) {}
            if (k < body.len and body[k] == ':' and !std.mem.eql(u8, word, "default") and !std.mem.eql(u8, word, "case")) {
                try items.append(alloc, .{ .label = word });
                i = k + 1;
                continue;
            }
        }

        const stmt_start = i;
        const starts_with_do = (stmt_start + 2 < body.len and std.mem.eql(u8, body[stmt_start .. stmt_start + 2], "do") and !isIdentChar(body[stmt_start + 2]));
        var p_depth: usize = 0;
        var b_depth: usize = 0;
        while (i < body.len) {
            const ns = skipStringOrComment(body, i);
            if (ns > i) {
                i = ns;
                continue;
            }
            const ch = body[i];
            if (ch == '(') {
                p_depth += 1;
            } else if (ch == ')' and p_depth > 0) {
                p_depth -= 1;
            } else if (ch == '{') {
                b_depth += 1;
            } else if (ch == '}' and b_depth > 0) {
                b_depth -= 1;
                if (b_depth == 0 and p_depth == 0) {
                    var look = i + 1;
                    while (look < body.len and isSpace(body[look])) : (look += 1) {}
                    if (look + 4 <= body.len and std.mem.eql(u8, body[look .. look + 4], "else") and
                        (look + 4 == body.len or !isIdentChar(body[look + 4])))
                    {
                        i = look + 4;
                        continue;
                    }
                    if (starts_with_do and look + 5 <= body.len and std.mem.eql(u8, body[look .. look + 5], "while") and
                        (look + 5 == body.len or !isIdentChar(body[look + 5])))
                    {
                        i = look + 5;
                        continue;
                    }
                    i += 1;
                    break;
                }
            } else if (ch == ';' and b_depth == 0 and p_depth == 0) {
                i += 1;
                break;
            }
            i += 1;
        }
        const st = std.mem.trim(u8, body[stmt_start..i], " \t\r\n");
        if (st.len > 0) {
            try items.append(alloc, .{ .stmt = st });
        }
    }
    return items.toOwnedSlice(alloc);
}

fn transformSingleGotoBody(alloc: Allocator, raw_body: []const u8) ![]u8 {
    const body = try flattenIfElseLeadingLabels(alloc, raw_body);
    const items = try splitTopLevelItemsAndLabels(alloc, body);
    var labels: std.ArrayListUnmanaged(LabelId) = .empty;
    var next_id: usize = 1;
    for (items) |it| {
        switch (it) {
            .label => |lname| {
                if (lookupLabelId(labels.items, lname) == null) {
                    try labels.append(alloc, .{ .name = lname, .id = next_id });
                    next_id += 1;
                }
            },
            .pp_directive, .stmt => {},
        }
    }
    if (labels.items.len == 0) return alloc.dupe(u8, raw_body);

    var hoisted_decls: std.ArrayListUnmanaged(u8) = .empty;
    var switch_cases: std.ArrayListUnmanaged(u8) = .empty;
    try switch_cases.appendSlice(alloc, "        case 0: ;\n");

    for (items) |it| {
        switch (it) {
            .label => |lname| {
                const lid = lookupLabelId(labels.items, lname).?;
                try switch_cases.appendSlice(alloc, try std.fmt.allocPrint(
                    alloc,
                    "            __c2z_pc = {d}; break;\n        case {d}: ;\n",
                    .{ lid, lid },
                ));
            },
            .pp_directive => |pp| {
                try switch_cases.appendSlice(alloc, try std.fmt.allocPrint(alloc, "{s}\n", .{pp}));
            },
            .stmt => |st| {
                if (try tryHoistCLocalDecl(alloc, st, &hoisted_decls, &switch_cases)) {
                    continue;
                }
                const rw = try rewriteStmtGotosAndLoops(alloc, st, labels.items, 0);
                try switch_cases.appendSlice(alloc, try std.fmt.allocPrint(alloc, "            {s}\n", .{rw}));
            },
        }
    }

    try switch_cases.appendSlice(alloc, "            break;\n        default:\n            break;\n");

    return std.fmt.allocPrint(
        alloc,
        "\n{s}    int __c2z_pc = 0;\n    int __c2z_jmp = 0;\n    while (1) {{\n        __c2z_jmp = 0;\n        switch (__c2z_pc) {{\n{s}        }}\n    }}\n",
        .{ hoisted_decls.items, switch_cases.items },
    );
}

fn lowerCGotoFunctions(alloc: Allocator, src: []const u8) ![]u8 {
    if (!containsWordToken(src, "goto")) return alloc.dupe(u8, src);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    var i: usize = 0;
    while (i < src.len) {
        const next_i = skipStringOrComment(src, i);
        if (next_i > i) {
            try out.appendSlice(alloc, src[i..next_i]);
            i = next_i;
            continue;
        }
        if (src[i] == '#' and isAtLineStart(src, i)) {
            var le = i;
            while (le < src.len and src[le] != '\n') : (le += 1) {}
            const dir = std.mem.trim(u8, src[i + 1 .. le], " \t\r");
            if (std.mem.startsWith(u8, dir, "ifdef __cplusplus") or std.mem.startsWith(u8, dir, "if defined(__cplusplus)")) {
                var depth_pp: usize = 1;
                var cur = if (le < src.len) le + 1 else src.len;
                while (cur < src.len and depth_pp > 0) {
                    var nle = cur;
                    while (nle < src.len and src[nle] != '\n') : (nle += 1) {}
                    const ltrim = std.mem.trimStart(u8, src[cur..nle], " \t\r");
                    if (ltrim.len > 0 and ltrim[0] == '#') {
                        const d2 = std.mem.trimStart(u8, ltrim[1..], " \t");
                        if (std.mem.startsWith(u8, d2, "if")) {
                            depth_pp += 1;
                        } else if (std.mem.startsWith(u8, d2, "endif")) {
                            depth_pp -= 1;
                        }
                    }
                    cur = if (nle < src.len) nle + 1 else src.len;
                }
                try out.appendSlice(alloc, src[i..cur]);
                i = cur;
                continue;
            }
        }
        if (src[i] == '{') {
            var prev = i;
            while (prev > 0 and isSpace(src[prev - 1])) : (prev -= 1) {}
            const is_fn_body = prev > 0 and src[prev - 1] == ')';
            if (findMatchingDelim(src, i, '{', '}')) |close_b| {
                const body = src[i + 1 .. close_b];
                if (is_fn_body and containsWordToken(body, "goto")) {
                    const lowered = try transformSingleGotoBody(alloc, body);
                    try out.append(alloc, '{');
                    try out.appendSlice(alloc, lowered);
                    try out.append(alloc, '}');
                } else {
                    try out.appendSlice(alloc, src[i .. close_b + 1]);
                }
                i = close_b + 1;
                continue;
            }
        }
        try out.append(alloc, src[i]);
        i += 1;
    }
    return out.toOwnedSlice(alloc);
}

pub const FixedArrayParamHint = struct {
    fn_name: []u8,
    param_idx: usize,
    param_name: []u8,
    len: usize,
};

pub const Phase1Report = struct {
    normalized_c: []u8,
    atomics_rewritten: bool,
    bitfields_rewritten: bool,
    gotos_rewritten: bool,
    fixed_array_params: []FixedArrayParamHint = &.{},

    pub fn deinit(self: Phase1Report, gpa: Allocator) void {
        gpa.free(self.normalized_c);
        freeFixedArrayParamHints(gpa, self.fixed_array_params);
    }
};

pub fn freeFixedArrayParamHints(gpa: Allocator, hints: []FixedArrayParamHint) void {
    if (hints.len == 0) return;
    for (hints) |h| {
        gpa.free(h.fn_name);
        if (h.param_name.len > 0) gpa.free(h.param_name);
    }
    gpa.free(hints);
}

fn blankDeadIfZeroAndDirectives(alloc: Allocator, src: []const u8) ![]u8 {
    var out = try alloc.dupe(u8, src);
    var i: usize = 0;

    // Step 1: Blank comments and string/character literals while preserving newlines
    while (i < out.len) {
        if (i + 1 < out.len and out[i] == '/' and out[i + 1] == '/') {
            while (i < out.len and out[i] != '\n') : (i += 1) {
                out[i] = ' ';
            }
            continue;
        }
        if (i + 1 < out.len and out[i] == '/' and out[i + 1] == '*') {
            out[i] = ' ';
            out[i + 1] = ' ';
            i += 2;
            while (i + 1 < out.len) : (i += 1) {
                if (out[i] == '*' and out[i + 1] == '/') {
                    out[i] = ' ';
                    out[i + 1] = ' ';
                    i += 2;
                    break;
                }
                if (out[i] != '\n') out[i] = ' ';
            }
            continue;
        }
        if (out[i] == '"' or out[i] == '\'') {
            const q = out[i];
            out[i] = ' ';
            i += 1;
            while (i < out.len) : (i += 1) {
                if (out[i] == '\\' and i + 1 < out.len) {
                    if (out[i] != '\n') out[i] = ' ';
                    if (out[i + 1] != '\n') out[i + 1] = ' ';
                    i += 1;
                    continue;
                }
                if (out[i] == q) {
                    out[i] = ' ';
                    i += 1;
                    break;
                }
                if (out[i] != '\n') out[i] = ' ';
            }
            continue;
        }
        i += 1;
    }

    // Step 2: Blank `#if 0 ... (#else|#elif|#endif)` dead branches (handles unbalanced braces inside `#if 0`)
    // and blank all `#...` preprocessor lines (including `\` line continuations).
    var line_start: usize = 0;
    var dead_if0_depth: usize = 0;
    var in_dead_if0_branch = false;

    while (line_start < out.len) {
        var line_end = line_start;
        while (true) {
            while (line_end < out.len and out[line_end] != '\n') : (line_end += 1) {}
            var back = line_end;
            while (back > line_start and (out[back - 1] == '\r' or out[back - 1] == ' ' or out[back - 1] == '\t')) : (back -= 1) {}
            if (back > line_start and out[back - 1] == '\\' and line_end < out.len) {
                line_end += 1;
                continue;
            }
            break;
        }

        const line = out[line_start..line_end];
        const trimmed = std.mem.trimStart(u8, line, " \t\r");

        if (trimmed.len > 0 and trimmed[0] == '#') {
            const dir = std.mem.trimStart(u8, trimmed[1..], " \t");
            if (in_dead_if0_branch) {
                if (std.mem.startsWith(u8, dir, "if")) {
                    dead_if0_depth += 1;
                } else if (std.mem.startsWith(u8, dir, "endif")) {
                    if (dead_if0_depth == 1) {
                        dead_if0_depth = 0;
                        in_dead_if0_branch = false;
                    } else if (dead_if0_depth > 1) {
                        dead_if0_depth -= 1;
                    }
                } else if ((std.mem.startsWith(u8, dir, "else") or std.mem.startsWith(u8, dir, "elif")) and dead_if0_depth == 1) {
                    in_dead_if0_branch = false;
                    dead_if0_depth = 0;
                }
            } else if (std.mem.startsWith(u8, dir, "if")) {
                const cond = std.mem.trim(u8, dir[2..], " \t\r\n");
                if (std.mem.eql(u8, cond, "0")) {
                    in_dead_if0_branch = true;
                    dead_if0_depth = 1;
                }
            }
            for (out[line_start..line_end]) |*ch| {
                if (ch.* != '\n') ch.* = ' ';
            }
        } else if (in_dead_if0_branch) {
            for (out[line_start..line_end]) |*ch| {
                if (ch.* != '\n') ch.* = ' ';
            }
        }

        line_start = if (line_end < out.len) line_end + 1 else out.len;
    }

    return out;
}

fn stripCIntSuffix(tok: []const u8) []const u8 {
    var end = tok.len;
    while (end > 0) {
        const c = tok[end - 1];
        if (c == 'u' or c == 'U' or c == 'l' or c == 'L') {
            end -= 1;
        } else break;
    }
    return tok[0..end];
}

fn evalCConstIntExpr(raw_expr: []const u8, macros: *const std.StringHashMapUnmanaged(usize), depth: usize) ?usize {
    if (depth > 8) return null;
    var s = std.mem.trim(u8, raw_expr, " \t\r\n");
    if (s.len == 0) return null;

    // Strip balanced outer parentheses
    while (s.len >= 2 and s[0] == '(' and s[s.len - 1] == ')') {
        if (findMatchingDelim(s, 0, '(', ')')) |close_idx| {
            if (close_idx == s.len - 1) {
                s = std.mem.trim(u8, s[1 .. s.len - 1], " \t\r\n");
                continue;
            }
        }
        break;
    }
    if (s.len == 0) return null;

    // Scan binary operators at paren depth 0 (`<<`, `+`, `-`, `*`, `/`)
    const Ops = [_][]const u8{ "<<", "+", "-", "*", "/" };
    for (Ops) |op| {
        var pdepth: usize = 0;
        var idx: usize = s.len;
        while (idx > 0) {
            idx -= 1;
            const ch = s[idx];
            if (ch == ')') pdepth += 1 else if (ch == '(' and pdepth > 0) pdepth -= 1;
            if (pdepth != 0) continue;
            if (op.len == 2) {
                if (idx + 2 <= s.len and std.mem.eql(u8, s[idx .. idx + 2], op) and idx > 0) {
                    const lv = evalCConstIntExpr(s[0..idx], macros, depth + 1) orelse return null;
                    const rv = evalCConstIntExpr(s[idx + 2 ..], macros, depth + 1) orelse return null;
                    if (rv >= 32) return null;
                    return lv << @intCast(rv);
                }
            } else if (ch == op[0] and idx > 0) {
                // Ensure `<` in `<<` or `>` in `>>` isn't mistaken
                const lv = evalCConstIntExpr(s[0..idx], macros, depth + 1) orelse return null;
                const rv = evalCConstIntExpr(s[idx + 1 ..], macros, depth + 1) orelse return null;
                return switch (ch) {
                    '+' => lv +| rv,
                    '-' => if (lv >= rv) lv - rv else null,
                    '*' => lv *| rv,
                    '/' => if (rv > 0) lv / rv else null,
                    else => null,
                };
            }
        }
    }

    if (isIdentStart(s[0])) {
        for (s) |ch| {
            if (!isIdentChar(ch)) return null;
        }
        return macros.get(s);
    }

    const num_core = stripCIntSuffix(s);
    if (num_core.len == 0) return null;
    return std.fmt.parseInt(usize, num_core, 0) catch null;
}

fn collectCIntegerDefines(alloc: Allocator, c_sources: []const []const u8, macros: *std.StringHashMapUnmanaged(usize)) !void {
    for (c_sources) |src| {
        var it = std.mem.splitScalar(u8, src, '\n');
        while (it.next()) |raw_line| {
            var line = raw_line;
            if (std.mem.indexOf(u8, line, "//")) |ci| line = line[0..ci];
            if (std.mem.indexOf(u8, line, "/*")) |ci| line = line[0..ci];
            const t = std.mem.trim(u8, line, " \t\r");
            if (t.len == 0 or t[0] != '#') continue;
            const after_hash = std.mem.trimStart(u8, t[1..], " \t");
            if (!std.mem.startsWith(u8, after_hash, "define")) continue;
            if (after_hash.len <= 6 or !isSpace(after_hash[6])) continue;
            const rest = std.mem.trimStart(u8, after_hash[6..], " \t");
            if (rest.len == 0 or !isIdentStart(rest[0])) continue;
            var ne: usize = 0;
            while (ne < rest.len and isIdentChar(rest[ne])) : (ne += 1) {}
            // Skip function-like macros `#define FOO(x)`
            if (ne < rest.len and rest[ne] == '(') continue;
            const mname = rest[0..ne];
            const val_s = std.mem.trim(u8, rest[ne..], " \t\r");
            if (evalCConstIntExpr(val_s, macros, 0)) |v| {
                if (v >= 1 and v <= 1_048_576) {
                    try macros.put(alloc, mname, v);
                }
            }
        }
    }
}

fn isCControlOrAttrWord(w: []const u8) bool {
    const WORDS = [_][]const u8{
        "if",          "while",         "for",        "switch",         "return",
        "sizeof",      "_Alignof",      "alignof",    "__attribute__",  "__attribute",
        "_Static_assert", "static_assert", "asm",     "__asm__",        "__asm",
        "typedef",     "typeof",        "__typeof__",
    };
    for (WORDS) |kw| {
        if (std.mem.eql(u8, w, kw)) return true;
    }
    return false;
}

fn stripCArrayBracketQualifiers(raw_inner: []const u8) []const u8 {
    var cur = std.mem.trim(u8, raw_inner, " \t\r\n");
    const QUALS = [_][]const u8{ "static", "const", "volatile", "restrict", "__restrict__", "__restrict" };
    var changed = true;
    while (changed) {
        changed = false;
        for (QUALS) |q| {
            if (std.mem.startsWith(u8, cur, q) and cur.len > q.len and isSpace(cur[q.len])) {
                cur = std.mem.trimStart(u8, cur[q.len..], " \t\r\n");
                changed = true;
            } else if (std.mem.endsWith(u8, cur, q) and cur.len > q.len and isSpace(cur[cur.len - q.len - 1])) {
                cur = std.mem.trimEnd(u8, cur[0 .. cur.len - q.len], " \t\r\n");
                changed = true;
            }
        }
    }
    return cur;
}

fn extractParamNameBeforeBracket(decl_before_bracket: []const u8) []const u8 {
    const trimmed = std.mem.trim(u8, decl_before_bracket, " \t\r\n");
    if (trimmed.len == 0) return "";
    // Reject multi-dimensional `a[M][N]` or function-pointer `(*cb)`
    if (trimmed[trimmed.len - 1] == ']' or std.mem.indexOfScalar(u8, trimmed, '(') != null) return "";

    const name_end = trimmed.len;
    var name_start = name_end;
    while (name_start > 0 and isIdentChar(trimmed[name_start - 1])) : (name_start -= 1) {}
    if (name_start == name_end) return "";
    const cand_name = trimmed[name_start..name_end];

    // Verify there is at least one non-qualifier type token before `cand_name`
    // (distinguishes `uint8_t digest[20]` from unnamed `const unsigned char[64]`!).
    const prefix = std.mem.trim(u8, trimmed[0..name_start], " \t\r\n*");
    if (prefix.len == 0) return "";

    const PURE_MODIFIERS = [_][]const u8{
        "const", "volatile", "restrict", "__restrict", "__restrict__",
        "register", "struct", "union", "enum",
    };
    // Note: in `unsigned i[4]`, `unsigned` alone CAN be a C type specifier, whereas in `const unsigned char[64]`,
    // `cand_name` would be `char` (a C builtin type keyword)! Reject C type keywords as `cand_name`.
    const C_TYPE_KEYWORDS = [_][]const u8{
        "void", "char", "short", "int", "long", "float", "double", "signed", "unsigned", "_Bool", "bool",
        "size_t", "ssize_t", "ptrdiff_t", "intptr_t", "uintptr_t",
        "uint8_t", "uint16_t", "uint32_t", "uint64_t",
        "int8_t", "int16_t", "int32_t", "int64_t",
    };
    for (C_TYPE_KEYWORDS) |tkw| {
        if (std.mem.eql(u8, cand_name, tkw)) return "";
    }

    var tok_i: usize = 0;
    var non_mod_tokens: usize = 0;
    while (tok_i < prefix.len) {
        if (!isIdentStart(prefix[tok_i])) {
            tok_i += 1;
            continue;
        }
        var te = tok_i;
        while (te < prefix.len and isIdentChar(prefix[te])) : (te += 1) {}
        const w = prefix[tok_i..te];
        var is_mod = false;
        for (PURE_MODIFIERS) |m| {
            if (std.mem.eql(u8, w, m)) {
                is_mod = true;
                break;
            }
        }
        if (!is_mod) non_mod_tokens += 1;
        tok_i = te;
    }
    return if (non_mod_tokens > 0) cand_name else "";
}

pub fn extractFixedArrayParamHints(gpa: Allocator, c_sources: []const []const u8) ![]FixedArrayParamHint {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var macros: std.StringHashMapUnmanaged(usize) = .empty;
    try collectCIntegerDefines(a, c_sources, &macros);

    const Key = struct {
        fn_name: []const u8,
        param_idx: usize,
    };
    const Val = struct {
        param_name: []const u8,
        len: usize,
        conflict: bool,
    };
    var seen: std.ArrayListUnmanaged(struct { k: Key, v: Val }) = .empty;

    for (c_sources) |raw_src| {
        const clean = try blankDeadIfZeroAndDirectives(a, raw_src);
        var brace_depth: usize = 0;
        var stmt_start: usize = 0;
        var i: usize = 0;
        while (i < clean.len) {
            const ch = clean[i];
            if (ch == '{') {
                if (brace_depth == 0) {
                    const header = std.mem.trim(u8, clean[stmt_start..i], " \t\r\n");
                    try inspectPotentialFnHeader(a, header, &macros, &seen);
                }
                brace_depth += 1;
                i += 1;
                continue;
            }
            if (ch == '}') {
                if (brace_depth > 0) brace_depth -= 1;
                if (brace_depth == 0) stmt_start = i + 1;
                i += 1;
                continue;
            }
            if (ch == ';' and brace_depth == 0) {
                const header = std.mem.trim(u8, clean[stmt_start..i], " \t\r\n");
                try inspectPotentialFnHeader(a, header, &macros, &seen);
                stmt_start = i + 1;
                i += 1;
                continue;
            }
            i += 1;
        }
    }

    var valid_count: usize = 0;
    for (seen.items) |item| {
        if (!item.v.conflict) valid_count += 1;
    }
    if (valid_count == 0) return &.{};

    var out = try gpa.alloc(FixedArrayParamHint, valid_count);
    var out_i: usize = 0;
    for (seen.items) |item| {
        if (item.v.conflict) continue;
        out[out_i] = .{
            .fn_name = try gpa.dupe(u8, item.k.fn_name),
            .param_idx = item.k.param_idx,
            .param_name = if (item.v.param_name.len > 0) try gpa.dupe(u8, item.v.param_name) else &.{},
            .len = item.v.len,
        };
        out_i += 1;
    }
    return out;
}

fn inspectPotentialFnHeader(
    a: Allocator,
    header_raw: []const u8,
    macros: *const std.StringHashMapUnmanaged(usize),
    seen: anytype,
) !void {
    var h = std.mem.trim(u8, header_raw, " \t\r\n");
    if (h.len == 0) return;
    if (containsWordToken(h, "typedef") or std.mem.indexOfScalar(u8, h, '=') != null) return;

    // Strip trailing `__attribute__((...))` if present
    while (std.mem.endsWith(u8, h, ")")) {
        // Find matching `(` for trailing `)`
        var pdepth: usize = 0;
        var open_idx: ?usize = null;
        var k: usize = h.len;
        while (k > 0) {
            k -= 1;
            if (h[k] == ')') pdepth += 1 else if (h[k] == '(') {
                pdepth -= 1;
                if (pdepth == 0) {
                    open_idx = k;
                    break;
                }
            }
        }
        const op = open_idx orelse return;
        const before_p = std.mem.trimEnd(u8, h[0..op], " \t\r\n");
        var ns = before_p.len;
        while (ns > 0 and isIdentChar(before_p[ns - 1])) : (ns -= 1) {}
        const word = before_p[ns..];
        if (std.mem.eql(u8, word, "__attribute__") or std.mem.eql(u8, word, "__attribute")) {
            h = std.mem.trimEnd(u8, before_p[0..ns], " \t\r\n");
            continue;
        }
        // Found main parameter list `word ( ... )`!
        if (word.len == 0 or isCControlOrAttrWord(word)) return;
        // Must have return type token(s) before `word`
        const ret_part = std.mem.trim(u8, before_p[0..ns], " \t\r\n");
        if (ret_part.len == 0) return;

        const params_inside = h[op + 1 .. h.len - 1];
        const parts = try splitCallArgs(a, params_inside);
        if (parts.len == 1 and std.mem.eql(u8, parts[0], "void")) return;

        for (parts, 0..) |raw_p, pidx| {
            const p = std.mem.trim(u8, raw_p, " \t\r\n");
            if (p.len == 0 or std.mem.eql(u8, p, "...") or p[p.len - 1] != ']') continue;
            // Find matching `[` for trailing `]`
            var bdepth: usize = 0;
            var bopen: ?usize = null;
            var bi: usize = p.len;
            while (bi > 0) {
                bi -= 1;
                if (p[bi] == ']') bdepth += 1 else if (p[bi] == '[') {
                    bdepth -= 1;
                    if (bdepth == 0) {
                        bopen = bi;
                        break;
                    }
                }
            }
            const bo = bopen orelse continue;
            const before_b = std.mem.trimEnd(u8, p[0..bo], " \t\r\n");
            if (before_b.len == 0 or before_b[before_b.len - 1] == ']' or std.mem.indexOfScalar(u8, before_b, '(') != null) continue;

            const inner_expr = stripCArrayBracketQualifiers(p[bo + 1 .. p.len - 1]);
            const arr_len = evalCConstIntExpr(inner_expr, macros, 0) orelse continue;
            if (arr_len < 2 or arr_len > 65536) continue;

            const pname = extractParamNameBeforeBracket(before_b);
            var matched_existing = false;
            for (seen.items) |*entry| {
                if (std.mem.eql(u8, entry.k.fn_name, word) and entry.k.param_idx == pidx) {
                    matched_existing = true;
                    if (entry.v.len != arr_len) {
                        entry.v.conflict = true;
                    } else if (entry.v.param_name.len == 0 and pname.len > 0) {
                        entry.v.param_name = pname;
                    }
                    break;
                }
            }
            if (!matched_existing) {
                try seen.append(a, .{
                    .k = .{ .fn_name = word, .param_idx = pidx },
                    .v = .{ .param_name = pname, .len = arr_len, .conflict = false },
                });
            }
        }
        return;
    }
}

pub fn normalizeCForAro(gpa: Allocator, raw_c: []const u8) !Phase1Report {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const s1 = try normalizeAtomics(a, raw_c);
    const s2 = try lowerCBitfields(a, s1);
    const s3 = try lowerCGotoFunctions(a, s2);
    const hints = try extractFixedArrayParamHints(gpa, &.{raw_c});

    return .{
        .normalized_c = try gpa.dupe(u8, s3),
        .atomics_rewritten = !std.mem.eql(u8, raw_c, s1),
        .bitfields_rewritten = !std.mem.eql(u8, s1, s2),
        .gotos_rewritten = !std.mem.eql(u8, s2, s3),
        .fixed_array_params = hints,
    };
}

test "c_phase1 lowers named + typedef bitfields (dot & arrow, signed & unsigned), C11/GNU atomics, and nested-loop gotos" {
    const gpa = std.testing.allocator;
    const sample_c =
        \\#include <stdint.h>
        \\#include <stdatomic.h>
        \\struct flags_reg {
        \\    unsigned mode : 4;
        \\    unsigned active : 1;
        \\    int delta : 7;
        \\    unsigned count : 20;
        \\};
        \\typedef struct {
        \\    uint32_t magic : 16;
        \\    uint32_t flags : 4;
        \\    uint32_t len : 12;
        \\} PacketHdr;
        \\int demo_goto(struct flags_reg *r, _Atomic uint32_t *seq, int n) {
        \\    PacketHdr h = {0};
        \\    h.magic = 0x5A17U;
        \\    h.len += 3U;
        \\    __atomic_store_n(seq, h.magic, __ATOMIC_RELEASE);
        \\    int acc = 0;
        \\    int i = 0;
        \\    while (i < n) {
        \\        if (i == 7) {
        \\            goto fail;
        \\        }
        \\        acc += i;
        \\        i++;
        \\    }
        \\    r->mode = 3U;
        \\    r->delta = -5;
        \\    r->count = (unsigned)acc + __atomic_load_n(seq, __ATOMIC_ACQUIRE);
        \\    return (int)r->mode + (int)r->delta + (int)h.len;
        \\fail:
        \\    return -1;
        \\}
    ;
    const rep = try normalizeCForAro(gpa, sample_c);
    defer gpa.free(rep.normalized_c);

    try std.testing.expect(rep.atomics_rewritten);
    try std.testing.expect(rep.bitfields_rewritten);
    try std.testing.expect(rep.gotos_rewritten);
    try std.testing.expect(!containsWordToken(rep.normalized_c, "goto"));
    try std.testing.expect(std.mem.indexOf(u8, rep.normalized_c, "__c2z_bf_set_flags_reg_mode") != null);
    try std.testing.expect(std.mem.indexOf(u8, rep.normalized_c, "__c2z_bf_set_PacketHdr_magic") != null);
    try std.testing.expect(std.mem.indexOf(u8, rep.normalized_c, "__C2Z_GEN_store_rel") != null);
    try std.testing.expect(std.mem.indexOf(u8, rep.normalized_c, "__C2Z_GEN_load_acq") != null);
}

test "c_phase1 extracts C fixed-size array parameter hints ([N], [static N], #define macros, and #if 0 dead braces)" {
    const gpa = std.testing.allocator;
    const hdr_c =
        \\#define BLOCK_WORDS 16
        \\#define BLOCK_BYTES (BLOCK_WORDS * 4)
        \\void SHA1Transform(uint32_t state[5], const unsigned char[BLOCK_BYTES]);
    ;
    const body_c =
        \\void SHA1Transform(uint32_t state[5], const unsigned char buffer[64]) {
        \\#if 0
        \\    if (1) {
        \\#endif
        \\    state[0] += buffer[0];
        \\}
        \\void aead_seal(uint8_t tag[restrict 16], const uint8_t key[static 32], int mat[4][4], uint8_t box[1]);
    ;
    const hints = try extractFixedArrayParamHints(gpa, &.{ hdr_c, body_c });
    defer freeFixedArrayParamHints(gpa, hints);

    try std.testing.expectEqual(@as(usize, 4), hints.len);
    try std.testing.expectEqualStrings("SHA1Transform", hints[0].fn_name);
    try std.testing.expectEqual(@as(usize, 0), hints[0].param_idx);
    try std.testing.expectEqualStrings("state", hints[0].param_name);
    try std.testing.expectEqual(@as(usize, 5), hints[0].len);

    try std.testing.expectEqualStrings("SHA1Transform", hints[1].fn_name);
    try std.testing.expectEqual(@as(usize, 1), hints[1].param_idx);
    try std.testing.expectEqualStrings("buffer", hints[1].param_name);
    try std.testing.expectEqual(@as(usize, 64), hints[1].len);

    try std.testing.expectEqualStrings("aead_seal", hints[2].fn_name);
    try std.testing.expectEqual(@as(usize, 0), hints[2].param_idx);
    try std.testing.expectEqualStrings("tag", hints[2].param_name);
    try std.testing.expectEqual(@as(usize, 16), hints[2].len);

    try std.testing.expectEqualStrings("aead_seal", hints[3].fn_name);
    try std.testing.expectEqual(@as(usize, 1), hints[3].param_idx);
    try std.testing.expectEqualStrings("key", hints[3].param_name);
    try std.testing.expectEqual(@as(usize, 32), hints[3].len);
}

test "c_phase1 disambiguates bitfield field names from non-bitfield struct fields and fn-pointer members" {
    const gpa = std.testing.allocator;
    const c_src =
        \\struct bucket { unsigned long long hash:48; unsigned long long dib:16; };
        \\struct hashmap { unsigned long long (*hash)(const void *); };
        \\unsigned long long probe(const struct hashmap *map, struct bucket *b, const void *k) {
        \\    b->dib = 1;
        \\    return map->hash(k) ^ b->hash;
        \\}
    ;
    const res = try normalizeCForAro(gpa, c_src);
    defer gpa.free(res.normalized_c);
    defer gpa.free(res.fixed_array_params);
    try std.testing.expect(res.bitfields_rewritten);
    try std.testing.expect(std.mem.indexOf(u8, res.normalized_c, "map->hash(k)") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.normalized_c, "__c2z_bf_get_bucket_hash(b)") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.normalized_c, "__c2z_bf_set_bucket_dib(b,") != null);
}

test "c_phase1 lowers switch-in-loop goto, typedef multi-declarators, if-else label entry, do-while, and #ifdef before label" {
    const gpa = std.testing.allocator;
    const c_src =
        \\#ifdef __cplusplus
        \\extern "C" {
        \\#endif
        \\typedef struct node_s { struct node_s *next; int val; } node_t;
        \\typedef struct { node_t **buckets; int nbuckets; } map_t;
        \\typedef struct { node_t *node; int bucketidx; } iter_t;
        \\char *unescape_q(char *p, const char *end) {
        \\    char *q = p;
        \\    while (p < end) {
        \\        if (*p == '\\') {
        \\            p++;
        \\            switch (*p) {
        \\                case 'n': *q = '\n'; break;
        \\                case '\0': goto done;
        \\                default: *q = *p; break;
        \\            }
        \\        }
        \\        q++, p++;
        \\    }
        \\done:
        \\    return q;
        \\}
        \\int map_put_demo(map_t *m, iter_t *iter) {
        \\    node_t **next, *node = 0;
        \\    if (iter->node) {
        \\        iter->node = iter->node->next;
        \\        if (!iter->node) goto nextBucket;
        \\    } else {
        \\        nextBucket:
        \\        do {
        \\            if (++iter->bucketidx >= m->nbuckets) goto fail;
        \\            iter->node = m->buckets[iter->bucketidx];
        \\        } while (!iter->node);
        \\    }
        \\#ifdef STRICT_MODE
        \\    return -2;
        \\#endif
        \\fail:
        \\    (void)next;
        \\    return node ? 0 : -1;
        \\}
    ;
    const rep = try normalizeCForAro(gpa, c_src);
    defer rep.deinit(gpa);
    try std.testing.expect(rep.gotos_rewritten);
    try std.testing.expect(!containsWordToken(rep.normalized_c, "goto"));
    try std.testing.expect(std.mem.indexOf(u8, rep.normalized_c, "node_t **next;") != null);
    try std.testing.expect(std.mem.indexOf(u8, rep.normalized_c, "node_t *node;") != null);
    try std.testing.expect(std.mem.indexOf(u8, rep.normalized_c, "#ifdef STRICT_MODE") != null);
}

