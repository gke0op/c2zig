//! Cycle 53 (Attack Surface B): Pre-Phase-1 Wild C Normalizer (`c53_wild_c_norm.zig`).
//! Runs immediately before pinned `c_phase1.zig` (which stays SHA-256 untouched) to eliminate
//! `translate-c` extern demotions across wild C repositories:
//!   1. Static union/struct integer-to-`void*` initializers (`rxi/fe` `nil` cascade: 23 demotions)
//!   2. Negated string literal assertions `( !"..." )` (`mackron/dr_wav`: 3 demotions)
//!   3. Local zero-arg `#define NAME() ... goto ... #undef NAME` macros (`h2o/picohttpparser`: 2 demotions)
//!   4. Parameterized macros called with a `goto` argument (`tidwall/btree.c` `btree_cow_node_or`)

const std = @import("std");
const Allocator = std.mem.Allocator;

fn isIdentChar(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_';
}

fn isIdentStart(c: u8) bool {
    return std.ascii.isAlphabetic(c) or c == '_';
}

/// Pass 1: Rewrite static union/struct initializers `{{ (void*) (expr) }, ...}` to
/// `{{ .<char_field> = (char)(expr) }, ...}` when a `typedef union { ... char <char_field>; ... }`
/// exists in the TU, preventing Aro `translate-c` from dropping the global and cascade-demoting callers.
fn normalizeStaticUnionIntToPtrInit(gpa: Allocator, src: []const u8) ![]u8 {
    if (std.mem.indexOf(u8, src, "(void*)") == null and std.mem.indexOf(u8, src, "(void *)") == null) {
        return gpa.dupe(u8, src);
    }
    // Find a union with a `char <field>;` member
    var char_field: ?[]const u8 = null;
    var u_pos: usize = 0;
    while (std.mem.indexOfPos(u8, src, u_pos, "union")) |up| {
        const after_u = up + 5;
        if ((up == 0 or !isIdentChar(src[up - 1])) and after_u < src.len and !isIdentChar(src[after_u])) {
            if (std.mem.indexOfScalarPos(u8, src, after_u, '{')) |lb| {
                if (lb - after_u < 48) {
                    if (std.mem.indexOfScalarPos(u8, src, lb + 1, '}')) |rb| {
                        const body = src[lb + 1 .. rb];
                        var cp: usize = 0;
                        while (std.mem.indexOfPos(u8, body, cp, "char")) |ch_p| {
                            const ac = ch_p + 4;
                            if ((ch_p == 0 or !isIdentChar(body[ch_p - 1])) and ac < body.len and std.ascii.isWhitespace(body[ac])) {
                                var fi = ac;
                                while (fi < body.len and std.ascii.isWhitespace(body[fi])) : (fi += 1) {}
                                if (fi < body.len and isIdentStart(body[fi])) {
                                    const fs = fi;
                                    while (fi < body.len and isIdentChar(body[fi])) : (fi += 1) {}
                                    const fe_idx = fi;
                                    while (fi < body.len and std.ascii.isWhitespace(body[fi])) : (fi += 1) {}
                                    if (fi < body.len and body[fi] == ';') {
                                        char_field = body[fs..fe_idx];
                                        break;
                                    }
                                }
                            }
                            cp = ac;
                        }
                        if (char_field != null) break;
                    }
                }
            }
        }
        u_pos = after_u;
    }
    const cf = char_field orelse return gpa.dupe(u8, src);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var i: usize = 0;
    while (i < src.len) {
        // Look for `= {{ (void*) (` or `= { { (void *) (`
        if (src[i] == '=' and i + 1 < src.len and src[i + 1] != '=' and (i == 0 or (src[i - 1] != '=' and src[i - 1] != '!' and src[i - 1] != '<' and src[i - 1] != '>'))) {
            var p = i + 1;
            while (p < src.len and std.ascii.isWhitespace(src[p])) : (p += 1) {}
            if (p < src.len and src[p] == '{') {
                const b1 = p;
                p += 1;
                while (p < src.len and std.ascii.isWhitespace(src[p])) : (p += 1) {}
                if (p < src.len and src[p] == '{') {
                    const b2 = p;
                    p += 1;
                    while (p < src.len and std.ascii.isWhitespace(src[p])) : (p += 1) {}
                    const is_vp1 = std.mem.startsWith(u8, src[p..], "(void*)");
                    const is_vp2 = std.mem.startsWith(u8, src[p..], "(void *)");
                    if (is_vp1 or is_vp2) {
                        const vp_end = p + (if (is_vp1) @as(usize, 7) else @as(usize, 8));
                        var ep = vp_end;
                        while (ep < src.len and std.ascii.isWhitespace(src[ep])) : (ep += 1) {}
                        if (ep < src.len and src[ep] == '(') {
                            var depth: usize = 0;
                            var scan = ep;
                            while (scan < src.len) : (scan += 1) {
                                if (src[scan] == '(') depth += 1 else if (src[scan] == ')') {
                                    depth -= 1;
                                    if (depth == 0) {
                                        scan += 1;
                                        break;
                                    }
                                }
                            }
                            const expr_slice = src[ep..scan];
                            while (scan < src.len and std.ascii.isWhitespace(src[scan])) : (scan += 1) {}
                            if (scan < src.len and src[scan] == '}') {
                                try out.appendSlice(gpa, src[i .. b2 + 1]);
                                try out.appendSlice(gpa, " .");
                                try out.appendSlice(gpa, cf);
                                try out.appendSlice(gpa, " = (char)");
                                try out.appendSlice(gpa, expr_slice);
                                try out.appendSlice(gpa, " }");
                                i = scan + 1;
                                _ = b1;
                                continue;
                            }
                        }
                    }
                }
            }
        }
        try out.append(gpa, src[i]);
        i += 1;
    }
    return out.toOwnedSlice(gpa);
}

/// Pass 2: Rewrite `( !"..." )` (negated string literal idioms inside `assert`/`DRWAV_ASSERT`) -> `(0)`.
fn normalizeNegatedStringLiteral(gpa: Allocator, src: []const u8) ![]u8 {
    if (std.mem.indexOf(u8, src, "!\"") == null) return gpa.dupe(u8, src);
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var i: usize = 0;
    while (i < src.len) {
        // Skip comments
        if (i + 1 < src.len and src[i] == '/' and src[i + 1] == '/') {
            const st = i;
            while (i < src.len and src[i] != '\n') : (i += 1) {}
            try out.appendSlice(gpa, src[st..i]);
            continue;
        }
        if (i + 1 < src.len and src[i] == '/' and src[i + 1] == '*') {
            const st = i;
            i += 2;
            while (i + 1 < src.len and !(src[i] == '*' and src[i + 1] == '/')) : (i += 1) {}
            if (i + 1 < src.len) i += 2;
            try out.appendSlice(gpa, src[st..i]);
            continue;
        }
        // Skip regular string literals
        if (src[i] == '"') {
            const st = i;
            i += 1;
            while (i < src.len) : (i += 1) {
                if (src[i] == '\\' and i + 1 < src.len) {
                    i += 1;
                    continue;
                }
                if (src[i] == '"') {
                    i += 1;
                    break;
                }
            }
            try out.appendSlice(gpa, src[st..i]);
            continue;
        }
        // Match `( ! "..." )`
        if (src[i] == '(') {
            var p = i + 1;
            while (p < src.len and std.ascii.isWhitespace(src[p])) : (p += 1) {}
            if (p < src.len and src[p] == '!') {
                p += 1;
                while (p < src.len and std.ascii.isWhitespace(src[p])) : (p += 1) {}
                if (p < src.len and src[p] == '"') {
                    p += 1;
                    while (p < src.len) : (p += 1) {
                        if (src[p] == '\\' and p + 1 < src.len) {
                            p += 1;
                            continue;
                        }
                        if (src[p] == '"') {
                            p += 1;
                            break;
                        }
                    }
                    while (p < src.len and std.ascii.isWhitespace(src[p])) : (p += 1) {}
                    if (p < src.len and src[p] == ')') {
                        try out.appendSlice(gpa, "(0)");
                        i = p + 1;
                        continue;
                    }
                }
            }
        }
        try out.append(gpa, src[i]);
        i += 1;
    }
    return out.toOwnedSlice(gpa);
}

/// Pass 3: Expand function-scoped zero-arg `#define NAME() <body>` macros containing `goto `
/// between `#define` and `#undef NAME` so `c_phase1.zig` can lower their `goto`s cleanly.
fn expandLocalGotoMacros(gpa: Allocator, src: []const u8) ![]u8 {
    if (std.mem.indexOf(u8, src, "#define") == null or std.mem.indexOf(u8, src, "goto ") == null) {
        return gpa.dupe(u8, src);
    }
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var active_name: ?[]const u8 = null;
    var active_body: std.ArrayListUnmanaged(u8) = .empty;
    defer active_body.deinit(gpa);

    var i: usize = 0;
    while (i < src.len) {
        // Check line-start preprocessor directive
        const at_line_start = (i == 0 or src[i - 1] == '\n');
        if (at_line_start) {
            var lp = i;
            while (lp < src.len and (src[lp] == ' ' or src[lp] == '\t')) : (lp += 1) {}
            if (lp < src.len and src[lp] == '#') {
                // Capture full logical directive (with `\` continuations)
                var end_p = lp;
                while (end_p < src.len) {
                    while (end_p < src.len and src[end_p] != '\n') : (end_p += 1) {}
                    var back = end_p;
                    if (back > lp and src[back - 1] == '\r') back -= 1;
                    if (back > lp and src[back - 1] == '\\' and end_p < src.len) {
                        end_p += 1;
                        continue;
                    }
                    if (end_p < src.len and src[end_p] == '\n') end_p += 1;
                    break;
                }
                const dir_line = src[lp..end_p];
                var dp: usize = 1;
                while (dp < dir_line.len and (dir_line[dp] == ' ' or dir_line[dp] == '\t')) : (dp += 1) {}
                if (std.mem.startsWith(u8, dir_line[dp..], "define") and dp + 6 < dir_line.len and std.ascii.isWhitespace(dir_line[dp + 6])) {
                    var np = dp + 6;
                    while (np < dir_line.len and (dir_line[np] == ' ' or dir_line[np] == '\t')) : (np += 1) {}
                    const ns = np;
                    while (np < dir_line.len and isIdentChar(dir_line[np])) : (np += 1) {}
                    const mname = dir_line[ns..np];
                    if (mname.len > 0 and np + 1 < dir_line.len and dir_line[np] == '(' and dir_line[np + 1] == ')') {
                        const raw_body = dir_line[np + 2 ..];
                        if (std.mem.indexOf(u8, raw_body, "goto ") != null) {
                            // Verify a matching `#undef <mname>` exists later in the file
                            const undef_needle = try std.fmt.allocPrint(gpa, "undef {s}", .{mname});
                            defer gpa.free(undef_needle);
                            if (std.mem.indexOfPos(u8, src, end_p, undef_needle) != null) {
                                active_name = mname;
                                active_body.clearRetainingCapacity();
                                var bi: usize = 0;
                                while (bi < raw_body.len) : (bi += 1) {
                                    if (raw_body[bi] == '\\' and bi + 1 < raw_body.len and (raw_body[bi + 1] == '\n' or raw_body[bi + 1] == '\r')) {
                                        if (raw_body[bi + 1] == '\r' and bi + 2 < raw_body.len and raw_body[bi + 2] == '\n') {
                                            bi += 2;
                                        } else {
                                            bi += 1;
                                        }
                                        try active_body.append(gpa, ' ');
                                        continue;
                                    }
                                    if (raw_body[bi] == '\n' or raw_body[bi] == '\r') {
                                        try active_body.append(gpa, ' ');
                                        continue;
                                    }
                                    try active_body.append(gpa, raw_body[bi]);
                                }
                                try out.appendSlice(gpa, src[i..end_p]);
                                i = end_p;
                                continue;
                            }
                        }
                    }
                } else if (active_name) |an| {
                    if (std.mem.startsWith(u8, dir_line[dp..], "undef") and dp + 5 < dir_line.len and std.ascii.isWhitespace(dir_line[dp + 5])) {
                        var np = dp + 5;
                        while (np < dir_line.len and (dir_line[np] == ' ' or dir_line[np] == '\t')) : (np += 1) {}
                        const ns = np;
                        while (np < dir_line.len and isIdentChar(dir_line[np])) : (np += 1) {}
                        if (std.mem.eql(u8, dir_line[ns..np], an)) {
                            active_name = null;
                        }
                    }
                }
                try out.appendSlice(gpa, src[i..end_p]);
                i = end_p;
                continue;
            }
        }
        if (active_name) |an| {
            if (std.mem.startsWith(u8, src[i..], an) and (i == 0 or !isIdentChar(src[i - 1]))) {
                var ap = i + an.len;
                while (ap < src.len and (src[ap] == ' ' or src[ap] == '\t')) : (ap += 1) {}
                if (ap + 1 < src.len and src[ap] == '(' and src[ap + 1] == ')') {
                    const trimmed = std.mem.trim(u8, active_body.items, " \t");
                    try out.appendSlice(gpa, trimmed);
                    i = ap + 2;
                    continue;
                }
            }
        }
        try out.append(gpa, src[i]);
        i += 1;
    }
    return out.toOwnedSlice(gpa);
}

/// Pass 4: Expand parameterized `#define MACRO(p0, p1) <body>` invocations whenever one of the
/// call arguments contains `goto ` (e.g., `btree_cow_node_or(btree->root, goto oom)`),
/// exposing the `goto` directly to `c_phase1.zig`.
fn expandGotoArgMacros(gpa: Allocator, src: []const u8) ![]u8 {
    if (std.mem.indexOf(u8, src, "#define") == null or std.mem.indexOf(u8, src, "goto ") == null) {
        return gpa.dupe(u8, src);
    }
    const ParamMacro = struct {
        name: []const u8,
        p0: []const u8,
        p1: []const u8,
        body: []u8,
    };
    var macros: std.ArrayListUnmanaged(ParamMacro) = .empty;
    defer {
        for (macros.items) |m| gpa.free(m.body);
        macros.deinit(gpa);
    }

    // Collect 2-parameter `#define NAME(p0, p1) <body>` definitions
    var si: usize = 0;
    while (si < src.len) {
        const at_ls = (si == 0 or src[si - 1] == '\n');
        if (at_ls) {
            var lp = si;
            while (lp < src.len and (src[lp] == ' ' or src[lp] == '\t')) : (lp += 1) {}
            if (lp < src.len and src[lp] == '#') {
                var end_p = lp;
                while (end_p < src.len) {
                    while (end_p < src.len and src[end_p] != '\n') : (end_p += 1) {}
                    var back = end_p;
                    if (back > lp and src[back - 1] == '\r') back -= 1;
                    if (back > lp and src[back - 1] == '\\' and end_p < src.len) {
                        end_p += 1;
                        continue;
                    }
                    if (end_p < src.len and src[end_p] == '\n') end_p += 1;
                    break;
                }
                const dl = src[lp..end_p];
                var dp: usize = 1;
                while (dp < dl.len and (dl[dp] == ' ' or dl[dp] == '\t')) : (dp += 1) {}
                if (std.mem.startsWith(u8, dl[dp..], "define") and dp + 6 < dl.len and std.ascii.isWhitespace(dl[dp + 6])) {
                    var np = dp + 6;
                    while (np < dl.len and (dl[np] == ' ' or dl[np] == '\t')) : (np += 1) {}
                    const ns = np;
                    while (np < dl.len and isIdentChar(dl[np])) : (np += 1) {}
                    const mname = dl[ns..np];
                    if (mname.len > 0 and np < dl.len and dl[np] == '(') {
                        if (std.mem.indexOfScalarPos(u8, dl, np + 1, ')')) |rp| {
                            const plist = dl[np + 1 .. rp];
                            if (std.mem.indexOfScalar(u8, plist, ',')) |cm| {
                                if (std.mem.indexOfScalarPos(u8, plist, cm + 1, ',') == null) {
                                    const p0 = std.mem.trim(u8, plist[0..cm], " \t");
                                    const p1 = std.mem.trim(u8, plist[cm + 1 ..], " \t");
                                    if (p0.len > 0 and p1.len > 0 and isIdentStart(p0[0]) and isIdentStart(p1[0])) {
                                        var body_buf: std.ArrayListUnmanaged(u8) = .empty;
                                        const raw_b = dl[rp + 1 ..];
                                        var bi: usize = 0;
                                        while (bi < raw_b.len) : (bi += 1) {
                                            if (raw_b[bi] == '\\' and bi + 1 < raw_b.len and (raw_b[bi + 1] == '\n' or raw_b[bi + 1] == '\r')) {
                                                if (raw_b[bi + 1] == '\r' and bi + 2 < raw_b.len and raw_b[bi + 2] == '\n') bi += 2 else bi += 1;
                                                try body_buf.append(gpa, ' ');
                                                continue;
                                            }
                                            if (raw_b[bi] == '\n' or raw_b[bi] == '\r') {
                                                try body_buf.append(gpa, ' ');
                                                continue;
                                            }
                                            try body_buf.append(gpa, raw_b[bi]);
                                        }
                                        const owned_b = try body_buf.toOwnedSlice(gpa);
                                        try macros.append(gpa, .{ .name = mname, .p0 = p0, .p1 = p1, .body = owned_b });
                                    }
                                }
                            }
                        }
                    }
                }
                si = end_p;
                continue;
            }
        }
        while (si < src.len and src[si] != '\n') : (si += 1) {}
        if (si < src.len) si += 1;
    }
    if (macros.items.len == 0) return gpa.dupe(u8, src);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var i: usize = 0;
    while (i < src.len) {
        // Preserve `#` directives verbatim
        if (i == 0 or src[i - 1] == '\n') {
            var lp = i;
            while (lp < src.len and (src[lp] == ' ' or src[lp] == '\t')) : (lp += 1) {}
            if (lp < src.len and src[lp] == '#') {
                var end_p = lp;
                while (end_p < src.len) {
                    while (end_p < src.len and src[end_p] != '\n') : (end_p += 1) {}
                    var back = end_p;
                    if (back > lp and src[back - 1] == '\r') back -= 1;
                    if (back > lp and src[back - 1] == '\\' and end_p < src.len) {
                        end_p += 1;
                        continue;
                    }
                    if (end_p < src.len and src[end_p] == '\n') end_p += 1;
                    break;
                }
                try out.appendSlice(gpa, src[i..end_p]);
                i = end_p;
                continue;
            }
        }
        var matched = false;
        if (isIdentStart(src[i]) and (i == 0 or !isIdentChar(src[i - 1]))) {
            for (macros.items) |m| {
                if (std.mem.startsWith(u8, src[i..], m.name) and i + m.name.len < src.len and !isIdentChar(src[i + m.name.len])) {
                    var ap = i + m.name.len;
                    while (ap < src.len and (src[ap] == ' ' or src[ap] == '\t')) : (ap += 1) {}
                    if (ap < src.len and src[ap] == '(') {
                        var depth: usize = 0;
                        var scan = ap;
                        var comma_pos: ?usize = null;
                        while (scan < src.len) : (scan += 1) {
                            if (src[scan] == '(') depth += 1 else if (src[scan] == ')') {
                                depth -= 1;
                                if (depth == 0) break;
                            } else if (src[scan] == ',' and depth == 1 and comma_pos == null) {
                                comma_pos = scan;
                            }
                        }
                        if (scan < src.len and src[scan] == ')' and comma_pos != null) {
                            const a0 = std.mem.trim(u8, src[ap + 1 .. comma_pos.?], " \t\r\n");
                            const a1 = std.mem.trim(u8, src[comma_pos.? + 1 .. scan], " \t\r\n");
                            if (std.mem.indexOf(u8, a0, "goto ") != null or std.mem.indexOf(u8, a1, "goto ") != null) {
                                // Substitute `m.p0 -> a0` and `m.p1 -> a1` in `m.body`
                                const b = std.mem.trim(u8, m.body, " \t");
                                var bi: usize = 0;
                                while (bi < b.len) {
                                    if (isIdentStart(b[bi]) and (bi == 0 or !isIdentChar(b[bi - 1]))) {
                                        var be = bi;
                                        while (be < b.len and isIdentChar(b[be])) : (be += 1) {}
                                        const tok = b[bi..be];
                                        if (std.mem.eql(u8, tok, m.p0)) {
                                            try out.appendSlice(gpa, a0);
                                        } else if (std.mem.eql(u8, tok, m.p1)) {
                                            try out.appendSlice(gpa, a1);
                                        } else {
                                            try out.appendSlice(gpa, tok);
                                        }
                                        bi = be;
                                        continue;
                                    }
                                    try out.append(gpa, b[bi]);
                                    bi += 1;
                                }
                                i = scan + 1;
                                matched = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
        if (!matched) {
            try out.append(gpa, src[i]);
            i += 1;
        }
    }
    return out.toOwnedSlice(gpa);
}

/// Pass 5 (Cycle 56): Expand file-scoped `#define NAME(p0[, ...]) <body>` macros whose body contains
/// `goto ` (even without `#undef`, e.g. `mity/md4c`'s `MD_CHECK(...)`), exposing `goto`s to `c_phase1`.
fn expandFileGotoMacros(gpa: Allocator, src: []const u8) ![]u8 {
    if (std.mem.indexOf(u8, src, "#define") == null or std.mem.indexOf(u8, src, "goto ") == null) {
        return gpa.dupe(u8, src);
    }
    const GotoMacro = struct {
        name: []const u8,
        params: [4][]const u8,
        nparams: usize,
        body: []u8,
        def_end: usize,
    };
    var macros: std.ArrayListUnmanaged(GotoMacro) = .empty;
    defer {
        for (macros.items) |m| gpa.free(m.body);
        macros.deinit(gpa);
    }

    var si: usize = 0;
    while (si < src.len) {
        const at_ls = (si == 0 or src[si - 1] == '\n');
        if (at_ls) {
            var lp = si;
            while (lp < src.len and (src[lp] == ' ' or src[lp] == '\t')) : (lp += 1) {}
            if (lp < src.len and src[lp] == '#') {
                var end_p = lp;
                while (end_p < src.len) {
                    while (end_p < src.len and src[end_p] != '\n') : (end_p += 1) {}
                    var back = end_p;
                    if (back > lp and src[back - 1] == '\r') back -= 1;
                    if (back > lp and src[back - 1] == '\\' and end_p < src.len) {
                        end_p += 1;
                        continue;
                    }
                    if (end_p < src.len and src[end_p] == '\n') end_p += 1;
                    break;
                }
                const dl = src[lp..end_p];
                var dp: usize = 1;
                while (dp < dl.len and (dl[dp] == ' ' or dl[dp] == '\t')) : (dp += 1) {}
                if (std.mem.startsWith(u8, dl[dp..], "define") and dp + 6 < dl.len and std.ascii.isWhitespace(dl[dp + 6])) {
                    var np = dp + 6;
                    while (np < dl.len and (dl[np] == ' ' or dl[np] == '\t')) : (np += 1) {}
                    const ns = np;
                    while (np < dl.len and isIdentChar(dl[np])) : (np += 1) {}
                    const mname = dl[ns..np];
                    if (mname.len > 1 and np < dl.len and dl[np] == '(') {
                        if (std.mem.indexOfScalarPos(u8, dl, np + 1, ')')) |rp| {
                            const raw_b = dl[rp + 1 ..];
                            if (std.mem.indexOf(u8, raw_b, "goto ") != null and std.mem.indexOf(u8, raw_b, "##") == null and std.mem.indexOf(u8, raw_b, "#") == null) {
                                const plist = std.mem.trim(u8, dl[np + 1 .. rp], " \t");
                                var params: [4][]const u8 = .{ "", "", "", "" };
                                var nparams: usize = 0;
                                var ok_p = true;
                                if (plist.len > 0) {
                                    var pit = std.mem.splitScalar(u8, plist, ',');
                                    while (pit.next()) |pp| {
                                        const tp = std.mem.trim(u8, pp, " \t");
                                        if (tp.len == 0 or !isIdentStart(tp[0]) or nparams >= 4 or std.mem.eql(u8, tp, "...")) {
                                            ok_p = false;
                                            break;
                                        }
                                        params[nparams] = tp;
                                        nparams += 1;
                                    }
                                }
                                if (ok_p and nparams >= 1) {
                                    var body_buf: std.ArrayListUnmanaged(u8) = .empty;
                                    var bi: usize = 0;
                                    while (bi < raw_b.len) : (bi += 1) {
                                        if (raw_b[bi] == '\\' and bi + 1 < raw_b.len and (raw_b[bi + 1] == '\n' or raw_b[bi + 1] == '\r')) {
                                            if (raw_b[bi + 1] == '\r' and bi + 2 < raw_b.len and raw_b[bi + 2] == '\n') bi += 2 else bi += 1;
                                            try body_buf.append(gpa, ' ');
                                            continue;
                                        }
                                        if (raw_b[bi] == '\n' or raw_b[bi] == '\r') {
                                            try body_buf.append(gpa, ' ');
                                            continue;
                                        }
                                        try body_buf.append(gpa, raw_b[bi]);
                                    }
                                    const owned_b = try body_buf.toOwnedSlice(gpa);
                                    try macros.append(gpa, .{ .name = mname, .params = params, .nparams = nparams, .body = owned_b, .def_end = end_p });
                                }
                            }
                        }
                    }
                }
                si = end_p;
                continue;
            }
        }
        while (si < src.len and src[si] != '\n') : (si += 1) {}
        if (si < src.len) si += 1;
    }
    if (macros.items.len == 0) return gpa.dupe(u8, src);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var i: usize = 0;
    while (i < src.len) {
        if (i == 0 or src[i - 1] == '\n') {
            var lp = i;
            while (lp < src.len and (src[lp] == ' ' or src[lp] == '\t')) : (lp += 1) {}
            if (lp < src.len and src[lp] == '#') {
                var end_p = lp;
                while (end_p < src.len) {
                    while (end_p < src.len and src[end_p] != '\n') : (end_p += 1) {}
                    var back = end_p;
                    if (back > lp and src[back - 1] == '\r') back -= 1;
                    if (back > lp and src[back - 1] == '\\' and end_p < src.len) {
                        end_p += 1;
                        continue;
                    }
                    if (end_p < src.len and src[end_p] == '\n') end_p += 1;
                    break;
                }
                try out.appendSlice(gpa, src[i..end_p]);
                i = end_p;
                continue;
            }
        }
        var matched = false;
        if (isIdentStart(src[i]) and (i == 0 or !isIdentChar(src[i - 1]))) {
            for (macros.items) |m| {
                if (i >= m.def_end and std.mem.startsWith(u8, src[i..], m.name) and i + m.name.len < src.len and !isIdentChar(src[i + m.name.len])) {
                    var ap = i + m.name.len;
                    while (ap < src.len and (src[ap] == ' ' or src[ap] == '\t')) : (ap += 1) {}
                    if (ap < src.len and src[ap] == '(') {
                        var depth: usize = 0;
                        var scan = ap;
                        var args: [4][]const u8 = .{ "", "", "", "" };
                        var nargs: usize = 0;
                        var arg_start = ap + 1;
                        var ok_a = true;
                        while (scan < src.len) : (scan += 1) {
                            if (src[scan] == '(') depth += 1 else if (src[scan] == ')') {
                                depth -= 1;
                                if (depth == 0) {
                                    if (nargs < 4) {
                                        args[nargs] = std.mem.trim(u8, src[arg_start..scan], " \t\r\n");
                                        nargs += 1;
                                    } else ok_a = false;
                                    break;
                                }
                            } else if (src[scan] == ',' and depth == 1) {
                                if (nargs < 4) {
                                    args[nargs] = std.mem.trim(u8, src[arg_start..scan], " \t\r\n");
                                    nargs += 1;
                                    arg_start = scan + 1;
                                } else ok_a = false;
                            }
                        }
                        if (ok_a and scan < src.len and src[scan] == ')' and nargs == m.nparams) {
                            const b = std.mem.trim(u8, m.body, " \t");
                            var bi: usize = 0;
                            while (bi < b.len) {
                                if (isIdentStart(b[bi]) and (bi == 0 or !isIdentChar(b[bi - 1]))) {
                                    var be = bi;
                                    while (be < b.len and isIdentChar(b[be])) : (be += 1) {}
                                    const tok = b[bi..be];
                                    var sub: ?[]const u8 = null;
                                    var pi: usize = 0;
                                    while (pi < m.nparams) : (pi += 1) {
                                        if (std.mem.eql(u8, tok, m.params[pi])) {
                                            sub = args[pi];
                                            break;
                                        }
                                    }
                                    try out.appendSlice(gpa, sub orelse tok);
                                    bi = be;
                                    continue;
                                }
                                try out.append(gpa, b[bi]);
                                bi += 1;
                            }
                            i = scan + 1;
                            matched = true;
                            break;
                        }
                    }
                }
            }
        }
        if (!matched) {
            try out.append(gpa, src[i]);
            i += 1;
        }
    }
    return out.toOwnedSlice(gpa);
}

/// Pass 6 (Cycle 60): Expand VM interpreter switch-dispatch macros (`vmdispatch(o) -> switch(o)`,
/// `vmcase(l) -> case l:`, `vmbreak -> break`) when defined in-file so `c_phase1` sees the real
/// `switch`/`case`/`break` structure around `goto` targets (e.g. Lua 5.4 `lvm.c`).
fn expandVmSwitchDispatchMacros(gpa: Allocator, src: []const u8) ![]u8 {
    const def_disp = std.mem.indexOf(u8, src, "#define vmdispatch(") orelse return gpa.dupe(u8, src);
    const def_case = std.mem.indexOf(u8, src, "#define vmcase(") orelse return gpa.dupe(u8, src);
    const def_brk = std.mem.indexOf(u8, src, "#define vmbreak") orelse return gpa.dupe(u8, src);
    const after_defs = @max(def_disp, @max(def_case, def_brk));
    const nl_after = std.mem.indexOfScalarPos(u8, src, after_defs, '\n') orelse return gpa.dupe(u8, src);
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.appendSlice(gpa, src[0 .. nl_after + 1]);
    var i: usize = nl_after + 1;
    while (i < src.len) {
        if (std.mem.startsWith(u8, src[i..], "vmdispatch") and (i == 0 or !isIdentChar(src[i - 1]))) {
            var p = i + "vmdispatch".len;
            while (p < src.len and (src[p] == ' ' or src[p] == '\t')) : (p += 1) {}
            if (p < src.len and src[p] == '(') {
                try out.appendSlice(gpa, "switch(");
                i = p + 1;
                continue;
            }
        }
        if (std.mem.startsWith(u8, src[i..], "vmcase(") and (i == 0 or !isIdentChar(src[i - 1]))) {
            var depth: usize = 0;
            var p = i + "vmcase".len;
            while (p < src.len) : (p += 1) {
                if (src[p] == '(') depth += 1 else if (src[p] == ')') {
                    depth -= 1;
                    if (depth == 0) break;
                }
            }
            if (p < src.len and src[p] == ')') {
                try out.appendSlice(gpa, "case ");
                try out.appendSlice(gpa, std.mem.trim(u8, src[i + "vmcase(".len .. p], " \t"));
                try out.appendSlice(gpa, ":");
                i = p + 1;
                continue;
            }
        }
        if (std.mem.startsWith(u8, src[i..], "vmbreak") and (i == 0 or !isIdentChar(src[i - 1])) and (i + 7 >= src.len or !isIdentChar(src[i + 7]))) {
            try out.appendSlice(gpa, "break");
            i += 7;
            continue;
        }
        try out.append(gpa, src[i]);
        i += 1;
    }
    return out.toOwnedSlice(gpa);
}

pub fn normalizeWildCForAro(gpa: Allocator, raw_c: []const u8) ![]u8 {
    const s1 = try normalizeStaticUnionIntToPtrInit(gpa, raw_c);
    defer gpa.free(s1);
    const s2 = try normalizeNegatedStringLiteral(gpa, s1);
    defer gpa.free(s2);
    const s3 = try expandLocalGotoMacros(gpa, s2);
    defer gpa.free(s3);
    const s4 = try expandGotoArgMacros(gpa, s3);
    defer gpa.free(s4);
    const s5 = try expandFileGotoMacros(gpa, s4);
    defer gpa.free(s5);
    const s6 = try expandVmSwitchDispatchMacros(gpa, s5);
    defer gpa.free(s6);
    const s7 = try eliminateVmSwitchGotos(gpa, s6);
    defer gpa.free(s7);
    const s8 = try widenMegaTuUnsignedBitfields(gpa, s7);
    defer gpa.free(s8);
    const s9 = try hoistLocalConstLiteralArrays(gpa, s8);
    defer gpa.free(s9);
    const s10 = try stripAlignmentNopInlineAsm(gpa, s9);
    defer gpa.free(s10);
    return selectPortableFallbackOverInlineAsm(gpa, s10);
}

fn replaceAllStr(gpa: Allocator, src: []const u8, needle: []const u8, repl: []const u8) ![]u8 {
    if (std.mem.indexOf(u8, src, needle) == null) return gpa.dupe(u8, src);
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var pos: usize = 0;
    while (std.mem.indexOfPos(u8, src, pos, needle)) |idx| {
        try out.appendSlice(gpa, src[pos..idx]);
        try out.appendSlice(gpa, repl);
        pos = idx + needle.len;
    }
    try out.appendSlice(gpa, src[pos..]);
    return out.toOwnedSlice(gpa);
}

/// Pass 6b (Cycle 61): Eliminate cross-switch `goto` labels in VM interpreter dispatch loops
/// (`startfunc:`, `returning:`, `ret:`, `l_tforcall:`, `l_tforloop:`) into a structured 0-goto
/// state-machine loop so `zig translate-c` translates `luaV_execute` with 0 demotions.
fn eliminateVmSwitchGotos(gpa: Allocator, src: []const u8) ![]u8 {
    const sf_idx = std.mem.indexOf(u8, src, "startfunc:") orelse return gpa.dupe(u8, src);
    const ret_lbl = std.mem.indexOfPos(u8, src, sf_idx, "returning:") orelse return gpa.dupe(u8, src);
    const for_idx = std.mem.indexOfPos(u8, src, ret_lbl, "for (;;)") orelse return gpa.dupe(u8, src);
    const for_open = std.mem.indexOfScalarPos(u8, src, for_idx, '{') orelse return gpa.dupe(u8, src);
    var depth: usize = 0;
    var for_close = for_open;
    while (for_close < src.len) : (for_close += 1) {
        if (src[for_close] == '{') depth += 1 else if (src[for_close] == '}') {
            depth -= 1;
            if (depth == 0) break;
        }
    }
    if (for_close >= src.len or src[for_close] != '}') return gpa.dupe(u8, src);

    const sf_body = src[sf_idx + "startfunc:".len .. ret_lbl];
    const ret_body = src[ret_lbl + "returning:".len .. for_idx];
    var loop_body = try gpa.dupe(u8, src[for_open + 1 .. for_close]);
    errdefer gpa.free(loop_body);

    const steps = [_]struct { a: []const u8, b: []const u8 }{
        .{ .a = "Instruction i;", .b = "" },
        .{ .a = "vmfetch();", .b = "if (!__c53_prefetched) { vmfetch(); } __c53_prefetched = 0;" },
        .{ .a = "goto startfunc;", .b = "{ __c53_vm_state = 1; break; }" },
        .{ .a = "goto returning;", .b = "{ __c53_vm_state = 2; break; }" },
        .{ .a = "goto ret;", .b = "{ if (ci->callstatus & CIST_FRESH) return; ci = ci->previous; __c53_vm_state = 2; break; }" },
        .{ .a = "ret:", .b = "" },
        .{ .a = "goto l_tforcall;", .b = "{ __c53_prefetched = 1; continue; }" },
        .{ .a = "l_tforcall:", .b = "" },
        .{ .a = "goto l_tforloop;", .b = "{ __c53_prefetched = 1; continue; }" },
        .{ .a = "l_tforloop:", .b = "" },
    };
    for (steps) |st| {
        const nxt = try replaceAllStr(gpa, loop_body, st.a, st.b);
        gpa.free(loop_body);
        loop_body = nxt;
    }
    defer gpa.free(loop_body);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.appendSlice(gpa, src[0..sf_idx]);
    try out.appendSlice(gpa, "int __c53_vm_state = 1;\n  while (__c53_vm_state) {\n    if (__c53_vm_state == 1) {\n");
    try out.appendSlice(gpa, sf_body);
    try out.appendSlice(gpa, "\n    }\n    __c53_vm_state = 0;\n");
    try out.appendSlice(gpa, ret_body);
    try out.appendSlice(gpa, "\n    Instruction i = 0;\n    int __c53_prefetched = 0;\n    for (;;) {");
    try out.appendSlice(gpa, loop_body);
    try out.appendSlice(gpa, "\n      if (__c53_vm_state) break;\n    }\n  }");
    try out.appendSlice(gpa, src[for_close + 1 ..]);
    return out.toOwnedSlice(gpa);
}

/// Pass 7 (Cycle 62): On Mega-TU C amalgamations (>= 1 MB, e.g. SQLite 3.55.0 276K LOC),
/// widen internal unsigned/boolean bitfield flags (`unsigned|bft|Bool|u8|u16|u32 name : N;`
/// -> `type name;`) so `zig translate-c` does not demote internal structs (Vdbe, Parse,
/// Column, Index, VdbeCursor, WhereInfo, DateTime) to `opaque {}` and cascade-demote ~960 functions.
fn widenMegaTuUnsignedBitfields(gpa: Allocator, src: []const u8) ![]u8 {
    if (src.len < 1_000_000) return gpa.dupe(u8, src);
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.ensureTotalCapacity(gpa, src.len);
    const prefixes = [_][]const u8{ "unsigned ", "bft ", "Bool ", "u8 ", "u16 ", "u32 " };
    var pos: usize = 0;
    while (pos < src.len) {
        const nl = std.mem.indexOfScalarPos(u8, src, pos, '\n') orelse src.len;
        const line = src[pos..nl];
        const indent = std.mem.indexOfNone(u8, line, " \t") orelse line.len;
        const rest = line[indent..];
        var matched = false;
        for (prefixes) |pf| {
            if (std.mem.startsWith(u8, rest, pf)) {
                var p = pf.len;
                while (p < rest.len and (rest[p] == ' ' or rest[p] == '\t')) : (p += 1) {}
                const id_start = p;
                while (p < rest.len and isIdentChar(rest[p])) : (p += 1) {}
                const id_end = p;
                if (id_end > id_start) {
                    while (p < rest.len and (rest[p] == ' ' or rest[p] == '\t')) : (p += 1) {}
                    if (p < rest.len and rest[p] == ':') {
                        p += 1;
                        while (p < rest.len and (rest[p] == ' ' or rest[p] == '\t')) : (p += 1) {}
                        const dig_start = p;
                        while (p < rest.len and std.ascii.isDigit(rest[p])) : (p += 1) {}
                        const dig_end = p;
                        if (dig_end > dig_start) {
                            while (p < rest.len and (rest[p] == ' ' or rest[p] == '\t')) : (p += 1) {}
                            if (p < rest.len and rest[p] == ';') {
                                const bits = std.fmt.parseInt(u32, rest[dig_start..dig_end], 10) catch 32;
                                try out.appendSlice(gpa, line[0..indent]);
                                if (bits >= 1 and bits <= 8) {
                                    try out.appendSlice(gpa, "unsigned char ");
                                    try out.appendSlice(gpa, rest[id_start..id_end]);
                                } else {
                                    try out.appendSlice(gpa, rest[0..id_end]);
                                }
                                try out.appendSlice(gpa, rest[p..]);
                                matched = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
        if (!matched) try out.appendSlice(gpa, line);
        if (nl < src.len) try out.append(gpa, '\n');
        pos = if (nl < src.len) nl + 1 else src.len;
    }
    return out.toOwnedSlice(gpa);
}

/// Pass 8 (Cycle 65): Promote indented local unsized const literal arrays
/// (`const T name[] = { 0x12, 0x34, ... };`) to `static const T name[] = { ... };`
/// so `goto`-to-state-machine local hoisting never drops unsized const arrays.
fn hoistLocalConstLiteralArrays(gpa: Allocator, src: []const u8) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.ensureTotalCapacity(gpa, src.len + 256);
    var pos: usize = 0;
    while (pos < src.len) {
        const nl = std.mem.indexOfScalarPos(u8, src, pos, '\n') orelse src.len;
        const line = src[pos..nl];
        const indent = std.mem.indexOfNone(u8, line, " \t") orelse line.len;
        const rest = line[indent..];
        var promote = false;
        if (indent >= 2 and std.mem.startsWith(u8, rest, "const ") and std.mem.indexOf(u8, rest, "[] = {") != null and std.mem.endsWith(u8, std.mem.trimEnd(u8, rest, " \t\r"), "};")) {
            if (std.mem.indexOfScalar(u8, rest, '{')) |lb| {
                if (std.mem.lastIndexOfScalar(u8, rest, '}')) |rb| {
                    if (rb > lb) {
                        var all_lit = true;
                        for (rest[lb + 1 .. rb]) |ch| {
                            const ok = std.ascii.isHex(ch) or ch == 'x' or ch == 'X' or ch == ',' or ch == ' ' or ch == '\t' or ch == '-' or ch == 'u' or ch == 'U' or ch == 'l' or ch == 'L';
                            if (!ok) { all_lit = false; break; }
                        }
                        promote = all_lit;
                    }
                }
            }
        }
        if (promote) {
            try out.appendSlice(gpa, line[0..indent]);
            try out.appendSlice(gpa, "static ");
            try out.appendSlice(gpa, rest);
        } else {
            try out.appendSlice(gpa, line);
        }
        if (nl < src.len) try out.append(gpa, '\n');
        pos = if (nl < src.len) nl + 1 else src.len;
    }
    return out.toOwnedSlice(gpa);
}

/// Pass 8b (Cycle 66): Strip pure alignment/NOP/empty compiler-barrier `__asm__` statements
/// (`__asm__("");`, `__asm__("nop");`, `__asm__(".p2align ...");`, plus `__volatile__` variants)
/// that have zero runtime semantics so `translate-c` does not demote hot aligned C loops to `extern fn`.
fn stripAlignmentNopInlineAsm(gpa: Allocator, src: []const u8) ![]u8 {
    if (std.mem.indexOf(u8, src, "__asm") == null) return gpa.dupe(u8, src);
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.ensureTotalCapacity(gpa, src.len);
    var pos: usize = 0;
    while (pos < src.len) {
        const nl = std.mem.indexOfScalarPos(u8, src, pos, '\n') orelse src.len;
        const line = src[pos..nl];
        var trimmed = std.mem.trim(u8, line, " \t\r");
        if (std.mem.startsWith(u8, trimmed, "__asm__ __volatile__(")) {
            trimmed = trimmed["__asm__ __volatile__".len..];
        } else if (std.mem.startsWith(u8, trimmed, "__asm__ volatile(")) {
            trimmed = trimmed["__asm__ volatile".len..];
        } else if (std.mem.startsWith(u8, trimmed, "__asm__(")) {
            trimmed = trimmed["__asm__".len..];
        } else {
            trimmed = "";
        }
        const is_nop_asm = trimmed.len > 0 and std.mem.indexOfScalar(u8, trimmed, ':') == null and (
            std.mem.eql(u8, trimmed, "(\"\");") or
            std.mem.eql(u8, trimmed, "(\"nop\");") or
            (std.mem.startsWith(u8, trimmed, "(\".p2align ") and std.mem.endsWith(u8, trimmed, "\");"))
        );
        if (is_nop_asm) {
            try out.appendSlice(gpa, "    ;");
        } else {
            try out.appendSlice(gpa, line);
        }
        if (nl < src.len) try out.append(gpa, '\n');
        pos = if (nl < src.len) nl + 1 else src.len;
    }
    return out.toOwnedSlice(gpa);
}

const PpLineKind = enum { none, pp_if, pp_elif, pp_else, pp_endif, pp_other };

fn classifyPpLine(line: []const u8) PpLineKind {
    const t = std.mem.trim(u8, line, " \t\r");
    if (t.len == 0 or t[0] != '#') return .none;
    const d = std.mem.trimStart(u8, t[1..], " \t");
    if (std.mem.startsWith(u8, d, "ifdef ") or std.mem.startsWith(u8, d, "ifdef\t") or
        std.mem.startsWith(u8, d, "ifndef ") or std.mem.startsWith(u8, d, "ifndef\t") or
        std.mem.startsWith(u8, d, "if ") or std.mem.startsWith(u8, d, "if\t") or std.mem.startsWith(u8, d, "if("))
    {
        return .pp_if;
    }
    if (std.mem.startsWith(u8, d, "elif ") or std.mem.startsWith(u8, d, "elif\t") or std.mem.startsWith(u8, d, "elif(")) return .pp_elif;
    if (std.mem.eql(u8, d, "else") or std.mem.startsWith(u8, d, "else ") or std.mem.startsWith(u8, d, "else\t") or std.mem.startsWith(u8, d, "else/")) return .pp_else;
    if (std.mem.eql(u8, d, "endif") or std.mem.startsWith(u8, d, "endif ") or std.mem.startsWith(u8, d, "endif\t") or std.mem.startsWith(u8, d, "endif/")) return .pp_endif;
    return .pp_other;
}

/// Pass 8c (Cycle 66): Whenever a flat local `#if <cond> ... __asm__(...) ... #else <portable C> #endif`
/// block provides an author-maintained pure-C `#else` branch (with zero preprocessor directives or
/// inline asm in `#else`), select `#if 0` so Aro compiles the portable C path instead of demoting on `asm`.
fn selectPortableFallbackOverInlineAsm(gpa: Allocator, src: []const u8) ![]u8 {
    if (std.mem.indexOf(u8, src, "__asm") == null or std.mem.indexOf(u8, src, "#else") == null) {
        return gpa.dupe(u8, src);
    }
    var lines: std.ArrayListUnmanaged([]const u8) = .empty;
    defer lines.deinit(gpa);
    var sit = std.mem.splitScalar(u8, src, '\n');
    while (sit.next()) |l| try lines.append(gpa, l);

    var disable_if = try gpa.alloc(bool, lines.items.len);
    defer gpa.free(disable_if);
    @memset(disable_if, false);

    var any_hit = false;
    var i: usize = 0;
    while (i < lines.items.len) : (i += 1) {
        if (classifyPpLine(lines.items[i]) != .pp_if) continue;
        var j = i + 1;
        var else_idx: ?usize = null;
        var bad = false;
        var has_asm_in_if = false;
        while (j < lines.items.len and j - i <= 80) : (j += 1) {
            const k = classifyPpLine(lines.items[j]);
            if (k == .pp_else) {
                else_idx = j;
                break;
            }
            if (k != .none) {
                bad = true;
                break;
            }
            if (std.mem.indexOf(u8, lines.items[j], "__asm__") != null or
                std.mem.indexOf(u8, lines.items[j], "__asm(") != null or
                std.mem.indexOf(u8, lines.items[j], "__asm ") != null)
            {
                has_asm_in_if = true;
            }
        }
        if (bad or !has_asm_in_if or else_idx == null) continue;
        const e_idx = else_idx.?;
        var k_idx = e_idx + 1;
        var endif_idx: ?usize = null;
        var has_code_in_else = false;
        while (k_idx < lines.items.len and k_idx - i <= 80) : (k_idx += 1) {
            const k2 = classifyPpLine(lines.items[k_idx]);
            if (k2 == .pp_endif) {
                endif_idx = k_idx;
                break;
            }
            if (k2 != .none) {
                bad = true;
                break;
            }
            if (std.mem.indexOf(u8, lines.items[k_idx], "__asm") != null) {
                bad = true;
                break;
            }
            const tr = std.mem.trim(u8, lines.items[k_idx], " \t\r");
            if (tr.len > 0 and !std.mem.startsWith(u8, tr, "//") and !std.mem.startsWith(u8, tr, "/*")) {
                has_code_in_else = true;
            }
        }
        if (!bad and has_code_in_else and endif_idx != null) {
            disable_if[i] = true;
            any_hit = true;
            i = endif_idx.?;
        }
    }
    if (!any_hit) return gpa.dupe(u8, src);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.ensureTotalCapacity(gpa, src.len);
    for (lines.items, 0..) |l, idx| {
        if (disable_if[idx]) {
            try out.appendSlice(gpa, "#if 0");
        } else {
            try out.appendSlice(gpa, l);
        }
        if (idx + 1 < lines.items.len) try out.append(gpa, '\n');
    }
    return out.toOwnedSlice(gpa);
}

test "c53_wild_c_norm: static union init, negated string assert, and goto macros" {
    const gpa = std.testing.allocator;
    const sample =
        \\typedef union { void *o; char c; } Value;
        \\struct Obj { Value car, cdr; };
        \\static struct Obj nil = {{ (void*) (2 << 2 | 1) }, { NULL }};
        \\#define cow_or(n, code) { if ((n) == 0) { code; } }
        \\int f(int x) {
        \\    assert(!"bad");
        \\    cow_or(x, goto oom);
        \\#define DOIT() do { if (x < 0) goto err; x--; } while (0)
        \\    DOIT();
        \\#undef DOIT
        \\    return 0;
        \\err:
        \\oom:
        \\    return -1;
        \\}
    ;
    const norm = try normalizeWildCForAro(gpa, sample);
    defer gpa.free(norm);
    try std.testing.expect(std.mem.indexOf(u8, norm, "{ .c = (char)(2 << 2 | 1) }") != null);
    try std.testing.expect(std.mem.indexOf(u8, norm, "assert(0);") != null);
    try std.testing.expect(std.mem.indexOf(u8, norm, "{ if ((x) == 0) { goto oom; } }") != null);
    try std.testing.expect(std.mem.indexOf(u8, norm, "do { if (x < 0) goto err; x--; } while (0);") != null);
}

test "c53_wild_c_norm: Pass 8b alignment/nop asm stripping and Pass 8c portable #else selection" {
    const gpa = std.testing.allocator;
    const sample =
        \\static inline const unsigned char *sel_ptr(unsigned idx, unsigned lo, const unsigned char *a, const unsigned char *b) {
        \\#if defined(__GNUC__) && defined(__x86_64__)
        \\    __asm__("cmp %1, %2\n\tcmova %3, %0" : "+r"(a) : "r"(idx), "r"(lo), "r"(b));
        \\    return a;
        \\#else
        \\    return idx >= lo ? a : b;
        \\#endif
        \\}
        \\int hot_loop(int n) {
        \\    int s = 0;
        \\    for (int i = 0; i < n; i++) {
        \\        __asm__(".p2align 5");
        \\        __asm__("nop");
        \\        __asm__("");
        \\        s += i;
        \\    }
        \\    return s;
        \\}
    ;
    const norm = try normalizeWildCForAro(gpa, sample);
    defer gpa.free(norm);
    try std.testing.expect(std.mem.indexOf(u8, norm, "#if 0\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, norm, ".p2align") == null);
    try std.testing.expect(std.mem.indexOf(u8, norm, "\"nop\"") == null);
    try std.testing.expect(std.mem.indexOf(u8, norm, "return idx >= lo ? a : b;") != null);
}
