//! audit_audit.zig — Zero-Dependency Pure-Zig 0.17 `Audit v0` Pattern Auditor
//!
//! Bit-exact native Zig implementation of `audit_patterns_v0.py` (SHA-256 `47f3a574…`).
//! Audits non-test Zig source lines across all 18 non-native C-transpilation smell categories
//! (`N01`..`N18`) in microseconds with zero regex libraries and zero subprocesses, and enforces
//! strict 18-dimensional Pareto dominance (`0` regressions, hard zero-gates on `N01/N02/N11/N12/N17`)
//! inside the Pure-Zig `c2zig` SOTA AST smelter.

const std = @import("std");
const Allocator = std.mem.Allocator;

pub const PATTERN_COUNT: usize = 18;

pub const PatternId = enum(u8) {
    N01 = 0, // C integer type (c_int, c_uint, c_long...)
    N02 = 1, // C pointer [*c]T
    N03 = 2, // @intCast
    N04 = 3, // @as(...) coercion
    N05 = 4, // pointer cast (@ptrCast, @alignCast, @constCast)
    N06 = 5, // bit reinterpretation (@truncate, @bitCast)
    N07 = 6, // many-pointer [*]T where a slice would do
    N08 = 7, // result through an out-pointer parameter
    N09 = 8, // sentinel return (-1)
    N10 = 9, // mutable binding (var)
    N11 = 10, // translation helper (__name)
    N12 = 11, // C linkage (extern, callconv(.c))
    N13 = 12, // index loop: while (i < n) : (i += 1)
    N14 = 13, // undefined / unreachable
    N15 = 14, // wrapping arithmetic (+% -% *%)
    N16 = 15, // pointer/integer conversion (@intFromPtr, @ptrFromInt)
    N17 = 16, // snake_case function name
    N18 = 17, // @intFromBool

    pub fn code(self: PatternId) []const u8 {
        return switch (self) {
            .N01 => "N01",
            .N02 => "N02",
            .N03 => "N03",
            .N04 => "N04",
            .N05 => "N05",
            .N06 => "N06",
            .N07 => "N07",
            .N08 => "N08",
            .N09 => "N09",
            .N10 => "N10",
            .N11 => "N11",
            .N12 => "N12",
            .N13 => "N13",
            .N14 => "N14",
            .N15 => "N15",
            .N16 => "N16",
            .N17 => "N17",
            .N18 => "N18",
        };
    }

    pub fn description(self: PatternId) []const u8 {
        return switch (self) {
            .N01 => "C integer type (c_int, c_uint, c_long...)",
            .N02 => "C pointer [*c]T",
            .N03 => "@intCast",
            .N04 => "@as(...) coercion",
            .N05 => "pointer cast (@ptrCast, @alignCast, @constCast)",
            .N06 => "bit reinterpretation (@truncate, @bitCast)",
            .N07 => "many-pointer [*]T where a slice would do",
            .N08 => "result through an out-pointer parameter",
            .N09 => "sentinel return (-1)",
            .N10 => "mutable binding (var)",
            .N11 => "translation helper (__name)",
            .N12 => "C linkage (extern, callconv(.c))",
            .N13 => "index loop: while (i < n) : (i += 1)",
            .N14 => "undefined / unreachable",
            .N15 => "wrapping arithmetic (+% -% *%)",
            .N16 => "pointer/integer conversion",
            .N17 => "snake_case function name",
            .N18 => "@intFromBool",
        };
    }
};

pub const AuditSummary = struct {
    counts: [PATTERN_COUNT]usize = @splat(0),
    code_lines: usize = 0,
    files: usize = 0,

    pub fn add(self: *AuditSummary, other: AuditSummary) void {
        for (0..PATTERN_COUNT) |i| {
            self.counts[i] += other.counts[i];
        }
        self.code_lines += other.code_lines;
        self.files += other.files;
    }

    pub fn count(self: AuditSummary, id: PatternId) usize {
        return self.counts[@intFromEnum(id)];
    }

    pub fn totalHits(self: AuditSummary) usize {
        var acc: usize = 0;
        for (self.counts) |c| acc += c;
        return acc;
    }

    pub fn castHits(self: AuditSummary) usize {
        return self.count(.N03) + self.count(.N04) + self.count(.N06);
    }

    pub fn passesHardZeroGates(self: AuditSummary) bool {
        return self.count(.N01) == 0 and
            self.count(.N02) == 0 and
            self.count(.N11) == 0 and
            self.count(.N12) == 0 and
            self.count(.N17) == 0;
    }

    /// Returns true iff `self` has 0 regressions on every single category `N01..N18`
    /// relative to `baseline`.
    pub fn hasZeroRegressionsVs(self: AuditSummary, baseline: AuditSummary) bool {
        for (0..PATTERN_COUNT) |i| {
            if (self.counts[i] > baseline.counts[i]) return false;
        }
        return true;
    }

    /// Strict Pareto improvement: zero regressions on all 18 categories AND strictly fewer total hits
    /// (or identical hits with strictly fewer bytes when `self_bytes < base_bytes`).
    pub fn paretoImproves(
        self: AuditSummary,
        baseline: AuditSummary,
        self_bytes: usize,
        base_bytes: usize,
    ) bool {
        if (!self.hasZeroRegressionsVs(baseline)) return false;
        const self_tot = self.totalHits();
        const base_tot = baseline.totalHits();
        if (self_tot < base_tot) return true;
        return self_tot == base_tot and self_bytes < base_bytes;
    }

    pub fn per1k(self: AuditSummary, id: PatternId) f64 {
        const denom: f64 = @floatFromInt(@max(@as(usize, 1), self.code_lines));
        const num: f64 = @floatFromInt(self.count(id));
        return (1000.0 * num) / denom;
    }
};

inline fn isWord(c: u8) bool {
    return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or (c >= '0' and c <= '9') or c == '_';
}

inline fn isLowerOrDigit(c: u8) bool {
    return (c >= 'a' and c <= 'z') or (c >= '0' and c <= '9');
}

inline fn isSpace(c: u8) bool {
    return c == ' ' or c == '\t' or c == '\n' or c == '\r' or c == 0x0b or c == 0x0c;
}

inline fn atWordBoundary(s: []const u8, pos: usize) bool {
    const prev_w = if (pos > 0) isWord(s[pos - 1]) else false;
    const next_w = if (pos < s.len) isWord(s[pos]) else false;
    return prev_w != next_w;
}

/// Exact implementation of `audit_patterns_v0.py:strip(s)`:
///   1) `re.sub(r'//[^\n]*', '', s)`
///   2) `re.sub(r'"(\\.|[^"\\\n])*"', '""', s)`
pub fn stripCommentsAndStrings(gpa: Allocator, src: []const u8) ![]u8 {
    var no_comments: std.ArrayListUnmanaged(u8) = .empty;
    defer no_comments.deinit(gpa);
    try no_comments.ensureTotalCapacity(gpa, src.len);

    var i: usize = 0;
    while (i < src.len) {
        if (i + 1 < src.len and src[i] == '/' and src[i + 1] == '/') {
            i += 2;
            while (i < src.len and src[i] != '\n') : (i += 1) {}
        } else {
            no_comments.appendAssumeCapacity(src[i]);
            i += 1;
        }
    }

    const s = no_comments.items;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.ensureTotalCapacity(gpa, s.len);

    i = 0;
    while (i < s.len) {
        if (s[i] == '"') {
            var matched_end: ?usize = null;
            var j: usize = i + 1;
            while (j < s.len and s[j] != '\n') {
                if (s[j] == '"') {
                    matched_end = j + 1;
                    break;
                } else if (s[j] == '\\') {
                    if (j + 1 < s.len and s[j + 1] != '\n') {
                        j += 2;
                    } else {
                        break;
                    }
                } else {
                    j += 1;
                }
            }
            if (matched_end) |end_pos| {
                try out.appendSlice(gpa, "\"\"");
                i = end_pos;
                continue;
            }
        }
        try out.append(gpa, s[i]);
        i += 1;
    }
    return out.toOwnedSlice(gpa);
}

fn tryMatchTestHeader(s: []const u8, start_pos: usize) ?usize {
    var p = start_pos;
    while (p < s.len and isSpace(s[p])) : (p += 1) {}
    if (p + 4 > s.len or !std.mem.eql(u8, s[p .. p + 4], "test")) return null;
    p += 4;
    while (p < s.len and isSpace(s[p])) : (p += 1) {}

    if (p < s.len and s[p] == '"') {
        var q = p + 1;
        while (q < s.len and s[q] != '"' and s[q] != '\n') : (q += 1) {}
        if (q < s.len and s[q] == '"') {
            p = q + 1;
        } else {
            return null;
        }
    } else if (p < s.len and isWord(s[p])) {
        while (p < s.len and isWord(s[p])) : (p += 1) {}
    }

    while (p < s.len and isSpace(s[p])) : (p += 1) {}
    if (p < s.len and s[p] == '{') return p + 1;
    return null;
}

/// Exact implementation of `audit_patterns_v0.py:untest(s)`.
pub fn stripTestBlocks(gpa: Allocator, s: []const u8) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.ensureTotalCapacity(gpa, s.len);

    var copy_cursor: usize = 0;
    var pos: usize = 0;
    while (pos <= s.len) {
        if (pos >= copy_cursor and (pos == 0 or s[pos - 1] == '\n')) {
            if (tryMatchTestHeader(s, pos)) |after_lbrace| {
                try out.appendSlice(gpa, s[copy_cursor..pos]);
                var j: usize = after_lbrace;
                var depth: usize = 1;
                while (depth > 0 and j < s.len) : (j += 1) {
                    if (s[j] == '{') {
                        depth += 1;
                    } else if (s[j] == '}') {
                        depth -= 1;
                    }
                }
                copy_cursor = j;
                pos = j;
                continue;
            }
        }
        if (pos == s.len) break;
        pos += 1;
    }
    try out.appendSlice(gpa, s[copy_cursor..]);
    return out.toOwnedSlice(gpa);
}

fn matchExactWordAt(l: []const u8, pos: usize, kw: []const u8) ?usize {
    if (!atWordBoundary(l, pos)) return null;
    if (pos + kw.len > l.len) return null;
    if (!std.mem.eql(u8, l[pos .. pos + kw.len], kw)) return null;
    if (!atWordBoundary(l, pos + kw.len)) return null;
    return kw.len;
}

fn matchBuiltinAt(l: []const u8, pos: usize, name_with_at: []const u8) ?usize {
    if (pos + name_with_at.len > l.len) return null;
    if (!std.mem.eql(u8, l[pos .. pos + name_with_at.len], name_with_at)) return null;
    if (!atWordBoundary(l, pos + name_with_at.len)) return null;
    return name_with_at.len;
}

fn matchPatternAt(id: PatternId, l: []const u8, pos: usize) ?usize {
    switch (id) {
        .N01 => {
            if (!atWordBoundary(l, pos)) return null;
            if (pos + 5 > l.len or !std.mem.eql(u8, l[pos .. pos + 2], "c_")) return null;
            const suffixes = [_][]const u8{
                "ulonglong",
                "longlong",
                "ulong",
                "short",
                "uint",
                "long",
                "char",
                "int",
            };
            for (suffixes) |suf| {
                const end = pos + 2 + suf.len;
                if (end <= l.len and std.mem.eql(u8, l[pos + 2 .. end], suf) and atWordBoundary(l, end)) {
                    return 2 + suf.len;
                }
            }
            return null;
        },
        .N02 => {
            if (pos + 4 <= l.len and std.mem.eql(u8, l[pos .. pos + 4], "[*c]")) return 4;
            return null;
        },
        .N03 => return matchBuiltinAt(l, pos, "@intCast"),
        .N04 => {
            if (pos + 4 <= l.len and std.mem.eql(u8, l[pos .. pos + 4], "@as(")) return 4;
            return null;
        },
        .N05 => {
            return matchBuiltinAt(l, pos, "@ptrCast") orelse
                matchBuiltinAt(l, pos, "@alignCast") orelse
                matchBuiltinAt(l, pos, "@constCast");
        },
        .N06 => {
            return matchBuiltinAt(l, pos, "@truncate") orelse
                matchBuiltinAt(l, pos, "@bitCast");
        },
        .N07 => {
            if (pos + 4 > l.len or !std.mem.eql(u8, l[pos .. pos + 3], "[*]")) return null;
            const p = pos + 3;
            if (p + 7 <= l.len and std.mem.eql(u8, l[p .. p + 6], "const ") and isWord(l[p + 6])) {
                return 3 + 6 + 1;
            }
            if (isWord(l[p])) return 4;
            return null;
        },
        .N08 => {
            if (!atWordBoundary(l, pos)) return null;
            if (pos + 5 > l.len or !std.mem.eql(u8, l[pos .. pos + 3], "out")) return null;
            var p = pos + 3;
            if (p < l.len and l[p] == '_') p += 1;
            while (p < l.len and isWord(l[p])) : (p += 1) {}
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            if (p >= l.len or l[p] != ':') return null;
            p += 1;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            if (p >= l.len or l[p] != '*') return null;
            p += 1;
            if (p + 5 <= l.len and std.mem.eql(u8, l[p .. p + 5], "const")) return null;
            return p - pos;
        },
        .N09 => {
            if (pos + 8 > l.len or !std.mem.eql(u8, l[pos .. pos + 6], "return")) return null;
            var p = pos + 6;
            if (p >= l.len or !isSpace(l[p])) return null;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            if (p + 2 <= l.len and std.mem.eql(u8, l[p .. p + 2], "-1") and atWordBoundary(l, p + 2)) {
                return (p + 2) - pos;
            }
            if (p + 8 <= l.len and std.mem.eql(u8, l[p .. p + 4], "@as(")) {
                const inner_start = p + 4;
                const rel_close = std.mem.indexOfScalar(u8, l[inner_start..], ')') orelse return null;
                const close_p = inner_start + rel_close;
                const inner = l[inner_start..close_p];
                if (inner.len >= 3 and std.mem.endsWith(u8, inner, "-1")) {
                    var q = inner.len - 2;
                    while (q > 0 and isSpace(inner[q - 1])) : (q -= 1) {}
                    if (q > 0 and inner[q - 1] == ',') {
                        return (close_p + 1) - pos;
                    }
                }
            }
            return null;
        },
        .N10 => {
            if (!atWordBoundary(l, pos)) return null;
            if (pos + 6 > l.len or !std.mem.eql(u8, l[pos .. pos + 3], "var")) return null;
            var p = pos + 3;
            if (p >= l.len or !isSpace(l[p])) return null;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            const w_start = p;
            while (p < l.len and isWord(l[p])) : (p += 1) {}
            if (p == w_start) return null;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            if (p < l.len and (l[p] == ':' or l[p] == '=')) return (p + 1) - pos;
            return null;
        },
        .N11 => {
            if (!atWordBoundary(l, pos)) return null;
            if (pos + 4 > l.len or !std.mem.eql(u8, l[pos .. pos + 2], "__")) return null;
            var p = pos + 2;
            const w_start = p;
            while (p < l.len and isWord(l[p])) : (p += 1) {}
            if (p == w_start) return null;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            if (p < l.len and l[p] == '(') return (p + 1) - pos;
            return null;
        },
        .N12 => {
            if (matchExactWordAt(l, pos, "extern")) |n| return n;
            if (pos + 12 <= l.len and std.mem.eql(u8, l[pos .. pos + 12], "callconv(.c)")) return 12;
            return null;
        },
        .N13 => {
            if (pos + 16 > l.len or !std.mem.eql(u8, l[pos .. pos + 5], "while")) return null;
            var p = pos + 5;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            if (p >= l.len or l[p] != '(') return null;
            const cond_start = p + 1;
            const rel_close1 = std.mem.indexOfScalar(u8, l[cond_start..], ')') orelse return null;
            const close1 = cond_start + rel_close1;
            if (std.mem.indexOfScalar(u8, l[cond_start..close1], '<') == null) return null;
            p = close1 + 1;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            if (p >= l.len or l[p] != ':') return null;
            p += 1;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            if (p >= l.len or l[p] != '(') return null;
            p += 1;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            const w_start = p;
            while (p < l.len and isWord(l[p])) : (p += 1) {}
            if (p == w_start) return null;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            if (p + 2 > l.len or !std.mem.eql(u8, l[p .. p + 2], "+=")) return null;
            p += 2;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            if (p >= l.len or l[p] != '1') return null;
            p += 1;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            if (p < l.len and l[p] == ')') return (p + 1) - pos;
            return null;
        },
        .N14 => {
            return matchExactWordAt(l, pos, "undefined") orelse
                matchExactWordAt(l, pos, "unreachable");
        },
        .N15 => {
            if (pos + 2 <= l.len and (l[pos] == '+' or l[pos] == '-' or l[pos] == '*') and l[pos + 1] == '%') {
                return 2;
            }
            return null;
        },
        .N16 => {
            return matchBuiltinAt(l, pos, "@intFromPtr") orelse
                matchBuiltinAt(l, pos, "@ptrFromInt");
        },
        .N17 => {
            if (!atWordBoundary(l, pos)) return null;
            if (pos + 7 > l.len or !std.mem.eql(u8, l[pos .. pos + 2], "fn")) return null;
            var p = pos + 2;
            if (p >= l.len or !isSpace(l[p])) return null;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            const id_start = p;
            while (p < l.len and (isLowerOrDigit(l[p]) or l[p] == '_')) : (p += 1) {}
            const ident = l[id_start..p];
            if (ident.len < 3 or ident[0] == '_') return null;
            const first_us = std.mem.indexOfScalar(u8, ident, '_') orelse return null;
            if (first_us == 0 or first_us + 1 >= ident.len) return null;
            while (p < l.len and isSpace(l[p])) : (p += 1) {}
            if (p < l.len and l[p] == '(') return (p + 1) - pos;
            return null;
        },
        .N18 => return matchBuiltinAt(l, pos, "@intFromBool"),
    }
}

pub fn auditSource(gpa: Allocator, src: []const u8) !AuditSummary {
    const stripped = try stripCommentsAndStrings(gpa, src);
    defer gpa.free(stripped);
    const code = try stripTestBlocks(gpa, stripped);
    defer gpa.free(code);

    var summary = AuditSummary{ .files = 1 };
    var line_it = std.mem.splitScalar(u8, code, '\n');
    while (line_it.next()) |line| {
        if (std.mem.trim(u8, line, " \t\r\x0b\x0c").len > 0) {
            summary.code_lines += 1;
        }
        inline for (0..PATTERN_COUNT) |pid_int| {
            const pid: PatternId = @enumFromInt(pid_int);
            var pos: usize = 0;
            while (pos < line.len) {
                if (matchPatternAt(pid, line, pos)) |mlen| {
                    summary.counts[pid_int] += 1;
                    pos += @max(mlen, @as(usize, 1));
                } else {
                    pos += 1;
                }
            }
        }
    }
    return summary;
}

pub fn formatJsonAlloc(gpa: Allocator, summary: AuditSummary) ![]u8 {
    var aw: std.Io.Writer.Allocating = .init(gpa);
    defer aw.deinit();
    const w = &aw.writer;
    try w.writeAll("{\n");
    try w.print("  \"files\": {d},\n  \"code_lines\": {d},\n  \"total_hits\": {d},\n  \"hard_zero_gates_pass\": {},\n  \"counts\": {{\n", .{
        summary.files,
        summary.code_lines,
        summary.totalHits(),
        summary.passesHardZeroGates(),
    });
    for (0..PATTERN_COUNT) |i| {
        const pid: PatternId = @enumFromInt(i);
        const comma = if (i + 1 < PATTERN_COUNT) "," else "";
        try w.print("    \"{s}\": {d}{s}\n", .{ pid.code(), summary.counts[i], comma });
    }
    try w.writeAll("  },\n  \"per_1k\": {\n");
    for (0..PATTERN_COUNT) |i| {
        const pid: PatternId = @enumFromInt(i);
        const comma = if (i + 1 < PATTERN_COUNT) "," else "";
        try w.print("    \"{s}\": {d:.2}{s}\n", .{ pid.code(), summary.per1k(pid), comma });
    }
    try w.writeAll("  }\n}\n");
    return aw.toOwnedSlice();
}

test "audit_audit exact pattern parity and untest stripping" {
    const gpa = std.testing.allocator;
    const sample =
        \\// comment with c_int and [*c]u8 and @as(i32, 1)
        \\pub const MAGIC = @as(i32, 42);
        \\pub fn addWrap(a: u32, b: u32) u32 {
        \\    var i: usize = 0;
        \\    while (i < 4) : (i += 1) {
        \\        _ = "string with [*c]u8 and @intCast(x)";
        \\    }
        \\    return @intCast(a +% b);
        \\}
        \\test "ignored c_int [*c]u8 snake_fn" {
        \\    var x: c_int = @as(c_int, -1);
        \\    _ = &x;
        \\}
    ;
    const res = try auditSource(gpa, sample);
    try std.testing.expect(res.passesHardZeroGates());
    try std.testing.expectEqual(@as(usize, 1), res.count(.N03));
    try std.testing.expectEqual(@as(usize, 1), res.count(.N04));
    try std.testing.expectEqual(@as(usize, 1), res.count(.N10));
    try std.testing.expectEqual(@as(usize, 1), res.count(.N13));
    try std.testing.expectEqual(@as(usize, 1), res.count(.N15));
    try std.testing.expectEqual(@as(usize, 8), res.code_lines);
}
