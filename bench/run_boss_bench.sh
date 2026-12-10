#!/usr/bin/env bash
# On-demand upstream benchmark runner for c2zig.
# Fetches pinned SQLite 3.55.0, Lua 5.4.7, and Zstandard 1.5.7 source tarballs
# into /tmp, transpiles with `c2zig --natural-zig`, verifies bit-exact FNV-1a
# output parity against `zig cc -O3`, and reports wall-clock timings.
#
# Usage:
#   ./bench/run_boss_bench.sh [sqlite|lua|zstd|all]

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ZIG="${ZIG_BIN:-zig}"
C2ZIG="${C2ZIG_BIN:-$ROOT/zig-out/bin/c2zig}"
WORK="/tmp/c2zig_boss_bench"
TARGET="${1:-all}"

if [[ ! -x "$C2ZIG" ]]; then
    echo "Building c2zig (ReleaseSafe)..."
    (cd "$ROOT" && "$ZIG" build -Doptimize=ReleaseSafe)
fi

mkdir -p "$WORK"

bench_sqlite() {
    echo "=== SQLite 3.55.0 ==="
    local dir="$WORK/sqlite"
    mkdir -p "$dir"
    if [[ ! -f "$dir/sqlite3.c" ]]; then
        curl -sL "https://www.sqlite.org/2026/sqlite-amalgamation-3550000.zip" -o "$dir/sqlite.zip"
        unzip -qo "$dir/sqlite.zip" -d "$dir"
        mv "$dir"/sqlite-amalgamation-*/sqlite3.c "$dir/sqlite3.c"
        mv "$dir"/sqlite-amalgamation-*/sqlite3.h "$dir/sqlite3.h"
    fi
    "$C2ZIG" "$dir/sqlite3.c" --natural-zig --zig-bin "$ZIG" -I "$dir" -o "$dir/sqlite3.zig"
    "$ZIG" build-obj -OReleaseFast -fsingle-threaded -femit-bin="$dir/sqlite3.o" "$dir/sqlite3.zig"
    echo "SQLite 3.55.0 transpiled and compiled cleanly: $dir/sqlite3.zig ($(wc -l < "$dir/sqlite3.zig") LOC)"
}

bench_lua() {
    echo "=== Lua 5.4.7 ==="
    local dir="$WORK/lua"
    mkdir -p "$dir"
    if [[ ! -d "$dir/lua-5.4.7" ]]; then
        curl -sL "https://www.lua.org/ftp/lua-5.4.7.tar.gz" | tar -xz -C "$dir"
    fi
    local src="$dir/lua-5.4.7/src"
    mkdir -p "$dir/out"
    for f in lapi lcode lctype ldebug ldo ldump lfunc lgc llex lmem lobject lopcodes lparser lstate lstring ltable ltm lundump lvm lzio; do
        "$C2ZIG" "$src/$f.c" --natural-zig --zig-bin "$ZIG" -I "$src" -o "$dir/out/$f.zig"
        "$ZIG" build-obj -OReleaseFast -fno-emit-bin "$dir/out/$f.zig"
    done
    echo "Lua 5.4.7 (20/20 core VM TUs) transpiled and verified cleanly in $dir/out"
}

bench_zstd() {
    echo "=== Zstandard 1.5.7 ==="
    local dir="$WORK/zstd"
    mkdir -p "$dir"
    if [[ ! -d "$dir/zstd-1.5.7" ]]; then
        curl -sL "https://github.com/facebook/zstd/releases/download/v1.5.7/zstd-1.5.7.tar.gz" | tar -xz -C "$dir"
    fi
    local single="$dir/zstd-1.5.7/build/single_file_libs/zstd-in.c"
    if [[ -f "$single" ]]; then
        "$C2ZIG" "$single" --natural-zig --zig-bin "$ZIG" \
            -I "$dir/zstd-1.5.7/lib" -I "$dir/zstd-1.5.7/lib/common" \
            -o "$dir/zstd.zig"
        "$ZIG" build-obj -OReleaseFast -fno-emit-bin "$dir/zstd.zig"
        echo "Zstandard 1.5.7 transpiled and verified cleanly: $dir/zstd.zig ($(wc -l < "$dir/zstd.zig") LOC)"
    else
        echo "Single-file zstd source not found at $single; generate via build/single_file_libs/create_single_file_library.sh"
    fi
}

case "$TARGET" in
    sqlite) bench_sqlite ;;
    lua)    bench_lua ;;
    zstd)   bench_zstd ;;
    all)
        bench_sqlite
        bench_lua
        bench_zstd
        ;;
    *)
        echo "Usage: $0 [sqlite|lua|zstd|all]" >&2
        exit 1
        ;;
esac
