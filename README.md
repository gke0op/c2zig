# c2zig

[![CI](https://github.com/gke0op/c2zig/actions/workflows/ci.yml/badge.svg)](https://github.com/gke0op/c2zig/actions/workflows/ci.yml)
![Zig 0.17.0](https://img.shields.io/badge/zig-0.17.0-f7a41d?style=flat-square)
![v0.1.1](https://img.shields.io/badge/version-v0.1.1-blue?style=flat-square)
![License: MIT](https://img.shields.io/badge/license-MIT-green?style=flat-square)

Deterministic, pure-Zig C-to-Zig 0.17 transpiler — one-shots SQLite, Lua, and Zstd into wrapper-free, C-speed Zig and zero-import WebAssembly.

## Verified Benchmarks

Measured on `v0.1.1` against `zig cc -O3`:

| Suite / Codebase | Scale | Result |
| --- | --- | --- |
| **Upstream C corpus** | 37 / 37 repos (480,352 C LOC) | One-shot transpiled; 23 / 23 live bit-exact differential proofs vs `zig cc -O3` |
| **SQLite 3.55.0** | 276,609 C LOC -> 103,913 Zig LOC (2,420 pure-Zig fns) | Bit-exact across 5 workloads + 200 dynamic SQL queries; **0.9994x** best / **1.0021x** median vs `zig cc -O3` |
| **Meta Zstandard v1.5.7** | 28,111 C LOC -> 57,401 Zig LOC (3.49 s transpile) | 99.55% pure-Zig coverage (16/16 hot fns lifted, 5 cold demoted externs); bit-exact frames across Levels 1, 3, 6, 12, 19 |
| **Lua 5.4.7** | 30,098 C LOC (20 / 20 TUs) | 100% C-free VM (`luaV_execute` 83-opcode loop lifted); 6 / 6 Lua programs bit-exact |
| **7-Engine Multi-TU Geomean** | `kissfft`, `libccd`, `tinygl`, `plutovg`, `renderer`, `ik`, `libfixmath` | **0.6170x** Native Zig `-OReleaseFast` (1.62x faster than `zig cc -O3`); **0.7682x** V8 WebAssembly `+simd128` |
| **Zero-Import WebAssembly** | 70 / 70 Tier-2 C libraries | Instantiates via `WebAssembly.instantiate(bytes, {})` with **0** host imports |
| **Cross-ISA SIMD Lifting** | 56 SSE/SSE2 intrinsics -> Zig `@Vector` | Bit-exact across `x86_64`, `aarch64`, `riscv64`, and `wasm32-freestanding` (`+simd128`) |

Reproduce upstream one-shot transpilation and `-OReleaseFast` object compilation for SQLite 3.55.0, Lua 5.4.7, and Zstandard 1.5.7 locally (downloads pinned tarballs into `/tmp`):

```sh
./bench/verify_upstream.sh
```

## Quick Start

Requires **Zig 0.17.0** (or `0.17.x`).

```sh
zig build -Doptimize=ReleaseSafe
```

Transpile a single C translation unit (natural wrapper-free Zig is enabled by default; pass `--keep-wrappers` to retain internal `C2z*` type wrappers), a `compile_commands.json` workspace, or audit generated output:

```sh
./zig-out/bin/c2zig input.c --natural-zig -o output.zig
./zig-out/bin/c2zig input.c --natural-zig --wasm -o output_wasm.zig
./zig-out/bin/c2zig workspace --compile-commands compile_commands.json --output-dir out/
./zig-out/bin/c2zig audit output.zig
```

Pass `--pure-zig-abi` to emit idiomatic camelCase pure-Zig APIs (`std.mem.Allocator`-lifted where heap calls occur) and `--strict` to `c2zig audit` to enforce all five hard-zero smell gates (`N01=0, N02=0, N11=0, N12=0, N17=0`).

### Verification Suites

| Command | What It Verifies |
| --- | --- |
| `zig build test -Doptimize=ReleaseSafe --summary all` | Full suite (100+ modular unit tests + live zero-`-lc` C-vs-Zig diff + 4/4 zero-import `.wasm` + cross-ISA SIMD) |
| `zig build test-unit` | Core compiler pipeline, CLI, auditor, workspace, and all 28 pass unit tests |
| `zig build test-diff` | Live `zig cc -O3` vs zero-`-lc` `c2zig` bit-exact parity + Section-2 zero-import `.wasm` check across all 4 fixtures |
| `zig build test-simd` | Cross-ISA SSE/SSE2 `<xmmintrin.h>` / `<emmintrin.h>` -> `@Vector` bit-exact suite |

## Architecture (5 Stages)

`c2zig` runs a deterministic five-stage compiler pipeline over C source and `compile_commands.json` workspaces:

| Stage | Pass Modules | Responsibility |
| --- | --- | --- |
| **0 · Pre-Aro Normalization** | `wild_c_norm.zig` | Resolves bitfields, switch-goto state machines (e.g., Lua's 83-opcode `luaV_execute`), macro-expanded `extern` tables, and no-op inline asm before frontend parsing |
| **1 · Aro Frontend & Surgical Demotion** | `aro_phase.zig`, `pipeline.zig` | Drives Zig 0.17's Aro `translate-c` under a mega-TU budget, isolating untranslatable cold helpers without cascade-demoting callers |
| **2 · SSA, Pointer & Runtime Lifting** | `ssa_unframe.zig`, `pointer_lift.zig`, `allocator_lift.zig`, `freestanding_rt.zig`, `wasm_totality.zig` | Recovers SSA form, promotes `[*c]T` to `*T` / `?*T` / `[*]T` / `[]const T`, backs zero-`-lc` and Wasm heap calls with a 16-byte-aligned header allocator or `.bss` L1D slab, and synthesizes freestanding C11 headers and stdlib |
| **3 · Tail Purification & SIMD Lifting** | `tail_purifier.zig`, `simd_lift.zig` | Rewrites bit builtins to `@ctz`/`@clz`/`@popCount`, widens `u1` control flags, applies `fastcc` hygiene, and lowers 56 SSE/SSE2 intrinsics and `@Vector` comparison masks to target-independent Zig `@Vector` |
| **4 · Sema-Verified Natural Unwrapper** | `natural_zig.zig` | Unwraps scaffolding helpers into idiomatic Zig with zero wrapper disguises, gating pointer and type promotions on live Zig Sema validation |

### Core Design Invariants

1. **Target-agnostic passes**: Every IR and AST transformation operates uniformly across native targets and `wasm32-freestanding`.
2. **Zero wrapper disguises**: Output emits direct Zig functions, types, and `@Vector` expressions rather than opaque C-runtime wrappers.
3. **Fail-closed AST/Sema rollback**: Any pass that fails Zig AST or Sema validation rolls back cleanly to the last verified state.
4. **C-parity performance**: Generated Zig targets parity with or better than `zig cc -O3` on both native and WebAssembly builds.

## Verified Benchmarks

All figures below are measured on the `v0.1.0` compiler release against `zig cc -O3`:

| Suite / Codebase | Scale | Result |
| --- | --- | --- |
| Upstream C corpus | 37 / 37 repos (480,352 C LOC) | One-shot transpiled; 23 / 23 live bit-exact differential proofs vs `zig cc -O3` |
| **SQLite 3.55.0** | 276,609 C LOC -> 103,913 Zig LOC (2,420 pure-Zig fns) | Bit-exact across 5 workloads + 200 dynamic SQL queries; **0.9994x** best / **1.0021x** median vs `zig cc -O3` |
| **Meta Zstandard v1.5.7** | 28,111 C LOC -> 57,401 Zig LOC (3.49 s transpile) | 99.55% pure-Zig coverage (16/16 hot fns lifted, 5 cold demoted externs); bit-exact frames across Levels 1, 3, 6, 12, 19 |
| **Lua 5.4.7** | 30,098 C LOC (20 / 20 TUs) | 100% C-free VM (`luaV_execute` 83-opcode loop lifted); 6 / 6 Lua programs bit-exact |
| **7-Engine Multi-TU Geomean** | `kissfft`, `libccd`, `tinygl`, `plutovg`, `renderer`, `ik`, `libfixmath` | **0.6170x** Native Zig `-OReleaseFast` (1.62x faster than `zig cc -O3`); **0.7682x** V8 WebAssembly `+simd128` |
| **Zero-Import WebAssembly** | 70 / 70 Tier-2 C libraries | Instantiates via `WebAssembly.instantiate(bytes, {})` with **0** host imports |
| **Cross-ISA SIMD Lifting** | 56 SSE/SSE2 intrinsics -> Zig `@Vector` | Bit-exact across `x86_64`, `aarch64`, `riscv64`, and `wasm32-freestanding` (`+simd128`) |

To verify upstream one-shot transpilation and `-OReleaseFast` object compilation of SQLite 3.55.0, Lua 5.4.7, and Zstandard 1.5.7 locally (downloads pinned upstream tarballs into `/tmp`):

```sh
./bench/verify_upstream.sh
```

## Known Boundaries

- **Cold demoted externs on Zstd 1.5.7**: 5 cold functions remain demoted to `extern` (99.55% pure-Zig coverage; 16/16 hot compression and decompression paths are lifted).
- **Allocator model**: Without `-lc`, heap helpers route through a 16-byte-aligned header allocator (`wasm_allocator` on Wasm, `page_allocator` on native); the `.bss` L1D slab allocator is single-threaded with automatic `libc` or header-allocator fallback above 16 KiB.
- **Roadmap**: Held-out evaluation across 10 untuned C codebases, full C11 `<stdatomic.h>` memory-order coverage, and per-thread slab arenas.

## License

MIT — see [LICENSE](LICENSE).
