const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});

    const exe_mod = b.createModule(.{
        .root_source_file = b.path("src/main.zig"),
        .target = target,
        .optimize = optimize,
        .link_libc = true,
        .strip = optimize != .debug,
    });

    const exe = b.addExecutable(.{
        .name = "c2zig",
        .root_module = exe_mod,
    });
    b.installArtifact(exe);

    const run_cmd = b.addRunArtifact(exe);
    run_cmd.step.dependOn(b.getInstallStep());
    const run_step = b.step("run", "Run c2zig");
    run_step.dependOn(&run_cmd.step);

    // 1. Core unit tests (rooted at src/main.zig so all modular passes run)
    const unit_mod = b.createModule(.{
        .root_source_file = b.path("src/main.zig"),
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    });
    const unit_tests = b.addTest(.{
        .name = "c2zig-unit-tests",
        .root_module = unit_mod,
    });
    const run_unit_tests = b.addRunArtifact(unit_tests);

    // 2. Live differential C vs Zig + wasm32-freestanding zero-import test suite
    const diff_opts = b.addOptions();
    diff_opts.addOptionPath("c2zig_bin", exe.getEmittedBin());
    diff_opts.addOption([]const u8, "zig_exe", b.graph.zig_exe);

    const diff_mod = b.createModule(.{
        .root_source_file = b.path("tests/diff_test.zig"),
        .target = target,
        .optimize = optimize,
    });
    diff_mod.addOptions("build_options", diff_opts);
    const diff_tests = b.addTest(.{
        .name = "c2zig-diff-tests",
        .root_module = diff_mod,
    });
    const run_diff_tests = b.addRunArtifact(diff_tests);

    // 3. Cross-ISA SSE/SSE2 @Vector bit-exact test suite
    const simd_mod = b.createModule(.{
        .root_source_file = b.path("tests/simd_test.zig"),
        .target = target,
        .optimize = optimize,
    });
    simd_mod.addOptions("build_options", diff_opts);
    const simd_tests = b.addTest(.{
        .name = "c2zig-simd-tests",
        .root_module = simd_mod,
    });
    const run_simd_tests = b.addRunArtifact(simd_tests);

    const test_step = b.step("test", "Run unit tests, live C-vs-Zig diff suite, and cross-ISA SIMD suite");
    test_step.dependOn(&run_unit_tests.step);
    test_step.dependOn(&run_diff_tests.step);
    test_step.dependOn(&run_simd_tests.step);

    const unit_only = b.step("test-unit", "Run core unit tests only");
    unit_only.dependOn(&run_unit_tests.step);

    const diff_only = b.step("test-diff", "Run live C-vs-Zig differential tests");
    diff_only.dependOn(&run_diff_tests.step);

    const simd_only = b.step("test-simd", "Run cross-ISA SSE/SSE2 @Vector tests");
    simd_only.dependOn(&run_simd_tests.step);
}
