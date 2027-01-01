//! The ignored tests that somebody runs by hand.

/// The ignored tests no recipe runs, and why; each must still exist.
pub const MANUAL: &[(&str, &str, &str)] = &[
    (
        "flick",
        "measure_typed_dsl_plugins",
        "a release timing probe needing two built plugin components and a raw output path",
    ),
    (
        "flick-core",
        "dump",
        "prints a tree for a file named by `DUMP`/`DUMP_FILE`",
    ),
    (
        "flick-core",
        "dump_explanations",
        "prints what the examples of each explanation report, for triage",
    ),
    (
        "flick-core",
        "write_fixes_of_built_in_signatures",
        "regenerates `packages/*/src`, a generator",
    ),
    (
        "flick-pretty",
        "printing_time_grows_linearly",
        "a timing probe; run it in release with `--nocapture`",
    ),
    (
        "flick-core",
        "measure_large_adts",
        "a CPU timing probe; run alone in the e2e profile with `--nocapture`",
    ),
    (
        "flick-backend-support",
        "measure_large_tagged_matches",
        "a decision-graph timing probe; run alone in the e2e profile with `--nocapture`",
    ),
    (
        "flick-backend-native",
        "measure_dense_simd_benchmarks",
        "the measurements of `docs/backends/dense-simd.md`, which need clang; run in release",
    ),
    (
        "flick-backend-native",
        "measure_llvm_pipeline_fusion",
        "the measurements of the fused pipelines, which need clang; run in release",
    ),
    (
        "flick-backend-native",
        "measure_native_transients_before_after",
        "the measurements of `docs/backends/transients.md`, which need clang; run in release",
    ),
    (
        "flick-backend-native",
        "measure_native_auto_arenas_before_after",
        "the measurements of `docs/backends/auto-arenas.md`, which need clang; run in release",
    ),
    (
        "flick-backend-native",
        "measure_native_defunc_before_after",
        "the measurements of `docs/backends/defunctionalization.md`, which need clang; run in release",
    ),
];
