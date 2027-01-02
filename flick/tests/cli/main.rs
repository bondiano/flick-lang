//! Integration tests of the `flick` command, one module per former test
//! binary: most of those linked the compiler again. Binaries of their own: the
//! suites a recipe selects by name (`e2e`, `go_main`, `unicode_path`,
//! `sql_postgres`, `conduit`, `plugins`, `backends`, `default_backend`),
//! `ffi_command`, whose snapshot files are named by its module path, and
//! `ignored_tests`, which the justfile names.

#[path = "../common/mod.rs"]
mod common;

// `pub`, as each was a crate root: what a file exports still counts as used
pub mod agent_bench;
pub mod agent_claude;
pub mod agent_context;
pub mod agent_fix;
pub mod agent_guidance;
pub mod agent_init;
pub mod agent_json;
pub mod backend_options;
pub mod build_command;
pub mod build_inputs;
pub mod build_runner;
pub mod build_ui;
pub mod builtins_cache;
pub mod builtins_timings;
pub mod check_command;
pub mod cli_devtools;
pub mod cli_entries;
pub mod cli_fullstack;
pub mod cli_project;
pub mod cli_resources;
pub mod cli_run;
pub mod cli_run_client;
pub mod cli_template;
pub mod cli_toolchain;
pub mod computed_types;
pub mod content_mapper;
pub mod control_handlers;
#[cfg(feature = "wasm-backends")]
pub mod damaged_caches;
pub mod dependency_updates;
pub mod diff_command;
pub mod doc_run_examples;
pub mod dts_command;
pub mod dts_gadt;
pub mod e2e_native_primitives;
pub mod e2e_numbers;
pub mod emission_units;
pub mod erased_witness;
pub mod examples;
pub mod fetched_dependencies;
pub mod ffi_forms;
pub mod first_slice;
pub mod fmt_command;
pub mod forwarding_timing;
pub mod help_command;
pub mod incremental_programs;
pub mod incremental_report;
mod known_cases;
pub mod lsp_command;
mod machine_fusion;
pub mod mcp_command;
pub mod migrate_command;
pub mod module_store;
pub mod pack_command;
pub mod package_cache;
pub mod package_js;
pub mod package_modules;
pub mod package_ts;
pub mod prelude_boundary;
pub mod project_check;
pub mod prove_against;
pub mod prove_bundles;
pub mod prove_command;
pub mod prove_contracts;
pub mod prove_contracts_extra;
pub mod prove_counterexamples;
pub mod prove_lints;
pub mod prove_long_chains;
pub mod prove_named_bundles;
pub mod prove_revisions;
pub mod quantified_compat;
pub mod repl;
#[cfg(feature = "vm")]
pub mod repl_attach;
pub mod repl_compare;
pub mod repl_completion;
pub mod repl_editor;
pub mod repl_errors;
pub mod repl_packages;
pub mod repl_phrases;
pub mod repl_project;
#[cfg(feature = "vm")]
pub mod repl_promote;
pub mod repl_redef;
pub mod repl_resilience;
#[cfg(feature = "vm")]
pub mod repl_test_affected;
#[cfg(feature = "vm")]
pub mod repl_test_command;
#[cfg(feature = "vm")]
pub mod repl_watches;
pub mod repository;
pub mod rpc_cross;
pub mod rpc_rt;
pub mod rt_js_output;
pub mod rt_stages;
pub mod schema_export;
pub mod schema_export_parity;
pub mod semver_availability;
pub mod semver_pack;
pub mod source_packages;
pub mod spec_chart;
pub mod spec_clock;
pub mod spec_closing;
pub mod spec_command;
pub mod spec_export;
pub mod spec_policy;
pub mod spec_proof;
pub mod spec_simulation;
pub mod spec_system;
#[cfg(feature = "vm")]
mod spec_theorem;
#[cfg(unix)]
pub mod spec_tlc;
pub mod spec_trace;
pub mod spec_watch;
pub mod std_bindings;
pub mod std_edits;
pub mod std_providers;
pub mod std_resolver;
pub mod std_trust;
pub mod target_profiles;
pub mod test_blocks;
pub mod test_command;
pub mod test_companions;
pub mod test_each;
pub mod test_fixtures;
pub mod test_hooks;
pub mod test_suite;
pub mod type_let_packages;
pub mod ui_extraction;
#[cfg(all(
    any(target_os = "linux", target_os = "macos"),
    any(target_arch = "aarch64", target_arch = "x86_64")
))]
pub mod upgrade;
pub mod vm;
pub mod vm_c_ffi;
pub mod vm_echo;
pub mod vm_exe;
#[cfg(feature = "vm")]
pub mod vm_extensions;
pub mod vm_host;
pub mod vm_http;
#[cfg(feature = "vm")]
pub mod vm_http_hot_reload_guide;
pub mod vm_image;
pub mod vm_lazy_code;
pub mod vm_live_console;
pub mod vm_live_timers;
#[cfg(feature = "vm")]
pub mod vm_memory_report;
pub mod vm_native;
pub mod vm_no_alloc;
pub mod vm_pinned;
pub mod vm_prepared;
pub mod vm_runtime;
pub mod vm_static;
pub mod vm_std_cli;
pub mod vm_test_runner;
pub mod vm_tiers;
pub mod vm_triangle;
pub mod wasm_demo;
pub mod workflows;
pub mod workspace;
