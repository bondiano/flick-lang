//! Integration tests of the compiler, one module per former test binary: each
//! of those linked the compiler again. Binaries of their own: the suites a
//! recipe, the docs or the Nix package's check select by name (`check`,
//! `corpus`, `features`, `fuzz`, `ir_round_trip`, `projection`,
//! `stdlib_signatures`, `transformer_captures`), `scaling`, whose timings need
//! no neighbours, and `implicit_packages`, which sets the process's one set of
//! implicit packages.

// `pub`, as each was a crate root: what a file exports still counts as used
pub mod alias_kinds;
pub mod bounded_buffer;
pub mod builtin_provenance;
#[cfg(feature = "native-project")]
pub mod channels;
#[cfg(feature = "native-project")]
pub mod charts;
#[cfg(feature = "native-project")]
pub mod clocks;
pub mod consteval_node;
pub mod counted_bigint_conversion;
pub mod counted_int_string_adapters;
pub mod counted_scalar_adapters;
#[cfg(feature = "native-project")]
pub mod described;
#[cfg(feature = "native-project")]
pub mod exported;
#[cfg(feature = "native-project")]
pub mod handled;
#[cfg(feature = "native-js")]
pub mod implicit_imports;
#[cfg(all(feature = "native-project", feature = "contracts"))]
pub mod inductive;
#[cfg(feature = "native-project")]
pub mod journals;
#[cfg(all(feature = "native-project", feature = "ide"))]
pub mod machine_editor;
#[cfg(feature = "native-project")]
pub mod machines;
pub mod memory_placement;
#[cfg(feature = "native-project")]
pub mod modelled;
pub mod module_contract_publication;
#[cfg(feature = "native-project")]
pub mod records;
#[cfg(all(feature = "ide", feature = "native-project"))]
pub mod reviewed;
#[cfg(feature = "native-project")]
pub mod ruled;
#[cfg(feature = "native-project")]
pub mod saved_machines;
#[cfg(feature = "native-project")]
pub mod searches;
pub mod service_implementation_contracts;
#[cfg(feature = "native-project")]
pub mod simulated;
#[cfg(all(feature = "contracts", feature = "native-project"))]
pub mod simulations;
pub mod source_package_layout;
#[cfg(feature = "native-project")]
pub mod specs;
#[cfg(all(feature = "contracts", feature = "native-project"))]
mod steps;
#[cfg(feature = "native-project")]
pub mod systems;
#[cfg(feature = "native-project")]
pub mod traces;
pub mod vm_graphics;
pub mod vm_graphics_commands;
#[cfg(feature = "native-project")]
pub mod waits;
#[cfg(feature = "native-project")]
pub mod witnesses;
