//! The Go emitter of the official Go backend, linked natively for the
//! compiler's own parity tests and its development adapter.

pub use flick_backend_go::codegen::*;
pub use flick_backend_go::specialize;

#[cfg(test)]
mod adt_tests;
#[cfg(test)]
mod bigint_tests;
#[cfg(test)]
mod buffer_slot_tests;
#[cfg(test)]
mod compose_tests;
#[cfg(test)]
mod decide_tests;
#[cfg(test)]
mod direct_loop_tests;
#[cfg(test)]
mod direct_tests;
#[cfg(test)]
mod eval_order_tests;
#[cfg(test)]
pub(crate) mod fixture_tests;
#[cfg(test)]
mod foreign_pkg_tests;
#[cfg(test)]
mod foreign_tests;
#[cfg(test)]
mod fun_tests;
#[cfg(test)]
mod hashmap_typed_tests;
#[cfg(test)]
mod inline_cost_tests;
#[cfg(test)]
mod list_fuse_tests;
#[cfg(test)]
mod list_typed_tests;
#[cfg(test)]
mod local_alias_tests;
#[cfg(test)]
mod local_array_tests;
#[cfg(test)]
mod loops_tests;
#[cfg(test)]
mod option_tests;
#[cfg(test)]
mod own_tests;
#[cfg(test)]
mod perform_tests;
#[cfg(test)]
mod projection_tests;
#[cfg(test)]
mod quantified_tests;
#[cfg(test)]
mod record_tests;
#[cfg(test)]
mod recursive_adt_tests;
#[cfg(test)]
mod ref_tests;
#[cfg(test)]
mod runtime_reach_tests;
#[cfg(test)]
mod scalar_fields_tests;
#[cfg(test)]
mod schema_json_tests;
#[cfg(test)]
mod small_inlines_tests;
#[cfg(test)]
mod sources_tests;
#[cfg(test)]
mod specialize_fallback_tests;
#[cfg(test)]
mod specialize_tests;
#[cfg(test)]
mod std_adt_tests;
#[cfg(test)]
mod stream_fuse_tests;
#[cfg(test)]
mod string_ascii_tests;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tuple_ordering_tests;
#[cfg(test)]
mod typed_tests;
#[cfg(test)]
mod untyped_list_tests;
#[cfg(test)]
mod value_slot_tests;
