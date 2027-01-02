//! Portable code generation helpers shared by the JS/Go emitters and frontend.
//! These Rust modules are build dependencies, not a public plugin ABI.

pub mod atomic_progress;
mod bridge;
pub mod bridge_select;
pub mod effects;
pub mod exports;
#[cfg(any(feature = "specialize", feature = "suspension", test))]
pub(crate) mod fast_hash;
pub mod inline_span;
pub mod js_fmt;
pub mod kernel;
mod lang;
pub mod loops;
pub mod names;
pub mod operands;
pub mod order;
pub mod ownership;
pub mod reach;
pub mod sourcemap;
pub mod suites;
pub mod tail;

pub use bridge::EffectBridge;
pub use lang::Known;

pub use flick_ir as ir;
pub mod consteval;
pub mod decision;
pub mod dict_norm;
pub mod layout;
pub mod numeric;
#[cfg(any(feature = "opt", test))]
pub mod opt;
#[cfg(any(feature = "specialize", test))]
pub mod specialize;

#[cfg(feature = "perceus")]
pub mod perceus;

#[cfg(any(feature = "suspension", test))]
pub mod suspension;
