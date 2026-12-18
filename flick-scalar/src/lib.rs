//! Scalar leaf code of the Flick VM: `Int` arithmetic under the numeric
//! policy and the NaN-boxed value encoding shared by the Engine's flat heap
//! and its native regions.
//!
//! The crate has no dependencies and uses only scalars, so Anneal can verify
//! it against the Lean specifications in `proof/` (`just anneal`). Callers use
//! these functions directly, so the verified code is the code that runs.

#![no_std]

pub mod numeric;
pub mod value;
