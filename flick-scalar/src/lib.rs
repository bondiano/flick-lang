//! Scalar leaf code of the Flick VM: `Int` arithmetic under the numeric
//! policy, the NaN-boxed value encoding shared by the Engine's flat heap and
//! its native regions, and the header words of the heap's objects.
//!
//! The crate has no dependencies and uses only scalars, so Aeneas translates
//! it to Lean, where `proof/` proves each function against its specification
//! (`just aeneas`). Callers use these functions directly, so the verified code
//! is the code that runs.

#![no_std]

pub mod header;
pub mod numeric;
pub mod value;
