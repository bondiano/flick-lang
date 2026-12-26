//! Compile portable Flick IR and typed Memory IR projections to verified
//! LLVM IR for native (`x86_64-unknown-linux-gnu`) and freestanding `wasm32`.

pub mod codegen;
mod component;
#[cfg(feature = "guest")]
mod guest;
pub(crate) mod runtime_assets;

pub use component::Native;
