//! Compile portable Flick IR to a WebAssembly core module or WIT component.

pub mod codegen;
mod component;
#[cfg(feature = "guest")]
mod guest;

pub use component::Wasm;
