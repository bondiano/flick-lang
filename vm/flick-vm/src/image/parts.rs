//! Images put together from parts that are encoded apart, as a build keeps
//! those of the modules that did not change.

use flick_core::iface::Interface;
use flick_core::ir::memory::{Name, Program};

use super::format::{cbor_encode, encode_around, framed};
use super::save::{module_record, static_image_of_lowered};
use super::{BundledVmPlugin, ImageError};

/// The record of a module for [`ImageParts::interfaces`].
///
/// # Errors
///
/// Returns an error if the interface is not closed.
pub fn interface_part(interface: &Interface) -> Result<Vec<u8>, ImageError> {
    cbor_encode(&module_record(interface.clone())?, "interfaces")
}

/// A program for [`ImageParts::program`]: it counts from zero.
///
/// # Errors
///
/// Returns an error if the program has no encoding.
pub fn program_part(program: &Program) -> Result<Vec<u8>, ImageError> {
    framed(program, "memory-ir")
}

/// An image of a program that has not run.
pub struct ImageParts {
    pub entry: Option<Name>,
    pub root_layer: Option<Name>,
    /// The modules in order.
    pub modules: Vec<String>,
    /// The records of the modules, one after another.
    pub interfaces: Vec<u8>,
    /// The programs of the image, one after another.
    pub program: Vec<u8>,
    pub static_areas: Vec<(Name, Option<u64>)>,
    pub vm_plugins: Vec<BundledVmPlugin>,
}

impl ImageParts {
    /// The file of the image.
    ///
    /// # Errors
    ///
    /// Returns an error if the image is too large.
    pub fn encode(self) -> Result<Vec<u8>, ImageError> {
        let around = Program::default();
        let mut image = static_image_of_lowered(around, Vec::new(), self.entry, self.root_layer)?
            .with_vm_plugins(self.vm_plugins)
            .with_static_areas(self.static_areas);
        image.manifest.modules = self.modules;
        encode_around(&image, self.interfaces, self.program)
    }
}
