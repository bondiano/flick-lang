//! The VM plugins a program's packages ship, carried in its image: each pin
//! with its component, so the image runs away from the project.

#[cfg(not(target_arch = "wasm32"))]
use std::collections::BTreeMap;
use std::collections::BTreeSet;

#[cfg(not(target_arch = "wasm32"))]
use flick_core::iface::{Decl, Entity, Export, Interface, Namespace};
#[cfg(not(target_arch = "wasm32"))]
use flick_core::types::Type;
use serde::{Deserialize, Serialize};
use serde_bytes as byte_string;

use super::format::sha256_bytes;
use super::{ImageError, VmImage, compiler_hash, format_hash, memory_ir_hash};

/// The VM plugin of one package.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImagePlugin {
    /// The package that ships it.
    pub package: String,
    /// The text of its `vm-plugin.json`.
    pub pin: String,
    #[serde(with = "byte_string")]
    pub component: Vec<u8>,
}

/// What a build without the component host reads of a pin.
#[derive(Deserialize)]
struct PinHead {
    identity: PinIdentity,
    sha256: String,
}

#[derive(Deserialize)]
struct PinIdentity {
    id: String,
}

impl ImagePlugin {
    fn head(&self) -> Result<PinHead, ImageError> {
        serde_json::from_str(&self.pin).map_err(|err| {
            ImageError::Corrupt(format!(
                "the VM plugin of package `{}` has no readable pin: {err}",
                self.package
            ))
        })
    }

    /// The plugin's id, `<id>` of `from "plugin:<id>"`.
    ///
    /// # Errors
    /// When the pin is unreadable.
    pub fn id(&self) -> Result<String, ImageError> {
        self.head().map(|head| head.identity.id)
    }

    /// Why `route` refuses the program, naming the package.
    #[must_use]
    pub fn unsupported(&self, route: &str) -> String {
        format!(
            "package `{}` ships a VM plugin, which {route} does not link; \
             use `flick run --target vm`",
            self.package
        )
    }

    fn check(&self) -> Result<(), ImageError> {
        let digest = format_hash(&sha256_bytes(&self.component));
        if self.head()?.sha256.eq_ignore_ascii_case(&digest) {
            return Ok(());
        }
        Err(ImageError::Corrupt(format!(
            "the VM plugin of package `{}` does not match its pin: its sha256 is {digest}",
            self.package
        )))
    }
}

impl VmImage {
    /// The VM plugins of the program's packages, in the order they load.
    #[must_use]
    pub fn plugins(&self) -> &[ImagePlugin] {
        &self.plugins
    }

    /// Attaches the VM plugins of the program's packages.
    ///
    /// # Errors
    /// When a component differs from its pin, two plugins are of one
    /// package, or the image carries live state.
    pub fn with_plugins(mut self, plugins: Vec<ImagePlugin>) -> Result<Self, ImageError> {
        self.plugins = plugins;
        self.check_plugins()?;
        Ok(self)
    }

    /// Checks the plugins of an image that may come from anywhere.
    pub(super) fn check_plugins(&self) -> Result<(), ImageError> {
        let mut packages = BTreeSet::new();
        for plugin in &self.plugins {
            if !packages.insert(plugin.package.as_str()) {
                return Err(ImageError::Corrupt(format!(
                    "two VM plugins of package `{}`",
                    plugin.package
                )));
            }
            plugin.check()?;
        }
        // a run with plugins starts from the initializers, not from saved values
        if !self.plugins.is_empty()
            && (self.has_initialized_globals() || !self.heap.objects.is_empty())
        {
            return Err(ImageError::Corrupt(
                "an image with saved state carries VM plugins".into(),
            ));
        }
        Ok(())
    }

    /// The interface of each module with its private `foreign` bindings,
    /// against which plugins are linked.
    #[cfg(not(target_arch = "wasm32"))]
    #[must_use]
    pub fn declared_interfaces(&self) -> Vec<Interface> {
        (self.interfaces.iter())
            .map(|record| {
                let mut interface = record.interface.clone();
                let private = foreign_exports(&record.name, &record.foreign_schemes);
                interface.exports.extend(private);
                interface
            })
            .collect()
    }
}

/// The `foreign` bindings of `module` with `schemes`, as exports.
#[cfg(not(target_arch = "wasm32"))]
pub(super) fn foreign_exports<'a>(
    module: &'a str,
    schemes: &'a BTreeMap<String, Type>,
) -> impl Iterator<Item = Export> + 'a {
    schemes.iter().map(|(name, scheme)| Export {
        entity: Entity {
            module: module.to_owned(),
            namespace: Namespace::Value,
            name: name.clone(),
        },
        decl: Decl::Foreign,
        parent: None,
        scheme: Some(scheme.clone()),
        definition: None,
        blocked: None,
        at: None,
        via: Vec::new(),
    })
}

/// Checks that this build can load `image` and that it needs no VM plugin:
/// a host that links none must not run the program without them.
pub(super) fn verify_loadable(image: &VmImage) -> Result<(), ImageError> {
    let expected_compiler = compiler_hash();
    if image.compiler_hash != expected_compiler {
        return Err(ImageError::CompilerHashMismatch {
            expected: expected_compiler,
            found: image.compiler_hash,
        });
    }
    let expected_ir = memory_ir_hash();
    if image.memory_ir_hash != expected_ir {
        return Err(ImageError::MemoryIrHashMismatch {
            expected: expected_ir,
            found: image.memory_ir_hash,
        });
    }
    if let Some(plugin) = image.plugins().first() {
        return Err(ImageError::Vm(plugin.unsupported("this route")));
    }
    Ok(())
}
