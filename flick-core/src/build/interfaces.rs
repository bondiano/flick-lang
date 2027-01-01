//! The published interfaces of a build without a project on disk, which has no
//! machines and no fingerprints.

use std::collections::BTreeMap;
#[cfg(not(target_arch = "wasm32"))]
use std::collections::HashMap;
use std::path::Path;

use crate::iface::{Interface, Target};
use crate::parallel::parallel;
use crate::project::Compilation;
#[cfg(not(target_arch = "wasm32"))]
use crate::project::Compiled;
#[cfg(not(target_arch = "wasm32"))]
use crate::project::abi::{self, with_abi};

pub fn published_interfaces<'a>(
    compilation: &'a Compilation,
    package: Option<&str>,
    root: Option<&Path>,
    targets: Option<&[Target]>,
) -> Result<BTreeMap<&'a str, Interface>, String> {
    let modules = &compilation.modules;
    #[cfg(not(target_arch = "wasm32"))]
    let by_name: HashMap<&str, &Interface> = (modules.iter())
        .map(|module| (module.name.as_str(), &*module.interface))
        .collect();
    #[cfg(not(target_arch = "wasm32"))]
    let checked_interfaces = |name: &str| by_name.get(name).copied().cloned();
    // an interface built before has an ABI, which its readers take over
    #[cfg(not(target_arch = "wasm32"))]
    let alone = modules.iter().all(|module| module.interface.abi.is_none());
    #[cfg(not(target_arch = "wasm32"))]
    let own_abi =
        |module: &Compiled| alone && module.ir.package() == module.package.as_deref().or(package);
    #[cfg(target_arch = "wasm32")]
    let _ = package;
    // `extend`, not `collect`: collecting compiles a sort of these large
    // entries into the wasm compiler
    let mut published_interfaces: BTreeMap<&str, Interface> = BTreeMap::new();
    let all: Vec<usize> = (0..modules.len()).collect();
    published_interfaces.extend(parallel(&all, |at| {
        let module = &modules[at];
        #[cfg(not(target_arch = "wasm32"))]
        let mut published = {
            let package = module.package.as_deref().or(package);
            if own_abi(module) {
                with_abi(&module.interface, module.ir.abi(&module.interface).clone())
            } else {
                let abi = abi::of(&module.ir, &module.interface, package, &checked_interfaces);
                with_abi(&module.interface, abi)
            }
        };
        #[cfg(target_arch = "wasm32")]
        let mut published = (*module.interface).clone();
        if let Some(targets) = targets {
            published.targets = targets.to_vec();
        }
        published.source = root
            .and_then(|root| module.path.strip_prefix(root).ok())
            .map(|p| p.to_string_lossy().replace('\\', "/"));
        (module.name.as_str(), published)
    }));
    Ok(published_interfaces)
}
