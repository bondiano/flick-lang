//! Final published interfaces, shared by every target and plain-data preparation.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};
use std::path::Path;
use std::sync::OnceLock;

use crate::iface::{self, Built, Interface, Target};
use crate::parallel::parallel;
use crate::project::abi;
use crate::project::{Compilation, Compiled, KeptInterface, machines, published_machine};

/// The interfaces that a build publishes, by module.
pub struct Published<'a>(BTreeMap<&'a str, PublishedInterface<'a>>);

struct PublishedInterface<'a> {
    checked: &'a KeptInterface,
    built: Built<'a>,
    /// Both together, for what reads the types of a module.
    whole: OnceLock<Interface>,
}

impl PublishedInterface<'_> {
    fn whole(&self) -> &Interface {
        (self.whole).get_or_init(|| self.built.interface(self.checked))
    }
}

impl Published<'_> {
    pub fn get(&self, module: &str) -> Option<&Interface> {
        self.0.get(module).map(PublishedInterface::whole)
    }

    /// See [`Interface::runtime_values`].
    pub fn runtime_values(&self, module: &str) -> Option<Vec<String>> {
        let published = self.0.get(module)?;
        Some(published.checked.outline().runtime_values())
    }

    /// What [`iface::write_compact`] gives for the interface of `module`.
    pub fn file(&self, module: &str) -> Result<String, String> {
        let published = &self.0[module];
        let Some(json) = published.checked.json() else {
            return iface::write_compact(published.whole());
        };
        let file = published.built.file(json)?;
        debug_assert_eq!(iface::write_compact(published.whole()).as_ref(), Ok(&file));
        Ok(file)
    }
}

/// The interfaces a build of `compilation` publishes, without looking into
/// those of modules that an earlier run checked.
pub fn published<'a>(
    compilation: &'a Compilation,
    package: Option<&str>,
    root: Option<&Path>,
    targets: Option<&[Target]>,
) -> Result<Published<'a>, String> {
    let modules = &compilation.modules;
    let by_name: HashMap<&str, &KeptInterface> = (modules.iter())
        .map(|module| (module.name.as_str(), &module.interface))
        .collect();
    let checked_interfaces = |name: &str| by_name.get(name).map(|&found| (**found).clone());
    // an interface built before has an ABI, which its readers take over
    let alone = (modules.iter()).all(|module| module.interface.outline().abi.is_none());
    let own_abi =
        |module: &Compiled| alone && module.ir.package() == module.package.as_deref().or(package);
    let all: Vec<usize> = (0..modules.len()).collect();
    let mut published: BTreeMap<&str, PublishedInterface<'_>> = parallel(&all, |at| {
        let module = &modules[at];
        let abi = if own_abi(module) {
            Cow::Borrowed(module.ir.abi(&module.interface))
        } else {
            let package = module.package.as_deref().or(package);
            Cow::Owned(abi::of(
                &module.ir,
                &module.interface,
                package,
                &checked_interfaces,
            ))
        };
        let path = root.and_then(|root| module.path.strip_prefix(root).ok());
        let built = Built {
            abi,
            dependencies: BTreeMap::new(),
            source: path.map(|path| path.to_string_lossy().replace('\\', "/")),
            // only the js target compiles a library's modules
            targets: targets.map_or_else(|| vec![Target::Js], <[Target]>::to_vec),
            machines: Vec::new(),
        };
        let interface = PublishedInterface {
            checked: &module.interface,
            built,
            whole: OnceLock::new(),
        };
        (module.name.as_str(), interface)
    })
    .into_iter()
    .collect();
    for found in machines(modules) {
        if let Some(published) = published.get_mut(found.value.module.as_str()) {
            let machine = published_machine(&found, published.whole());
            published.built.machines.extend(machine);
            published.whole.take();
        }
    }
    // Hash only finalized ABI, including backend availability, exactly as published.
    let fingerprints: BTreeMap<&str, String> = parallel(&all, |at| {
        let module = &modules[at];
        let name = module.name.as_str();
        let published = &published[name];
        if !own_abi(module) {
            return Ok((name, iface::fingerprint(published.whole())?));
        }
        let print = module.ir.print(&module.interface)?;
        let fingerprint = print.with(&published.built.targets);
        debug_assert_eq!(
            iface::fingerprint(published.whole()).as_ref(),
            Ok(&fingerprint)
        );
        Ok((name, fingerprint))
    })
    .into_iter()
    .collect::<Result<_, String>>()?;
    for module in modules {
        let published = published
            .get_mut(module.name.as_str())
            .expect("every compiled module has a published interface");
        let known = |name: &String| Some((name.clone(), fingerprints.get(name.as_str())?.clone()));
        published.built.dependencies = module.imports.iter().filter_map(known).collect();
        published.whole.take();
    }
    Ok(Published(published))
}

pub fn published_interfaces<'a>(
    compilation: &'a Compilation,
    package: Option<&str>,
    root: Option<&Path>,
    targets: Option<&[Target]>,
) -> Result<BTreeMap<&'a str, Interface>, String> {
    let published = published(compilation, package, root, targets)?;
    let whole = |interface: PublishedInterface<'_>| {
        (interface.whole.into_inner())
            .unwrap_or_else(|| interface.built.interface(interface.checked))
    };
    Ok((published.0.into_iter())
        .map(|(name, interface)| (name, whole(interface)))
        .collect())
}
