//! The state machines of a compilation: what each one does, read from the
//! typed IR, and the digest of its behavior.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::Module;
use flick_spec::{LABEL, Machine, Reader, SEMANTICS, Unsupported, machine};
use sha2::{Digest, Sha256};

use super::builtins::builtin_bundle_of;
use super::load::Compiled;
use crate::iface::{Interface, MachineModel, Namespace};
use crate::ir::identity::{CodeRef, ValueId, closed_code};

/// A value of a module that is a machine.
#[derive(Debug, Clone)]
pub struct FoundMachine {
    pub module: String,
    pub name: String,
    /// What it does, or why that cannot be read at all.
    pub machine: Result<Machine, Unsupported>,
    /// Changes with the behavior: with the code of the machine, all the code it
    /// calls and the types of its values, not with its layout or the names of
    /// its locals.
    pub digest: Option<String>,
}

/// The machines of `modules`, in the order of the modules.
pub fn machines(modules: &[Compiled]) -> Vec<FoundMachine> {
    let named: Vec<(&Compiled, &str)> = (modules.iter())
        .flat_map(|module| {
            let labels = module.ir.labels.iter();
            labels
                .filter(|(_, label)| label.kind == LABEL)
                .map(move |(name, _)| (module, &**name))
        })
        .collect();
    if named.is_empty() {
        return Vec::new();
    }
    // a pure function has the same code whichever way the runtime takes stages
    let builtins = &builtin_bundle_of(false).modules;
    let all = || modules.iter().map(|m| &*m.ir).chain(builtins);
    let homes: BTreeSet<Option<&str>> = named.iter().map(|(m, _)| m.package.as_deref()).collect();
    let digests: BTreeMap<Option<&str>, _> = (homes.into_iter())
        .map(|home| {
            let origins = origins(modules, builtins, home);
            let addresses = closed_code(all(), &origins);
            (home, addresses)
        })
        .collect();
    let mut reader = Reader::new(all());
    (named.into_iter())
        .map(|(module, name)| {
            let machine = machine(&mut reader, &module.ir.name, name);
            let code = digests[&module.package.as_deref()].get(&ValueId {
                origin: OWN.to_owned(),
                module: module.ir.name.clone(),
                name: name.to_owned(),
            });
            FoundMachine {
                module: module.name.clone(),
                name: name.to_owned(),
                digest: (machine.as_ref().ok().zip(code)).and_then(|(m, code)| digest(m, code)),
                machine,
            }
        })
        .collect()
}

/// The origin of the modules beside a machine. A package has no name of its
/// own while it is the project, so its machines have the same digest there and
/// in a project that depends on it.
const OWN: &str = "package";

/// The package of each module, as the package `home` sees it. The versions
/// are no part of it: the digest covers the code itself.
fn origins(
    modules: &[Compiled],
    builtins: &[Module],
    home: Option<&str>,
) -> BTreeMap<String, String> {
    let of = |module: &Compiled| match module.package.as_deref() {
        package if package == home => OWN.to_owned(),
        Some(package) => package.to_owned(),
        None => "workspace".to_owned(),
    };
    let builtins = builtins.iter().map(|m| (m.name.clone(), "std".to_owned()));
    let modules = modules.iter().map(|m| (m.ir.name.clone(), of(m)));
    builtins.chain(modules).collect()
}

fn digest(machine: &Machine, code: &CodeRef) -> Option<String> {
    let mut hasher = Sha256::new();
    hasher.update(b"flick:machine");
    hasher.update(SEMANTICS.to_le_bytes());
    hasher.update(code.group.to_wire());
    hasher.update(code.member.to_le_bytes());
    // the code names a constructor and not the others of its type
    hasher.update(serde_json::to_vec(&machine.types).ok()?);
    Some(format!("{:x}", hasher.finalize()))
}

/// What the interface of its module tells of a machine.
pub fn published(found: &FoundMachine, interface: &Interface) -> Option<MachineModel> {
    let machine = found.machine.as_ref().ok()?;
    let exported = |name: &str| {
        (interface.exports.iter()).any(|export| {
            export.entity.namespace == Namespace::Constructor && export.entity.name == name
        })
    };
    let mut graph = machine.graph(&exported);
    if !machine.publish {
        // the names of private functions stay in the module
        for transition in &mut graph.transitions {
            if !transition.unsupported.is_empty() {
                transition.unsupported = vec!["code that no rule can say".to_owned()];
            }
        }
    }
    Some(MachineModel {
        name: found.name.clone(),
        semantics: SEMANTICS,
        digest: found.digest.clone(),
        graph,
        model: machine.publish.then(|| Box::new(machine.clone())),
    })
}
