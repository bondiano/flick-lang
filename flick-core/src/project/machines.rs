//! The state machines of a compilation and their specs: what each machine
//! does, read from the typed IR, and the digest of its behavior.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use flick_ir::{Expr, ExprKind, ItemKind, Module, TypeDecl, TypeRef};
use flick_spec::{
    CHART_LABEL, LABEL, Machine, Reader, SEMANTICS, SPEC_LABEL, SYSTEM_LABEL, Unsupported,
    declared, machine, reached,
};
use sha2::{Digest, Sha256};

use super::builtins::builtin_bundle_of;
use super::load::Compiled;
use crate::iface::{Interface, MachineModel, Namespace};
use crate::ir::identity::{CodeRef, ValueId, closed_code};
use crate::types::NativeOverrideEnv;

/// A value that a package marks with a label, as a `machine` block gives one.
#[derive(Debug, Clone)]
pub struct Marked {
    /// The module, as its importers name it.
    pub module: String,
    /// The package of the module, when it is not the project's own.
    pub package: Option<String>,
    /// The module in the IR.
    pub code: String,
    pub name: String,
}

/// A value of a module that is a machine.
#[derive(Debug, Clone)]
pub struct FoundMachine {
    pub value: Marked,
    /// What it does, or why that cannot be read at all.
    pub machine: Result<Machine, Unsupported>,
    /// Changes with the behavior: with the code of the machine, all the code it
    /// calls and the types of its values, not with its layout or the names of
    /// its locals.
    pub digest: Option<String>,
}

/// A value of a module that is the spec of a machine.
#[derive(Debug, Clone)]
pub struct FoundSpec {
    pub value: Marked,
    /// The type of the state of its machine.
    pub state: TypeRef,
    /// Changes with what the spec asks, like the digest of a machine.
    pub digest: Option<String>,
    /// The system that the machine is checked in.
    pub system: Option<FoundSystem>,
}

/// A value of a module that is a machine with the parts around it.
#[derive(Debug, Clone)]
pub struct FoundSystem {
    pub value: Marked,
    pub digest: Option<String>,
    /// The modules whose code it calls, itself or through others.
    pub uses: BTreeSet<String>,
}

/// The machines of `modules`, in the order of the modules.
pub fn machines(modules: &[Compiled]) -> Vec<FoundMachine> {
    if marked(modules, LABEL).next().is_none() {
        return Vec::new();
    }
    Descriptions::new(modules).machines()
}

fn marked<'a>(modules: &'a [Compiled], kind: &'a str) -> impl Iterator<Item = Marked> + 'a {
    modules.iter().flat_map(move |module| {
        let labels = module.ir.labels.iter();
        labels
            .filter(move |(_, label)| label.kind == kind)
            .map(|(name, _)| Marked {
                module: module.name.clone(),
                package: module.package.clone(),
                code: module.ir.name.clone(),
                name: (**name).to_owned(),
            })
    })
}

/// The code that machines and specs are read from: the modules of a
/// compilation over the library, where each function has its body in Flick
/// and no clause for a target.
pub struct Descriptions<'a> {
    modules: &'a [Compiled],
    builtins: Vec<Cow<'static, Module>>,
}

impl<'a> Descriptions<'a> {
    pub fn new(modules: &'a [Compiled]) -> Self {
        // a pure function has the same code whichever way the runtime takes stages
        let bundle = builtin_bundle_of(false);
        let bodies = NativeOverrideEnv {
            disable_native_overrides: true,
            ..NativeOverrideEnv::builtins().clone()
        };
        let builtins = (0..bundle.modules.len())
            .map(|i| bundle.module_for_cow(i, Some(&bodies)))
            .collect();
        Self { modules, builtins }
    }

    fn code(&self) -> impl Iterator<Item = &Module> {
        let own = self.modules.iter().map(|m| &*m.ir);
        own.chain(self.builtins.iter().map(|m| &**m))
    }

    pub fn reader(&self) -> Reader<'_> {
        Reader::new(self.code())
    }

    pub fn machines(&self) -> Vec<FoundMachine> {
        let named: Vec<Marked> = marked(self.modules, LABEL).collect();
        let addresses = self.addresses(&named);
        let charts: Vec<Marked> = marked(self.modules, CHART_LABEL).collect();
        let mut reader = self.reader();
        let state = |reader: &Reader<'_>, value: &Marked| {
            let (types, _) = declared(reader, &value.code, &value.name)?;
            types.into_iter().next()
        };
        (named.into_iter().zip(addresses))
            .map(|(value, code)| {
                let of = state(&reader, &value);
                let chart = charts.iter().find(|chart| state(&reader, chart) == of);
                let chart = chart.map(|chart| (&*chart.code, &*chart.name));
                let machine = machine(&mut reader, (&value.code, &value.name), chart);
                let types = machine.as_ref().ok().map(|machine| &machine.types);
                FoundMachine {
                    digest: types
                        .zip(code)
                        .and_then(|(types, code)| digest(types, &code)),
                    value,
                    machine,
                }
            })
            .collect()
    }

    /// The specs, those of one module in the order of its source.
    pub fn specs(&self) -> Vec<FoundSpec> {
        let mut named: Vec<Marked> = marked(self.modules, SPEC_LABEL).collect();
        let reader = self.reader();
        let types = |value: &Marked| declared(&reader, &value.code, &value.name);
        let module = |value: &Marked| self.modules.iter().position(|m| m.ir.name == value.code);
        named.sort_by_cached_key(|value| (module(value), types(value).map(|(_, span)| span.start)));
        let addresses = self.addresses(&named);
        let systems = self.systems(&reader);
        (named.into_iter().zip(addresses))
            .filter_map(|(value, code)| {
                let within = |system: &&FoundSystem| {
                    let body = body(&reader, &value.code, &value.name);
                    body.is_some_and(|body| names(body, &system.value.code, &system.value.name))
                };
                Some(FoundSpec {
                    state: types(&value)?.0.first()?.clone(),
                    digest: code.and_then(|code| digest(&[], &code)),
                    system: systems.iter().find(within).cloned(),
                    value,
                })
            })
            .collect()
    }

    fn systems(&self, reader: &Reader<'_>) -> Vec<FoundSystem> {
        let named: Vec<Marked> = marked(self.modules, SYSTEM_LABEL).collect();
        let addresses = self.addresses(&named);
        (named.into_iter().zip(addresses))
            .map(|(value, code)| {
                let types = declared(reader, &value.code, &value.name).map(|(types, _)| types);
                let types: Vec<&TypeRef> = types.iter().flatten().collect();
                FoundSystem {
                    digest: code.and_then(|code| digest(&reached(reader, &types), &code)),
                    uses: uses(reader, &value),
                    value,
                }
            })
            .collect()
    }

    /// The address of the code of each value.
    fn addresses(&self, named: &[Marked]) -> Vec<Option<CodeRef>> {
        let homes: BTreeSet<Option<&str>> = named.iter().map(|v| v.package.as_deref()).collect();
        let addresses: BTreeMap<Option<&str>, _> = (homes.into_iter())
            .map(|home| {
                let of = named.iter().filter(|v| v.package.as_deref() == home);
                let code = self.reached(of.map(|value| value.code.as_str()));
                (home, closed_code(code, &self.origins(home)))
            })
            .collect();
        (named.iter())
            .map(|value| {
                let id = ValueId {
                    origin: OWN.to_owned(),
                    module: value.code.clone(),
                    name: value.name.clone(),
                };
                addresses[&value.package.as_deref()].get(&id).copied()
            })
            .collect()
    }

    /// The modules named by `from` and all that their code refers to: an
    /// address is of the code that a value reaches, and most of the library
    /// is not.
    fn reached<'b>(&'b self, from: impl Iterator<Item = &'b str>) -> Vec<&'b Module> {
        let modules: HashMap<&str, &Module> = self.code().map(|m| (m.name.as_str(), m)).collect();
        let mut names: BTreeSet<&str> = from.collect();
        let mut waiting: Vec<&str> = names.iter().copied().collect();
        let mut code = Vec::new();
        while let Some(module) = waiting.pop().and_then(|name| modules.get(name)) {
            module.each_referenced_module(&mut |name| {
                if let Some((&name, _)) = modules.get_key_value(name)
                    && names.insert(name)
                {
                    waiting.push(name);
                }
            });
            code.push(*module);
        }
        code
    }

    /// The package of each module, as the package `home` sees it. The versions
    /// are no part of it: the digest covers the code itself.
    fn origins(&self, home: Option<&str>) -> BTreeMap<String, String> {
        let of = |module: &Compiled| match module.package.as_deref() {
            package if package == home => OWN.to_owned(),
            Some(package) => package.to_owned(),
            None => "workspace".to_owned(),
        };
        let builtins = (self.builtins.iter()).map(|m| (m.name.clone(), "std".to_owned()));
        let modules = (self.modules.iter()).map(|m| (m.ir.name.clone(), of(m)));
        builtins.chain(modules).collect()
    }
}

fn body<'a>(reader: &Reader<'a>, module: &str, name: &str) -> Option<&'a Expr> {
    (reader.module(module)?.items.iter()).find_map(|item| match &item.kind {
        ItemKind::Value { name: n, body, .. } if n == name => Some(body),
        _ => None,
    })
}

/// Whether the code names this value of a module.
fn names(body: &Expr, of: &str, value: &str) -> bool {
    body.any_node(&mut |e| {
        matches!(&e.kind, ExprKind::Global { module, name, .. } if module == of && name == value)
    })
}

/// The modules whose code the value calls, itself or through others.
fn uses(reader: &Reader<'_>, value: &Marked) -> BTreeSet<String> {
    let mut known = BTreeSet::from([(value.code.clone(), value.name.clone())]);
    let mut waiting: Vec<_> = known.iter().cloned().collect();
    while let Some((module, name)) = waiting.pop() {
        let Some(body) = body(reader, &module, &name) else {
            continue;
        };
        body.walk_preorder(&mut |e| {
            if let ExprKind::Global { module, name, .. } = &e.kind
                && known.insert((module.clone(), name.clone()))
            {
                waiting.push((module.clone(), name.clone()));
            }
        });
    }
    known.into_iter().map(|(module, _)| module).collect()
}

/// The origin of the modules beside a machine. A package has no name of its
/// own while it is the project, so its machines have the same digest there and
/// in a project that depends on it.
const OWN: &str = "package";

fn digest(types: &[(String, TypeDecl)], code: &CodeRef) -> Option<String> {
    let mut hasher = Sha256::new();
    hasher.update(b"flick:machine");
    hasher.update(SEMANTICS.to_le_bytes());
    hasher.update(code.group.to_wire());
    hasher.update(code.member.to_le_bytes());
    // the code names a constructor and not the others of its type
    hasher.update(serde_json::to_vec(types).ok()?);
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
        name: found.value.name.clone(),
        semantics: SEMANTICS,
        digest: found.digest.clone(),
        graph,
        model: machine.publish.then(|| Box::new(machine.clone())),
    })
}
