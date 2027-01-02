//! The state machines of a compilation and their specs: what each machine
//! does, read from the typed IR, and the digest of its behavior.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::slice;
use std::sync::OnceLock;

use flick_ir::{Expr, ExprKind, ItemKind, Module, Span, TypeDecl, TypeRef};
use flick_spec::{
    CHART_LABEL, LABEL, Machine, Reader, SEMANTICS, SPEC_LABEL, SYSTEM_LABEL, Unsupported,
    declared, known_host, machine, reached,
};
use sha2::{Digest, Sha256};

use super::ModuleIr;
use super::load::Compiled;
use crate::iface::{Interface, MachineModel, Namespace};
use crate::ir::builtins::builtin_module_of;
use crate::ir::identity::{CodeRef, ValueId, closed_code_over};
use crate::source::FileId;
#[cfg(feature = "ide")]
use crate::types::builtins_of;
use crate::types::{NativeOverrideEnv, builtin_sources};
use crate::world::PerWorld;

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
    /// The value that has its single rules.
    pub chart: Option<Marked>,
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
        let labels = module.ir.facts().labels.iter();
        labels
            .filter(move |(of, _)| of == kind)
            .map(|(_, name)| Marked {
                module: module.name.clone(),
                package: module.package.clone(),
                code: module.ir.name().to_owned(),
                name: name.clone(),
            })
    })
}

/// The built-in module `name` with the body of each function in Flick and no
/// clause for a target. Most of the library is never asked for.
fn library(name: &str) -> Option<&'static Module> {
    static MODULES: PerWorld<HashMap<&'static str, OnceLock<Option<Module>>>> = PerWorld::new();
    let modules = MODULES.get_or_init(|| {
        let names = builtin_sources().iter().map(|(name, _)| *name);
        names.map(|name| (name, OnceLock::new())).collect()
    });
    let lower = || {
        let bodies = NativeOverrideEnv {
            disable_native_overrides: true,
            ..NativeOverrideEnv::builtins().clone()
        };
        // a pure function has the same code whichever way the runtime takes stages
        let mut module = builtin_module_of(name, false)?.module_for(Some(&bodies));
        // no file of a project has this place
        module.each_span_mut(&mut |span| span.file = FileId::new(u32::MAX));
        Some(module)
    };
    modules.get(name)?.get_or_init(lower).as_ref()
}

/// The code that machines and specs are read from: the modules of a
/// compilation over the library.
pub struct Descriptions<'a> {
    modules: &'a [Compiled],
    own: HashMap<&'a str, &'a ModuleIr>,
}

impl<'a> Descriptions<'a> {
    pub fn new(modules: &'a [Compiled]) -> Self {
        let own = modules.iter().map(|m| (m.ir.name(), &m.ir));
        Self {
            modules,
            own: own.collect(),
        }
    }

    fn module(&self, name: &str) -> Option<&'a Module> {
        let own = self.own.get(name).map(|ir| &***ir);
        own.or_else(|| library(name))
    }

    pub fn reader(&self) -> Reader<'_> {
        Reader::new(|name| self.module(name))
    }

    /// Whether code outside the module may name the constructors of its type.
    #[cfg(feature = "ide")]
    pub(super) fn shows(&self, module: &str, ty: &str) -> bool {
        let own = self.modules.iter().find(|m| m.ir.name() == module);
        let own = own.map(|m| &*m.interface);
        let library = || builtins_of(false).iter().find(|i| i.module == module);
        own.or_else(library).is_some_and(|interface| {
            (interface.exports.iter()).any(|export| {
                export.entity.namespace == Namespace::Constructor
                    && export.parent.as_deref() == Some(ty)
            })
        })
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
                let rules = chart.map(|chart| (&*chart.code, &*chart.name));
                let machine = machine(&mut reader, (&value.code, &value.name), rules);
                let types = machine.as_ref().ok().map(|machine| &machine.types);
                FoundMachine {
                    digest: types
                        .zip(code)
                        .and_then(|(types, code)| digest(types, &code)),
                    value,
                    chart: chart.cloned(),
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
        let module = |value: &Marked| self.modules.iter().position(|m| m.ir.name() == value.code);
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

    /// The value `name` of a module by the name that its importers use.
    pub(super) fn value(&self, module: &str, name: &str) -> Option<Marked> {
        let home = self.modules.iter().find(|home| home.name == module)?;
        Some(Marked {
            module: home.name.clone(),
            package: home.package.clone(),
            code: home.ir.name.clone(),
            name: name.to_owned(),
        })
    }

    /// The digest of a machine whose type is over `types`: of its code, of all
    /// the code it calls and of the types of its values.
    pub(super) fn behavior(
        &self,
        reader: &Reader<'_>,
        value: &Marked,
        types: &[TypeRef],
    ) -> Option<String> {
        let types: Vec<&TypeRef> = types.iter().collect();
        let code = self.addresses(slice::from_ref(value)).pop()??;
        digest(&reached(reader, &types), &code)
    }

    /// The address of the code of each value.
    fn addresses(&self, named: &[Marked]) -> Vec<Option<CodeRef>> {
        let homes: BTreeSet<Option<&str>> = named.iter().map(|v| v.package.as_deref()).collect();
        let addresses: BTreeMap<Option<&str>, _> = (homes.into_iter())
            .map(|home| {
                let of = named.iter().filter(|v| v.package.as_deref() == home);
                let code = self.reached(of.map(|value| value.code.as_str()));
                let host = known_host().map(|(module, name)| ["std", module, name]);
                (home, closed_code_over(code, &self.origins(home), host))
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
    fn reached<'b>(&self, from: impl Iterator<Item = &'b str>) -> Vec<&'a Module> {
        let mut names: BTreeSet<String> = from.map(str::to_owned).collect();
        let mut waiting: Vec<String> = names.iter().cloned().collect();
        let mut code = Vec::new();
        while let Some(name) = waiting.pop() {
            let Some(module) = self.module(&name) else {
                continue;
            };
            module.each_referenced_module(&mut |name| {
                if names.insert(name.to_owned()) {
                    waiting.push(name.to_owned());
                }
            });
            code.push(module);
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
        let library = builtin_sources().iter();
        let builtins = library.map(|(name, _)| ((*name).to_owned(), "std".to_owned()));
        let modules = (self.modules.iter()).map(|m| (m.ir.name().to_owned(), of(m)));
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

/// Goes through each expression that the value reaches, itself or through
/// others.
fn each_reached(reader: &Reader<'_>, value: &Marked, found: &mut dyn FnMut(&Expr)) {
    let mut known = BTreeSet::from([(value.code.clone(), value.name.clone())]);
    let mut waiting: Vec<_> = known.iter().cloned().collect();
    while let Some((module, name)) = waiting.pop() {
        let Some(body) = body(reader, &module, &name) else {
            continue;
        };
        body.walk_preorder(&mut |e| {
            found(e);
            if let ExprKind::Global { module, name, .. } = &e.kind
                && known.insert((module.clone(), name.clone()))
            {
                waiting.push((module.clone(), name.clone()));
            }
        });
    }
}

/// The modules whose code the value calls.
fn uses(reader: &Reader<'_>, value: &Marked) -> BTreeSet<String> {
    let mut all = BTreeSet::from([value.code.clone()]);
    each_reached(reader, value, &mut |e| {
        if let ExprKind::Global { module, .. } = &e.kind {
            all.insert(module.clone());
        }
    });
    all
}

/// The operations that the value calls, each with its places.
pub(super) fn calls(reader: &Reader<'_>, value: &Marked) -> Vec<(String, Span)> {
    let mut all = Vec::new();
    each_reached(reader, value, &mut |e| {
        if let ExprKind::Perform { effect, op, .. } = &e.kind {
            all.push((format!("{effect}.{op}"), e.span));
        }
    });
    all.sort_by_key(|(_, at)| (at.file, at.start));
    all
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
