//! What a module offers the emission of the others, and the program as the
//! emission of one module sees it: each thing it asks is an offer it reads,
//! so its code is kept until one of those is another.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use std::sync::{Arc, Mutex, PoisonError};

use flick_backend::units::{Offer, offer_input};
use flick_backend::{BuildRequest, Inputs, ModuleRole};
use flick_backend_support::dict_norm::{InstanceLookup, InstanceSummary, summary_of};
use flick_backend_support::opt::{self, Generic};
use flick_backend_support::reach::Key;
use flick_ir::{Expr, ExprKind, FileId, Item, ItemKind, Lit, Module, Span, TypeDecl};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use typed_arena::Arena;

use super::super::data::Data;
use super::super::optimize::Modules;
use super::{decode, encode};
use crate::codegen::{
    DirectMethods, EffectBridge, Resolved, Table, Types, Worker, direct_methods,
    exported_worker_for, lexical_rows, sync_candidate,
};
use crate::effects::runtime_specifier;

/// Where a module is.
#[derive(Serialize, Deserialize)]
pub(super) struct About {
    /// Its physical modules, itself first, each with the output path.
    pub files: Vec<(String, String)>,
    pub package: Option<String>,
    /// Whether it is compiled from source rather than built in.
    pub sourced: bool,
    /// The names it exports from a physical file of a lexical prefix.
    pub layout: Vec<(String, String)>,
}

/// A name a module exports or defines as a function or value.
#[derive(Default, Serialize, Deserialize)]
struct Shape {
    /// Whether other modules may name it.
    exported: bool,
    /// Whether these or the host may, so that it has a worker.
    public: bool,
    /// What defines it, without the code of its body.
    item: Option<Item>,
    /// What the build gives for the foreign module it is bound to.
    specifier: Option<String>,
}

/// The body of a function or method.
#[derive(Serialize, Deserialize)]
struct Body {
    generic: Generic,
    /// Whether it names only what another module may.
    copied: bool,
}

const ABOUT: &str = "about";

fn nowhere() -> Span {
    Span {
        file: FileId::new(0),
        start: 0,
        end: 0,
    }
}

/// What `module` offers: where it is and, for a release build, which looks
/// into the other modules, all that its items say.
pub(super) fn offers(request: &BuildRequest, data: &Data, module: &Module) -> Vec<Offer> {
    let meta = &request.modules[0];
    let files = (data
        .facts
        .get(&module.name)
        .into_iter()
        .flat_map(|f| &f.files))
    .map(|f| (f.module.clone(), f.output.clone()))
    .filter(|(physical, _)| *physical != module.name);
    let about = About {
        files: [(module.name.clone(), meta.output.clone())]
            .into_iter()
            .chain(files)
            .collect(),
        package: meta.package.clone(),
        sourced: meta.role != ModuleRole::Builtin,
        layout: lexical_rows(module),
    };
    let mut out = vec![offer(ABOUT.into(), &about)];
    if super::release(request) {
        // the places in a file say nothing to another one
        let mut module = module.clone();
        module.each_span_mut(&mut |span| *span = nowhere());
        release_offers(request, data, &module, &mut out);
    }
    out
}

fn offer(name: String, value: &impl Serialize) -> Offer {
    Offer {
        name,
        value: encode(value),
    }
}

fn release_offers(request: &BuildRequest, data: &Data, module: &Module, out: &mut Vec<Offer>) {
    let exports = (data.facts.get(&module.name)).map_or(&[][..], |f| &f.exports);
    let exported = |name: &str| exports.iter().any(|e| e == name);
    let public = |name: &str| {
        exported(name)
            || module.exports.host.iter().any(|h| h.name == name)
            || request.exports.iter().any(|e| e.symbol.name == name)
    };
    let specifier = |item: &Item| {
        let from = specifier_of(item)?;
        let found = data.foreign.iter().find(|r| r.spec == from)?;
        Some(found.specifier.clone())
    };
    let body = |name: &str| {
        let generic = opt::names_only(module, name, &|_| true)?;
        let copied = opt::names_only(module, name, &exported).is_some();
        Some(Body { generic, copied })
    };
    let mut named: Vec<&str> = Vec::new();
    for item in &module.items {
        let name = match &item.kind {
            ItemKind::Value { name, .. } => {
                if let Some(mut body) = body(name) {
                    out.push(offer(format!("body {name}"), &body));
                    without_code(&mut body.generic.body);
                    out.push(offer(format!("head {name}"), &body));
                }
                name
            }
            ItemKind::Foreign(f) => &f.name,
            ItemKind::Instance { info, methods } => {
                out.push(offer(format!("instance {}", info.name), &outline(item)));
                let methods = methods.iter().map(|(m, _)| format!("{}#{m}", info.name));
                let supers = info
                    .supers
                    .iter()
                    .map(|(s, _)| format!("{}^{s}", info.name));
                let bodies = methods
                    .chain(supers)
                    .filter_map(|name| Some(offer(format!("body {name}"), &body(&name)?)));
                out.extend(bodies);
                continue;
            }
            _ => continue,
        };
        named.push(name);
        let shape = Shape {
            exported: exported(name),
            public: public(name),
            item: Some(outline(item)),
            specifier: specifier(item),
        };
        out.push(offer(format!("shape {name}"), &shape));
    }
    for name in exports
        .iter()
        .filter(|name| !named.contains(&name.as_str()))
    {
        let shape = Shape {
            exported: true,
            ..Shape::default()
        };
        out.push(offer(format!("shape {name}"), &shape));
    }
    let types = module.types.iter();
    out.extend(types.map(|decl| offer(format!("type {}", decl.name), decl)));
}

/// The foreign module `item` is bound to.
fn specifier_of(item: &Item) -> Option<&str> {
    match &item.kind {
        ItemKind::Foreign(f) => f.binding.from(),
        _ => None,
    }
}

/// `item` without the code of its functions.
fn outline(item: &Item) -> Item {
    let mut item = item.clone();
    match &mut item.kind {
        ItemKind::Value { body, .. } => without_code(body),
        ItemKind::Instance { methods, .. } => {
            for (_, body) in methods {
                without_code(body);
            }
        }
        _ => {}
    }
    item
}

/// Leaves what an expression is: a function with its parameters, a value that
/// is there already, or one that is computed.
fn without_code(e: &mut Expr) {
    match &mut e.kind {
        ExprKind::Abstract(_, inner) => without_code(inner),
        ExprKind::Lambda { body, .. } => **body = unit(),
        ExprKind::Global { .. }
        | ExprKind::Con(_)
        | ExprKind::Lit(_)
        | ExprKind::ServiceTag(_)
        | ExprKind::Label(_) => {}
        _ => e.kind = ExprKind::Block(vec![], Box::new(unit())),
    }
}

fn unit() -> Expr {
    Expr::new(ExprKind::Lit(Lit::Unit), nowhere())
}

/// Answers by module and name that were given already.
struct Memo<V>(RefCell<HashMap<Key, V>>);

impl<V> Default for Memo<V> {
    fn default() -> Self {
        Self(RefCell::default())
    }
}

impl<V: Clone> Memo<V> {
    fn get(&self, module: &str, name: &str, ask: impl FnOnce() -> V) -> V {
        let key = (module.to_owned(), name.to_owned());
        if let Some(known) = self.0.borrow().get(&key) {
            return known.clone();
        }
        let answer = ask();
        self.0.borrow_mut().insert(key, answer.clone());
        answer
    }
}

/// Where modules are: the output path and the package of each, and the
/// physical file of each name they export from one of a lexical prefix.
#[derive(Default)]
pub(super) struct Places {
    pub paths: BTreeMap<String, String>,
    pub packages: BTreeMap<String, String>,
    pub layout: Vec<(Key, String)>,
}

/// The offers of the other modules, and where those are that were asked for.
pub(super) struct Offered<'a> {
    inputs: Mutex<&'a mut dyn Inputs>,
    abouts: Mutex<HashMap<String, Option<Arc<About>>>>,
}

impl<'a> Offered<'a> {
    pub(super) fn new(inputs: &'a mut dyn Inputs) -> Self {
        Self {
            inputs: Mutex::new(inputs),
            abouts: Mutex::default(),
        }
    }

    fn read<T: DeserializeOwned>(&self, module: &str, name: &str) -> Option<T> {
        let mut inputs = self.inputs.lock().unwrap_or_else(PoisonError::into_inner);
        let bytes = inputs.read(&offer_input(module, name));
        // a broken one would be of this backend: the host keeps them by digest
        Some(decode(&bytes.ok()?).expect("an offer of this backend"))
    }

    pub(super) fn about(&self, module: &str) -> Option<Arc<About>> {
        let known = || self.abouts.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(about) = known().get(module) {
            return about.clone();
        }
        let about = self.read(module, ABOUT).map(Arc::new);
        known().insert(module.to_owned(), about.clone());
        about
    }

    /// Where `code` and the modules it names are.
    pub(super) fn places(&self, code: &Module) -> Places {
        let mut named = BTreeSet::from([code.name.clone()]);
        code.each_referenced_module(&mut |module| {
            named.insert(module.to_owned());
        });
        let mut places = Places::default();
        for (module, about) in named.iter().filter_map(|m| Some((m, self.about(m)?))) {
            places.paths.extend(about.files.iter().cloned());
            let package = about.package.iter().cloned();
            places.packages.extend(package.map(|p| (module.clone(), p)));
            let layout = about.layout.iter().cloned();
            (places.layout).extend(layout.map(|(name, file)| ((module.clone(), name), file)));
        }
        places
    }

    /// Whether `module` is compiled from source rather than built in.
    pub(super) fn sourced(&self, module: &str) -> bool {
        self.about(module).is_some_and(|about| about.sourced)
    }
}

/// The program as the emission of the module `current` sees it.
pub(super) struct Program<'a> {
    current: &'a str,
    offered: &'a Offered<'a>,
    rt: bool,
    bridge: EffectBridge,
    /// The type parameters workers take a typed array for.
    layouts: HashMap<Key, usize>,
    /// Where the declarations that were read live.
    declarations: &'a Arena<TypeDecl>,
    shapes: Memo<Option<Rc<Shape>>>,
    instances: Memo<Option<Rc<Item>>>,
    bodies: Memo<Option<Rc<Body>>>,
    types: Memo<Option<&'a TypeDecl>>,
}

impl<'a> Program<'a> {
    pub(super) fn new(
        current: &'a str,
        offered: &'a Offered<'a>,
        rt: bool,
        bridge: EffectBridge,
        layouts: HashMap<Key, usize>,
        declarations: &'a Arena<TypeDecl>,
    ) -> Self {
        Self {
            current,
            offered,
            rt,
            bridge,
            layouts,
            declarations,
            shapes: Memo::default(),
            instances: Memo::default(),
            bodies: Memo::default(),
            types: Memo::default(),
        }
    }

    fn shape(&self, module: &str, name: &str) -> Option<Rc<Shape>> {
        let read = || {
            self.offered
                .read(module, &format!("shape {name}"))
                .map(Rc::new)
        };
        self.shapes.get(module, name, read)
    }

    fn instance(&self, module: &str, name: &str) -> Option<Rc<Item>> {
        let read = || {
            self.offered
                .read(module, &format!("instance {name}"))
                .map(Rc::new)
        };
        self.instances.get(module, name, read)
    }
}

impl Program<'_> {
    fn code(&self, owner: &str, offer: &str, copied: bool) -> Option<Generic> {
        let read = || self.offered.read(owner, offer).map(Rc::new);
        let body = self.bodies.get(owner, offer, read)?;
        (body.copied || !copied).then(|| body.generic.clone())
    }
}

impl InstanceLookup for Program<'_> {
    fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary> {
        summary_of(&*self.instance(module, name)?)
    }

    fn is_value_reachable(&self, module: &str, name: &str) -> bool {
        module == self.current || self.shape(module, name).is_some_and(|s| s.exported)
    }
}

impl Modules for Program<'_> {
    fn body(&self, owner: &str, name: &str, copied: bool) -> Option<Generic> {
        self.code(owner, &format!("body {name}"), copied)
    }

    fn head(&self, owner: &str, name: &str, copied: bool) -> Option<Generic> {
        if name.contains(['#', '^']) {
            return self.body(owner, name, copied);
        }
        self.code(owner, &format!("head {name}"), copied)
    }

    fn arity(&self, owner: &str, name: &str) -> Option<usize> {
        let shape = self.shape(owner, name)?;
        opt::arity(shape.item.as_ref()?).map(|(_, arity)| arity)
    }

    fn builtin(&self, owner: &str) -> bool {
        self.offered
            .about(owner)
            .is_some_and(|about| !about.sourced)
    }
}

impl Table<Worker> for Program<'_> {
    fn entry(&self, module: &str, name: &str) -> Option<Worker> {
        let shape = self.shape(module, name).filter(|shape| shape.public)?;
        let layout =
            |name: &str| (self.layouts.get(&(module.to_owned(), name.to_owned()))).copied();
        let specifier = |spec: &str| {
            (shape.specifier.clone()).unwrap_or_else(|| runtime_specifier(self.rt, spec))
        };
        let item = shape.item.as_ref()?;
        exported_worker_for(item, &layout, self.rt, self.bridge, &specifier)
            .map(|(_, worker)| worker)
    }
}

impl DirectMethods for Program<'_> {
    fn has(&self, module: &str, instance: &str, method: Option<&str>) -> bool {
        let Some(item) = self.instance(module, instance) else {
            return false;
        };
        let direct = direct_methods(&item);
        method.map_or(!direct.is_empty(), |method| {
            direct.iter().any(|(_, m)| *m == method)
        })
    }
}

impl Types for Program<'_> {
    fn decl(&self, module: &str, name: &str) -> Option<&TypeDecl> {
        let read = || {
            let decl = self.offered.read(module, &format!("type {name}"))?;
            Some(&*self.declarations.alloc(decl))
        };
        self.types.get(module, name, read)
    }
}

impl Table<(usize, usize)> for Program<'_> {
    fn entry(&self, module: &str, name: &str) -> Option<(usize, usize)> {
        let shape = self.shape(module, name).filter(|_| self.rt)?;
        let item = shape.item.as_ref()?;
        let resolved = shape.specifier.as_ref().zip(specifier_of(item));
        let resolved = resolved.map(|(specifier, spec)| Resolved {
            module: module.to_owned(),
            spec: spec.to_owned(),
            specifier: specifier.clone(),
        });
        sync_candidate(module, item, resolved.as_slice())
            .filter(|candidate| candidate.holds(self.bridge))
            .map(|candidate| (candidate.dicts, candidate.arity))
    }
}
