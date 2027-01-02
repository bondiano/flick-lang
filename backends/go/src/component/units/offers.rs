//! What a module of a release build offers the emission of the others, and the
//! program as the emission of one module sees it: each thing it asks is an
//! offer it reads, so its answer is kept until one of those is another.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};

use flick_backend::units::{Offer, offer_input};
use flick_backend::{BuildRequest, Diagnostic, Inputs, ModuleRole};
use flick_backend_support::dict_norm::{InstanceLookup, InstanceSummary, summary_of};
use flick_backend_support::opt::{self, Body, Generic, Modules};
use flick_backend_support::reach;
use flick_backend_support::specialize::{Definitions, growing};
use flick_ir::{
    Expr, ExprKind, FileId, Item, ItemKind, Lit, Module, Param, Projection, Span, TypeDecl,
};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use typed_arena::Arena;

use super::super::data::Data;
use super::{decode, encode, refused};
use crate::codegen::TypeDeclInfo;
use crate::codegen::around::{Around, native_types};

/// The index of the source file of code of another module, whose places are
/// lines: what every reader has in the place of that module's own files.
const ELSEWHERE: u32 = u32::MAX;

/// What is known of a module without its items.
#[derive(Serialize, Deserialize)]
struct About {
    own: bool,
    package: Option<String>,
    /// The path of its source in the Go code.
    line_path: Option<String>,
}

/// A name a module exports or defines.
#[derive(Serialize, Deserialize)]
struct Named {
    exported: bool,
    /// Whether it is a function that calls itself for ever larger types.
    grows: bool,
    /// What defines it, without the code of its functions.
    item: Option<Item>,
    /// Of a value whose code is the offer `body`.
    head: Option<Head>,
}

/// What the optimizer asks of a value beside its item.
#[derive(Clone, Serialize, Deserialize)]
struct Head {
    /// Whether its code names only what another module may.
    copied: bool,
    projection: Option<Projection>,
    /// Which parameters it takes apart, see [`Generic::cases`].
    cases: Vec<bool>,
}

type Heads = HashMap<String, Head>;

#[derive(Serialize, Deserialize)]
struct Declared {
    decl: TypeDecl,
    native_repr: bool,
}

// What a module offers its own later emissions: itself after its optimization
// and with the instances its code needs, and what the plan told to compile it.
pub(super) const OPTIMIZED: &str = "optimized";
pub(super) const SPECIALIZED: &str = "specialized";
pub(super) const FACTS: &str = "facts";

pub(super) fn offer(name: String, value: &impl Serialize) -> Offer {
    Offer {
        name,
        value: encode(value),
    }
}

/// What `module`, as the compiler gave it, offers.
pub(super) fn of_module(request: &BuildRequest, data: &Data, module: &Module) -> Vec<Offer> {
    let own = request.modules[0].role == ModuleRole::Own;
    let facts = data.facts.get(&module.name);
    let exports = facts.map_or(&[][..], |facts| &facts.exports);
    let exported = |name: &str| exports.iter().any(|e| e == name);
    // the places in a file say nothing to another one
    let mut module = module.clone();
    module.each_span_mut(&mut |span| *span = nowhere());
    let about = About {
        own,
        package: module.package.clone(),
        line_path: facts.filter(|_| own).map(|facts| facts.line_path.clone()),
    };
    let mut out = vec![offer("about".into(), &about)];
    let mut heads = Heads::new();
    for item in &module.items {
        bodies(&module, item, &exported, &mut heads, &mut out);
        if !own && !matches!(&item.kind, ItemKind::Value { name, .. } if heads.contains_key(name)) {
            code(item, &mut out);
        }
    }
    let defined: BTreeSet<String> = module.items.iter().flat_map(reach::defined).collect();
    for name in exports.iter().filter(|name| !defined.contains(*name)) {
        let named = Named {
            exported: true,
            grows: false,
            item: None,
            head: None,
        };
        out.push(offer(format!("item {name}"), &named));
    }
    let native = native_types(&module);
    out.extend(module.types.iter().map(|decl| {
        let declared = Declared {
            decl: decl.clone(),
            native_repr: native.contains(&*decl.name),
        };
        offer(format!("type {}", decl.name), &declared)
    }));
    let labels = module.records.iter();
    out.extend(labels.map(|(constructor, labels)| offer(format!("labels {constructor}"), labels)));
    items(module, &exported, &heads, &mut out);
    out
}

/// What `module`, one of the program's after its optimization, offers in the
/// place of what it did before; `lines` are the line starts of its sources.
pub(super) fn of_optimized(data: &Data, module: &Module) -> Vec<Offer> {
    let mut out = vec![offer(OPTIMIZED.into(), module)];
    for item in module.items.iter().filter(|item| has_code(item)) {
        let mut item = item.clone();
        each_span(&mut item, &mut |span| *span = on_line(data, *span));
        code(&item, &mut out);
    }
    items(module.clone(), &|_| false, &Heads::new(), &mut out);
    out
}

/// The names `module` defines, by what defines each.
fn items(module: Module, exported: &dyn Fn(&str) -> bool, heads: &Heads, out: &mut Vec<Offer>) {
    let growing = growing(&module);
    for mut item in module.items {
        outline(&mut item);
        for name in reach::defined(&item) {
            let named = Named {
                exported: exported(&name),
                grows: growing.contains(&name),
                item: Some(item.clone()),
                head: heads.get(&name).cloned(),
            };
            out.push(offer(format!("item {name}"), &named));
        }
    }
}

/// The functions and methods of `item` as the optimizer of another module
/// copies, runs or weighs them.
fn bodies(
    module: &Module,
    item: &Item,
    exported: &dyn Fn(&str) -> bool,
    heads: &mut Heads,
    out: &mut Vec<Offer>,
) {
    match &item.kind {
        ItemKind::Value { name, body, .. } => match Body::of(module, name, exported) {
            Some(found) => {
                out.push(offer(format!("body {name}"), &found));
                let head = Head {
                    copied: found.copied,
                    projection: found.generic.projection,
                    cases: found.generic.cases,
                };
                heads.insert(name.clone(), head);
            }
            // one that is only weighed
            None => out.push(offer(format!("weight {name}"), body)),
        },
        ItemKind::Instance { info, methods } => {
            let methods = methods.iter().map(|(m, _)| format!("{}#{m}", info.name));
            let supers = (info.supers.iter()).map(|(s, _)| format!("{}^{s}", info.name));
            let found = methods.chain(supers).filter_map(|name| {
                Some(offer(
                    format!("body {name}"),
                    &Body::of(module, &name, exported)?,
                ))
            });
            out.extend(found);
        }
        _ => {}
    }
}

/// The whole of `item`, if other modules may make instances of it.
fn code(item: &Item, out: &mut Vec<Offer>) {
    if has_code(item) {
        let names = reach::defined(item).into_iter();
        out.extend(names.map(|name| offer(format!("code {name}"), item)));
    }
}

/// Whether another module may need an instance of `item`.
fn has_code(item: &Item) -> bool {
    match &item.kind {
        ItemKind::Value {
            type_params, dicts, ..
        } => !type_params.is_empty() || !dicts.is_empty(),
        ItemKind::Instance { .. } => true,
        _ => false,
    }
}

/// Leaves `item` without the code of its functions, which keep their types.
pub(super) fn outline(item: &mut Item) {
    match &mut item.kind {
        ItemKind::Value { body, .. } => without_code(body),
        ItemKind::Instance { methods, .. } => {
            for (_, body) in methods {
                without_code(body);
            }
        }
        _ => {}
    }
    each_span(item, &mut |span| *span = nowhere());
}

/// Leaves what an expression is: a function with its parameters, a value that
/// is there already, or one that is computed.
fn without_code(e: &mut Expr) {
    match &mut e.kind {
        ExprKind::Abstract(_, inner) => without_code(inner),
        ExprKind::Lambda { body, .. } => body.kind = ExprKind::Lit(Lit::Unit),
        ExprKind::Global { .. }
        | ExprKind::Con(_)
        | ExprKind::Lit(_)
        | ExprKind::ServiceTag(_)
        | ExprKind::Label(_) => {}
        _ => {
            let unit = Expr::new(ExprKind::Lit(Lit::Unit), nowhere());
            e.kind = ExprKind::Block(vec![], Box::new(unit));
        }
    }
}

fn nowhere() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn each_span(item: &mut Item, f: &mut dyn FnMut(&mut Span)) {
    f(&mut item.span);
    item.each_body_mut(&mut |body| body.each_span_mut(f));
}

/// The line of `span`, as a place any module may have.
fn on_line(data: &Data, span: Span) -> Span {
    let line = (data.lines.get(span.file.index() as usize)).map_or(0, |starts| {
        starts.partition_point(|&start| start <= span.start)
    });
    let line = u32::try_from(line).expect("fewer than 2^32 lines");
    Span::new(FileId::new(ELSEWHERE), line, line)
}

/// Gives the code of other modules in `module` a source of its own, of index
/// `file`; the line starts of that one.
pub(super) fn source_of_lines(module: &mut Module, file: usize) -> Vec<u32> {
    let file = FileId::new(u32::try_from(file).expect("fewer than 2^32 files"));
    let mut last = 0;
    module.each_span_mut(&mut |span| {
        if span.file.index() == ELSEWHERE {
            last = last.max(span.start);
            *span = Span::new(file, span.start, span.end);
        }
    });
    (1..=last).collect()
}

/// Where the offers that were read live.
#[derive(Default)]
pub(super) struct Kept {
    abouts: Arena<About>,
    items: Arena<Named>,
    codes: Arena<Item>,
    bodies: Arena<Body>,
    weights: Arena<Expr>,
    types: Arena<Declared>,
    labels: Arena<Vec<String>>,
}

/// The offers of one kind that were asked for already, by input.
struct Memo<'a, V> {
    known: RefCell<HashMap<String, Option<&'a V>>>,
    kept: &'a Arena<V>,
}

impl<'a, V> Memo<'a, V> {
    fn new(kept: &'a Arena<V>) -> Self {
        Self {
            known: RefCell::default(),
            kept,
        }
    }
}

/// The program as the emission of the module `current` sees it.
pub(super) struct Offered<'a> {
    current: &'a str,
    /// That module, when its code is asked of it and not of its offers, which
    /// have no places, and the names it shows the others.
    itself: Option<(&'a Module, &'a [String])>,
    inputs: RefCell<&'a mut dyn Inputs>,
    /// Whether it gives the code of generic functions, not only their types.
    with_code: bool,
    abouts: Memo<'a, About>,
    items: Memo<'a, Named>,
    codes: Memo<'a, Item>,
    bodies: Memo<'a, Body>,
    weights: Memo<'a, Expr>,
    types: Memo<'a, Declared>,
    labels: Memo<'a, Vec<String>>,
}

impl<'a> Offered<'a> {
    pub(super) fn new(
        current: &'a str,
        with_code: bool,
        inputs: &'a mut dyn Inputs,
        kept: &'a Kept,
    ) -> Self {
        Self {
            current,
            itself: None,
            inputs: RefCell::new(inputs),
            with_code,
            abouts: Memo::new(&kept.abouts),
            items: Memo::new(&kept.items),
            codes: Memo::new(&kept.codes),
            bodies: Memo::new(&kept.bodies),
            weights: Memo::new(&kept.weights),
            types: Memo::new(&kept.types),
            labels: Memo::new(&kept.labels),
        }
    }

    /// For the optimization of `module`, the current one.
    pub(super) fn of(self, module: &'a Module, shown: &'a [String]) -> Self {
        Self {
            itself: Some((module, shown)),
            ..self
        }
    }

    fn ask<V: DeserializeOwned>(
        &self,
        memo: &Memo<'a, V>,
        module: &str,
        name: &str,
    ) -> Option<&'a V> {
        let input = offer_input(module, name);
        if let Some(known) = memo.known.borrow().get(&input) {
            return *known;
        }
        let bytes = self.inputs.borrow_mut().read(&input).ok();
        // a broken one would be of this backend: the host keeps them by digest
        let value = bytes.map(|bytes| decode(&bytes).expect("an offer of this backend"));
        let value = value.map(|value| &*memo.kept.alloc(value));
        memo.known.borrow_mut().insert(input, value);
        value
    }

    fn about(&self, module: &str) -> Option<&'a About> {
        self.ask(&self.abouts, module, "about")
    }

    fn named(&self, module: &str, name: &str) -> Option<&'a Named> {
        self.ask(&self.items, module, &format!("item {name}"))
    }

    fn generic(&self, module: &str, name: &str) -> Option<&'a Body> {
        self.ask(&self.bodies, module, &format!("body {name}"))
    }

    /// The whole of `named`, which is `name` of `module` and has code.
    fn code(&self, module: &str, name: &str, named: &Named) -> Option<&'a Item> {
        if named.head.is_none() {
            return self.ask(&self.codes, module, &format!("code {name}"));
        }
        let key = offer_input(module, name);
        if let Some(known) = self.codes.known.borrow().get(&key) {
            return *known;
        }
        let mut item = named.item.clone()?;
        if let ItemKind::Value { body, .. } = &mut item.kind {
            body.clone_from(&self.generic(module, name)?.generic.body);
        }
        let item = Some(&*self.codes.kept.alloc(item));
        self.codes.known.borrow_mut().insert(key, item);
        item
    }

    /// The path of the source of `module` in the Go code, if it is one of the
    /// program's.
    pub(super) fn line_path(&self, module: &str) -> Option<&'a str> {
        self.about(module)?.line_path.as_deref()
    }
}

/// What the module `module` offered its own later emissions as `name`.
pub(super) fn earlier<T: DeserializeOwned>(
    inputs: &mut dyn Inputs,
    module: &str,
    name: &str,
) -> Result<T, Vec<Diagnostic>> {
    let bytes = (inputs.read(&offer_input(module, name)))
        .map_err(|_| refused(format!("`{module}` was not emitted in this order")))?;
    decode(&bytes)
}

impl Definitions for Offered<'_> {
    fn item(&self, module: &str, name: &str) -> Option<&Item> {
        let named = self.named(module, name)?;
        let item = named.item.as_ref()?;
        if self.with_code && has_code(item) {
            return self.code(module, name, named);
        }
        Some(item)
    }

    fn type_decl(&self, module: &str, name: &str) -> Option<&TypeDecl> {
        Some(self.type_info(module, name)?.decl)
    }

    fn grows(&self, module: &str, name: &str) -> bool {
        self.named(module, name).is_some_and(|named| named.grows)
    }
}

impl Around for Offered<'_> {
    fn is_own(&self, module: &str) -> bool {
        self.about(module).is_some_and(|about| about.own)
    }

    fn type_info(&self, module: &str, name: &str) -> Option<TypeDeclInfo<'_>> {
        let declared = self.ask(&self.types, module, &format!("type {name}"))?;
        let about = self.about(module)?;
        Some(TypeDeclInfo {
            decl: &declared.decl,
            own: about.own,
            package: about.package.as_deref(),
            native_repr: declared.native_repr,
        })
    }

    fn record_labels(&self, module: &str, name: &str) -> Option<&[String]> {
        (self.ask(&self.labels, module, &format!("labels {name}"))).map(Vec::as_slice)
    }

    fn function(&self, module: &str, name: &str) -> Option<(&[Param], &Expr)> {
        let body = match self.generic(module, name) {
            Some(body) => &body.generic.body,
            None => self.ask(&self.weights, module, &format!("weight {name}"))?,
        };
        match &body.kind {
            ExprKind::Lambda { params, body } => Some((params, body)),
            _ => None,
        }
    }
}

impl InstanceLookup for Offered<'_> {
    fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary> {
        summary_of(self.named(module, name)?.item.as_ref()?)
    }

    fn is_value_reachable(&self, module: &str, name: &str) -> bool {
        module == self.current || self.named(module, name).is_some_and(|named| named.exported)
    }
}

impl Modules for Offered<'_> {
    fn body(&self, owner: &str, name: &str, copied: bool) -> Option<Generic> {
        if let Some((module, shown)) = self.itself.filter(|_| owner == self.current) {
            return opt::names_only(module, name, &|n| !copied || shown.iter().any(|s| s == n));
        }
        self.generic(owner, name)?.given(copied)
    }

    fn head(&self, owner: &str, name: &str, copied: bool) -> Option<Generic> {
        if name.contains(['#', '^']) || owner == self.current {
            return self.body(owner, name, copied);
        }
        let named = self.named(owner, name)?;
        let head = (named.head.as_ref()).filter(|head| head.copied || !copied)?;
        let ItemKind::Value {
            type_params,
            dicts,
            dict_constraints,
            inline,
            optimize,
            body,
            ..
        } = &named.item.as_ref()?.kind
        else {
            return None;
        };
        Some(Generic {
            type_params: type_params.clone(),
            dicts: dicts.clone(),
            dict_constraints: dict_constraints.clone(),
            body: body.clone(),
            projection: head.projection.clone(),
            cases: head.cases.clone(),
            inline: *inline,
            optimize: *optimize,
            // a build for Go refuses a program with the mark
            no_alloc: None,
        })
    }

    fn arity(&self, owner: &str, name: &str) -> Option<usize> {
        let item = self.named(owner, name)?.item.as_ref()?;
        opt::arity(item).map(|(_, arity)| arity)
    }

    fn builtin(&self, owner: &str) -> bool {
        self.about(owner).is_some_and(|about| !about.own)
    }
}
