//! What a build adds to a module's interface: the data and dictionary ABI
//! of the compiled code, summaries of its values and the fingerprints of
//! the interfaces it was built against.

use std::collections::BTreeMap;

#[cfg(not(target_arch = "wasm32"))]
use flick_backend_support::ownership::ModuleOwnershipPlan;

use crate::codegen::{instance_export, qualified_id, tag};
#[cfg(not(target_arch = "wasm32"))]
use crate::iface::fingerprint;
use crate::iface::{Abi, ConstructorAbi, Data, Dictionary, Interface, Namespace, Summary, Target};
use crate::ir::{BinOp, Expr, ExprKind, Item, ItemKind, Module, Stage, Stmt};
use crate::numeric::{Arith, Num};
use crate::types::Rep;

/// The interface with its ABI and dependency fingerprints. When `imports`
/// is nonempty, `interface_of` must return the finalized published interfaces.
pub fn interface(
    module: &Module,
    interface: &Interface,
    package: Option<&str>,
    imports: &[String],
    interface_of: &dyn Fn(&str) -> Option<Interface>,
) -> Result<Interface, String> {
    #[cfg_attr(target_arch = "wasm32", allow(unused_mut))]
    let mut out = interface_without_dependencies(module, interface, package, interface_of);
    #[cfg(not(target_arch = "wasm32"))]
    for name in imports {
        if let Some(dependency) = interface_of(name) {
            out.dependencies
                .insert(name.clone(), fingerprint(&dependency)?);
        }
    }
    #[cfg(target_arch = "wasm32")]
    let _ = imports;
    Ok(out)
}

/// The interface with its ABI and empty `dependencies`: callers that compute
/// fingerprints in a second pass (or omit them without `native-project`) avoid
/// pulling interface serialization into the browser compiler.
pub(super) fn interface_without_dependencies(
    module: &Module,
    interface: &Interface,
    package: Option<&str>,
    interface_of: &dyn Fn(&str) -> Option<Interface>,
) -> Interface {
    let mut out = interface.clone();
    out.abi = Some(Abi {
        data: data(module, package),
        dictionaries: dictionaries(module),
        values: summaries(module, interface, interface_of),
    });
    // only the js target compiles a library's modules
    out.targets = vec![Target::Js];
    out.dependencies = BTreeMap::new();
    out
}

fn data(module: &Module, package: Option<&str>) -> Vec<Data> {
    let mut out: Vec<Data> = Vec::new();
    for item in &module.items {
        let ItemKind::Constructor(c) = &item.kind else {
            continue;
        };
        let constructor = ConstructorAbi {
            name: c.name.clone(),
            id: qualified_id(c, package),
            tag: (c.rep == Rep::Tagged).then(|| tag(c, package)),
            arity: c.arity,
            dicts: c.dicts,
            literal: match &c.rep {
                Rep::Literal(l) => Some(l.clone()),
                _ => None,
            },
        };
        match out.iter_mut().find(|d| d.ty == c.ty) {
            Some(d) => d.constructors.push(constructor),
            None => out.push(Data {
                ty: c.ty.clone(),
                constructors: vec![constructor],
            }),
        }
    }
    out
}

fn dictionaries(module: &Module) -> Vec<Dictionary> {
    module
        .items
        .iter()
        .filter_map(|item| {
            let ItemKind::Instance { info, methods } = &item.kind else {
                return None;
            };
            let methods = match &info.derived {
                Some(_) => vec![derived_method(&info.class.1).to_owned()],
                None => methods.iter().map(|(name, _)| name.clone()).collect(),
            };
            Some(Dictionary {
                instance: info.name.clone(),
                export: instance_export(&info.name),
                context: info.context.len(),
                methods,
                supers: info.supers.iter().map(|(class, _)| class.clone()).collect(),
            })
        })
        .collect()
}

/// The one method of a class `deriving` covers.
fn derived_method(class: &str) -> &'static str {
    match class {
        "Eq" => "eq",
        "Ord" => "compare",
        "Hash" => "hash",
        _ => "show",
    }
}

fn memory_contracts(body: &Expr) -> Vec<flick_ir::MemoryEvidence> {
    fn walk(body: &Expr, out: &mut Vec<flick_ir::MemoryEvidence>) {
        if let ExprKind::Storage(storage) = &body.kind
            && let Some(evidence) = &storage.evidence
        {
            out.push((**evidence).clone());
        }
        body.each_child(&mut |child| walk(child, out));
    }
    let mut out = vec![];
    walk(body, &mut out);
    out
}

/// Public wrappers often delegate to a private primitive. Retain the
/// obligations of those helpers and of imported values in the summary.
/// A fixed point handles mutual recursion without unfolding a call graph.
fn propagate_memory(
    here: &str,
    all: &mut [(Summary, Option<&Expr>)],
    imported: &[(String, Vec<Summary>)],
) {
    fn references<'a>(expr: &'a Expr, out: &mut Vec<(&'a str, &'a str)>) {
        if let ExprKind::Global { module, name, .. } = &expr.kind {
            out.push((module, name));
        }
        expr.each_child(&mut |child| references(child, out));
    }
    if all.iter().all(|(value, _)| value.memory.is_empty())
        && imported
            .iter()
            .all(|(_, values)| values.iter().all(|v| v.memory.is_empty()))
    {
        return;
    }
    let edges: Vec<_> = all
        .iter()
        .map(|(_, body)| {
            let mut refs = vec![];
            if let Some(expr) = body {
                references(expr, &mut refs);
            }
            refs
        })
        .collect();
    loop {
        let mut changed = false;
        for (i, refs) in edges.iter().enumerate() {
            for &(module, name) in refs {
                let source = if module == here {
                    all.iter().map(|(value, _)| value).find(|v| v.name == name)
                } else {
                    imported
                        .iter()
                        .find(|(m, _)| m == module)
                        .and_then(|(_, values)| values.iter().find(|v| v.name == name))
                };
                if let Some(source) = source {
                    let extra: Vec<_> = source
                        .memory
                        .iter()
                        .filter(|request| !all[i].0.memory.contains(request))
                        .cloned()
                        .collect();
                    changed |= !extra.is_empty();
                    all[i].0.memory.extend(extra);
                }
            }
        }
        if !changed {
            break;
        }
    }
}

/// The values and foreign values of `module`, each partial until shown
/// total, with the body a value runs once given its parameters.
fn local_summaries(module: &Module) -> Vec<(Summary, Option<&Expr>)> {
    let mut all: Vec<(Summary, Option<&Expr>)> = Vec::new();
    for item in &module.items {
        match &item.kind {
            ItemKind::Value {
                name,
                dicts,
                inline,
                optimize,
                body,
                ..
            } => {
                let (stages, body) = match &body.kind {
                    ExprKind::Lambda { params, body } => (
                        params
                            .iter()
                            .map(|p| if p.stage == Stage::Pure { '.' } else { '!' })
                            .collect(),
                        &**body,
                    ),
                    _ => (String::new(), body),
                };
                let summary = Summary {
                    name: name.clone(),
                    memory: memory_contracts(body),
                    #[cfg(not(target_arch = "wasm32"))]
                    ownership: None,
                    stages,
                    dicts: dicts.len(),
                    partial: true,
                    inline: *inline,
                    optimize: *optimize,
                };
                all.push((summary, Some(body)));
            }
            ItemKind::Foreign(f) => {
                let summary = Summary {
                    name: f.name.clone(),
                    memory: vec![],
                    #[cfg(not(target_arch = "wasm32"))]
                    ownership: None,
                    stages: f
                        .stages
                        .iter()
                        .map(|&r| if r { '!' } else { '.' })
                        .collect(),
                    dicts: f.dicts,
                    // foreign code is not ours to judge
                    partial: true,
                    inline: None,
                    optimize: None,
                };
                all.push((summary, None));
            }
            _ => {}
        }
    }
    all
}

/// Summaries of the exported values. `partial` is the least fixpoint over
/// the module: a value is total once its body calls only what is known to
/// be total, so a recursive value stays partial.
fn summaries(
    module: &Module,
    interface: &Interface,
    interface_of: &dyn Fn(&str) -> Option<Interface>,
) -> Vec<Summary> {
    let exported = |name: &str| {
        interface
            .find(Namespace::Value, name)
            .is_some_and(|e| e.entity.module == module.name)
    };
    let mut all = local_summaries(module);
    // a list, searched: a map of this type would bring its own sort and
    // tree code into the wasm compiler for a handful of modules
    let mut imported: Vec<(String, Vec<Summary>)> = Vec::new();
    for m in module.items.iter().flat_map(|item| globals(item)) {
        if m != module.name
            && !imported.iter().any(|(n, _)| n == m)
            && let Some(values) = interface_of(m).and_then(|i| i.abi).map(|a| a.values)
        {
            imported.push((m.to_owned(), values));
        }
    }
    propagate_memory(&module.name, &mut all, &imported);
    #[cfg(not(target_arch = "wasm32"))]
    {
        let ownership_plan = ModuleOwnershipPlan::for_module(module, &|m, name| {
            imported
                .iter()
                .find(|(n, _)| n == m)
                .and_then(|(_, values)| values.iter().find(|v| v.name == name))
                .and_then(|v| v.ownership.clone())
        });
        for (summary, _) in &mut all {
            summary.ownership = ownership_plan.summaries.get(&summary.name).cloned();
        }
    }
    loop {
        let mut changed = false;
        for i in 0..all.len() {
            let Some(body) = all[i].1 else {
                continue;
            };
            if !all[i].0.partial {
                continue;
            }
            let total = {
                let find = |m: &str, name: &str| -> Option<&Summary> {
                    if m == module.name {
                        all.iter().map(|(s, _)| s).find(|s| s.name == name)
                    } else {
                        (imported.iter().find(|(n, _)| n == m))?
                            .1
                            .iter()
                            .find(|s| s.name == name)
                    }
                };
                let known = |m: &str, name: &str| -> Option<(usize, bool)> {
                    let summary = find(m, name)?;
                    if summary.stages.contains('!') {
                        return None;
                    }
                    let (params, partial) = (summary.stages.len(), summary.partial);
                    // `let f = g a` is `g` with one argument given, however it is written
                    let (mut at, mut given) = ((m, name), 0);
                    for _ in 0..8 {
                        let local = at.0 == module.name;
                        let Some((head, args)) = (all.iter())
                            .find(|(s, _)| {
                                local && s.name == at.1 && s.stages.is_empty() && !s.partial
                            })
                            .and_then(|(_, body)| alias(body.as_deref()?))
                        else {
                            break;
                        };
                        let target = find(head.0, head.1)?;
                        if target.stages.contains('!') {
                            break;
                        }
                        (at, given) = (head, given + args);
                        if target.stages.len() > given && !target.stages.is_empty() {
                            return Some((target.stages.len() - given, target.partial));
                        }
                    }
                    Some((params, partial))
                };
                !Totality { known: &known }.partial(body)
            };
            if total {
                all[i].0.partial = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    all.into_iter()
        .map(|(s, _)| s)
        .filter(|s| exported(&s.name))
        .collect()
}

/// The top-level value a value applies to `n` arguments and nothing else,
/// as `let f = g` (`n` = 0) or `let f = g a` (`n` = 1): its module and name.
fn alias(body: &Expr) -> Option<((&str, &str), usize)> {
    let (mut head, mut args) = (body, 0);
    while let ExprKind::App { func, .. } = &head.kind {
        head = func;
        args += 1;
    }
    match &head.kind {
        ExprKind::Global { module, name, .. } => Some(((module, name), args)),
        _ => None,
    }
}

/// The modules of the top-level values `item` refers to.
fn globals(item: &Item) -> Vec<&str> {
    fn walk<'a>(e: &'a Expr, out: &mut Vec<&'a str>) {
        if let ExprKind::Global { module, .. } = &e.kind {
            out.push(module);
        }
        e.each_child(&mut |c| walk(c, out));
    }
    let mut out = Vec::new();
    if let ItemKind::Value { body, .. } = &item.kind {
        walk(body, &mut out);
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Of a pure top-level value by module and name: how many parameters it
/// has, and whether applying it to all of them may throw or not end.
type Known<'a> = &'a dyn Fn(&str, &str) -> Option<(usize, bool)>;

struct Totality<'a> {
    known: Known<'a>,
}

impl Totality<'_> {
    /// Whether evaluating `e` may throw or not end. Calls of top-level
    /// values known to be total, building values, and partial applications
    /// of known functions are total; every other call, BigInt-capable
    /// division and every runtime construct count as partial.
    fn partial(&self, e: &Expr) -> bool {
        let partial = |e: &Expr| self.partial(e);
        match &e.kind {
            ExprKind::Lit(_)
            | ExprKind::Local(_)
            | ExprKind::Var(_)
            | ExprKind::Global { .. }
            | ExprKind::Con(_)
            | ExprKind::Label(_)
            | ExprKind::ServiceTag(_)
            | ExprKind::Method { .. }
            | ExprKind::Perform { .. }
            | ExprKind::Lambda { .. }
            | ExprKind::Task(_)
            | ExprKind::Lift(..)
            | ExprKind::Abstract(..)
            // a sequence runs its clauses when it is iterated
            | ExprKind::Generate {
                strict: false,
                limit: None,
                ..
            } => false,
            ExprKind::App {
                func, arg, stage, ..
            } => *stage != Stage::Pure || !self.total_call(e) || partial(func) || partial(arg),
            ExprKind::Binary(op, l, r) => {
                *op == BinOp::Arith(Arith::Pow, Num::BigInt) || partial(l) || partial(r)
            }
            ExprKind::Field(e, _) | ExprKind::Not(e) | ExprKind::Neg(_, e) | ExprKind::Ignore(e) => {
                partial(e)
            }
            ExprKind::Tuple(items) | ExprKind::List(items) => items.iter().any(partial),
            ExprKind::Record(fields) | ExprKind::Dictionary(fields) => {
                fields.iter().any(|(_, v)| partial(v))
            }
            ExprKind::Update(r, fields) => partial(r) || fields.iter().any(|(_, v)| partial(v)),
            ExprKind::RecordOverlay(left, right) => partial(left) || partial(right),
            ExprKind::If(c, t, f) => partial(c) || partial(t) || partial(f),
            ExprKind::Match(s, arms) => {
                partial(s)
                    || arms
                        .iter()
                        .any(|a| partial(&a.body) || a.guard.as_ref().is_some_and(partial))
            }
            ExprKind::Block(stmts, result) => {
                partial(result)
                    || stmts.iter().any(|s| match s {
                        Stmt::Let { value: v, .. }
                        | Stmt::Var { value: v, .. }
                        | Stmt::Assign(_, v)
                        | Stmt::Expr(v)
                        | Stmt::Fun { value: v, .. } => partial(v),
                    })
            }
            ExprKind::Dicts(..)
            | ExprKind::ReadOwnerEvidence
            | ExprKind::WithOwnerEvidence(..)
            | ExprKind::Await(_)
            | ExprKind::Within(..)
            | ExprKind::Handle(_)
            | ExprKind::Generate { .. }
            | ExprKind::Unwrap(_)
            | ExprKind::ControlLoop { .. } | ExprKind::LoopExit { .. } | ExprKind::Loop { .. }
            | ExprKind::Each { .. }
            | ExprKind::Storage(_)
            | ExprKind::Yield(_) => true,
        }
    }

    /// Whether the call `e` itself (its arguments aside) is total: a
    /// constructor applied to fields, or a known top-level value applied
    /// to at most its parameters, all of them only when it is total.
    fn total_call(&self, e: &Expr) -> bool {
        let mut head = e;
        let mut args = 0;
        while let ExprKind::App { func, .. } = &head.kind {
            head = func;
            args += 1;
        }
        if let ExprKind::Dicts(inner, _) = &head.kind {
            head = inner;
        }
        match &head.kind {
            ExprKind::Con(_) => true,
            ExprKind::Global { module, name, .. } => match (self.known)(module, name) {
                Some((params, partial)) => args < params || (args == params && !partial),
                None => false,
            },
            _ => false,
        }
    }
}
