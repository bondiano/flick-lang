//! Top-level definitions, emitted in an order where each value is defined
//! before the code that runs at load time uses it.

use std::collections::{BTreeSet, HashMap};
use std::mem;

use flick_ir::{Constructor, Dict, Rep};
#[cfg(feature = "release-opt")]
use flick_ir::{Lit, Pat};
use flick_pretty::{Document, docvec};

use super::doc::{After, Before, Head, Js, Stmt, call, lines, object};
#[cfg(feature = "release-opt")]
use super::layout;
use super::{Callee, Gen, Target, names};
use crate::codegen::order::post_order;
use crate::ir::{Expr, ExprKind, Item, ItemKind};

impl<'d> Gen<'_, 'd> {
    /// The code of each item, in order.
    pub(super) fn items(&mut self, items: &[Item]) -> Vec<Document<'d>> {
        let a = self.a;
        let order = self.order(items);
        let mut out = Vec::new();
        let mut grouped = vec![false; self.groups.len()];
        for i in order {
            let item = &items[i];
            // a group runs its members: it is defined before the first of them
            if let Some(g) = self.groups.iter().position(|g| g.items.contains(&i))
                && !mem::replace(&mut grouped[g], true)
            {
                let group_doc = self.group(g, items).doc;
                for stmt in self.pending_op_defs.drain(..) {
                    out.push(stmt.doc);
                }
                out.push(group_doc);
            }
            let mark = mark!(self, item.span);
            self.optimize = item.optimize_mode();
            let code = self.item(item);
            self.optimize = None;
            for stmt in self.pending_op_defs.drain(..) {
                out.push(stmt.doc);
            }
            if !code.is_empty() {
                let code = lines(a, code.iter().map(|s| s.doc));
                out.push(docvec![a, mark.unwrap_or_else(|| a.empty()), code]);
            }
            self.emitted_items.extend(defined(item));
        }
        out
    }

    #[allow(clippy::too_many_lines)]
    fn item(&mut self, item: &Item) -> Vec<Stmt<'d>> {
        match &item.kind {
            #[cfg(feature = "release-opt")]
            ItemKind::Value {
                name,
                type_params,
                dicts,
                body:
                    Expr {
                        kind: ExprKind::Lambda { params, body },
                        ..
                    },
                ..
            } if self
                .workers
                .get(name)
                .is_some_and(|&(d, p, _)| d == dicts.len() && p == params.len()) =>
            {
                let target = Target {
                    callee: Callee::Global(format!("{}.{name}", self.module)),
                    dicts: dicts.clone(),
                };
                let mark = self.givens.len();
                let dict_heads: Vec<String> = dicts
                    .iter()
                    .map(|g| {
                        let p = format!("$d{}", self.givens.len());
                        self.givens.push((g.clone(), p.clone()));
                        p
                    })
                    .collect();
                self.layout = self.layouts.get(name).and_then(|&i| {
                    let var = type_params.get(i)?;
                    layout::one_type(self.module, name, i, var, body).then(|| var.clone())
                });
                let (mut stmts, worker) = self
                    .block(|g| g.lambda_with_dicts(&dict_heads, params, body, Some(target), true));
                self.layout = None;
                self.givens.truncate(mark);
                let id = names::ident(name);
                let total = dicts.len() + params.len();
                let worker_id = format!("{id}${total}");
                match self.options.worker(self.module, name) {
                    Some(w) if w.dicts == dicts.len() && w.arity == params.len() => {
                        stmts.push(self.export(&worker_id, worker));
                    }
                    Some(w) => {
                        stmts.push(self.constant(&worker_id, worker));
                        stmts.push(self.applying_worker(&id, w.dicts, w.arity));
                    }
                    None => stmts.push(self.constant(&worker_id, worker)),
                }
                if self
                    .workers
                    .get(name)
                    .is_some_and(|&(_, _, curried)| curried)
                {
                    let curried = self.curried(&worker_id, dicts.len(), params.len(), |i| {
                        matches!(params[i].pat, Pat::Lit(Lit::Unit))
                    });
                    stmts.push(self.export(&id, curried));
                }
                stmts
            }
            ItemKind::Value {
                name, dicts, body, ..
            } => {
                let value = if let Some(stub) = self.adapter_value_stub(name, dicts, body) {
                    stub
                } else {
                    let target = Target {
                        callee: Callee::Global(format!("{}.{name}", self.module)),
                        dicts: dicts.clone(),
                    };
                    let (stmts, value) = self.block(|g| g.function(dicts, body, Some(target)));
                    self.labelled(name, self.scoped(&stmts, value))
                };
                let id = names::ident(name);
                // the source map names `id` by `name` where it is defined
                let mark = mark!(self, item.span);
                #[cfg(feature = "source-maps")]
                self.names.insert(self.spans.len() - 1, name.clone());
                let code = if name.starts_with("$c_") {
                    self.constant(&id, self.pure(value))
                } else {
                    self.export_marked(&id, mark, value)
                };
                #[cfg(feature = "release-opt")]
                match self.options.worker(self.module, name) {
                    Some(w) => vec![code, self.applying_worker(&id, w.dicts, w.arity)],
                    None => vec![code],
                }
                #[cfg(not(feature = "release-opt"))]
                vec![code]
            }
            ItemKind::Destructure { pattern, body, .. } => {
                let (stmts, value) = self.block(|g| g.expr(body));
                let value = self.scoped(&stmts, value);
                let t = self.temp();
                let mut out = vec![self.constant(&t, value)];
                let (binds, ()) = self.block(|g| g.destructure(pattern, &t));
                #[cfg(feature = "component")]
                if let Some(target) = self.export_target() {
                    out.extend(binds);
                    let mut bound = Vec::new();
                    pattern.binders(&mut bound);
                    for name in bound {
                        let id = names::ident(name);
                        out.push(self.line(&format!("{target}.{id} = {id};")));
                    }
                    return out;
                }
                out.extend(binds.into_iter().map(|b| Stmt {
                    doc: docvec![self.a, "export ", b.doc],
                    ..b
                }));
                out
            }
            ItemKind::Foreign(f) => self.foreign(f),
            ItemKind::Constructor(c) => vec![self.constructor_item(c)],
            ItemKind::Service { name, key } => vec![self.service_item(name, key)],
            ItemKind::Instance { info, methods } => self.instance(info, methods),
        }
    }

    fn service_item(&mut self, name: &str, key: &str) -> Stmt<'d> {
        let a = self.a;
        let service = self.rt("service");
        // a tag is a value of its key alone, so a bundle drops one nothing uses
        let value = self.pure(call(a, service, &[self.string(key)]));
        #[cfg(feature = "component")]
        {
            let svc = names::service(name);
            let stmt = Stmt::new(
                docvec![
                    a,
                    "const ",
                    a.alloc_str(&svc),
                    " = ",
                    value.at(a, Before::Assign, After::Semicolon),
                    ";"
                ],
                value.flags,
            );
            self.export_stmt(&svc, stmt)
        }
        #[cfg(not(feature = "component"))]
        {
            let doc = docvec![
                a,
                "export const ",
                names::service(name),
                " = ",
                value.at(a, Before::Assign, After::Semicolon),
                ";"
            ];
            Stmt::new(doc, value.flags)
        }
    }

    /// The exported worker `id$n` that applies the curried `id`: the value
    /// was optimized into another shape than importers expect.
    #[cfg(feature = "release-opt")]
    fn applying_worker(&self, id: &str, dicts: usize, arity: usize) -> Stmt<'d> {
        let dict_heads: Vec<String> = (0..dicts).map(|i| format!("$d{i}")).collect();
        let arg_heads: Vec<String> = (0..arity).map(|i| format!("$a{i}")).collect();
        let mut applied = self.leaf(id);
        if !dict_heads.is_empty() {
            let d_args: Vec<Js<'d>> = dict_heads.iter().map(|h| self.leaf(h)).collect();
            applied = call(self.a, applied, &d_args);
        }
        applied = arg_heads
            .iter()
            .fold(applied, |f, head| call(self.a, f, &[self.leaf(head)]));
        let all_heads: Vec<&str> = dict_heads
            .iter()
            .chain(arg_heads.iter())
            .map(String::as_str)
            .collect();
        let worker = self.lambda_of(&all_heads.join(", "), applied);
        self.export(&format!("{id}${}", dicts + arity), worker)
    }

    /// The curried form of the worker `worker` of `dicts` dictionaries and
    /// `arity` value parameters.
    #[cfg(feature = "release-opt")]
    pub(super) fn curried(
        &self,
        worker: &str,
        dicts: usize,
        arity: usize,
        unit: impl Fn(usize) -> bool,
    ) -> Js<'d> {
        let dict_heads: Vec<String> = (0..dicts).map(|i| format!("$d{i}")).collect();
        let arg_heads: Vec<String> = (0..arity).map(|i| format!("$a{i}")).collect();
        let args: Vec<Js<'d>> = dict_heads
            .iter()
            .map(|h| self.leaf(h))
            .chain(
                arg_heads
                    .iter()
                    .enumerate()
                    .map(|(i, h)| self.leaf(if unit(i) { "undefined" } else { h })),
            )
            .collect();
        let mut curried = call(self.a, self.leaf(worker), &args);
        for (i, head) in arg_heads.iter().enumerate().rev() {
            curried = self.lambda_of(if unit(i) { "" } else { head }, curried);
        }
        if !dict_heads.is_empty() {
            curried = self.lambda_of(&dict_heads.join(", "), curried);
        }
        curried
    }

    /// `value` after the statements it needs, run in a scope of their own:
    /// the locals of two top-level values may share a name.
    pub(super) fn scoped(&self, stmts: &[Stmt<'d>], value: Js<'d>) -> Js<'d> {
        if stmts.is_empty() {
            return value;
        }
        let a = self.a;
        let run = self.lambda_of("", self.arrow_body(stmts, value));
        let doc = docvec![
            a,
            "(",
            run.at(a, Before::Delimiter, After::Delimiter),
            ")()"
        ];
        Js::code(doc, run.after_paren(), &[run]).call()
    }

    fn constructor_item(&mut self, c: &Constructor) -> Stmt<'d> {
        let a = self.a;
        let name = names::ident(&c.name);
        if names::native(self.options.lang, c).is_some() {
            let native = self.constructor(c);
            return self.export(&name, native);
        }
        if let Rep::Literal(literal) = &c.rep {
            return self.export(&name, self.leaf(&names::enum_literal(literal)));
        }
        if c.rep != Rep::Tagged {
            // `unboxed` and `untagged`: a value is its one field
            let identity = self.lambda_of("_0", self.leaf("_0"));
            return self.export(&name, identity);
        }
        let package = self.options.package(&c.module);
        let tag = self.string(&names::tag(c, package));
        let fields: Vec<String> = (0..c.arity).map(|i| format!("_{i}")).collect();
        let mut entries = vec![docvec![a, "_tag: ", tag.doc]];
        entries.extend(fields.iter().map(|f| a.text(a.alloc_str(f))));
        let dicts: Vec<String> = (0..c.dicts).map(|i| format!("$d{i}")).collect();
        entries.extend(
            dicts
                .iter()
                .enumerate()
                .map(|(i, d)| docvec![a, "$", i, ": ", a.alloc_str(d)]),
        );
        let object = object(a, &entries, &[]);
        let mut value = if !dicts.is_empty() {
            let gadt = self.rt("gadt");
            call(a, gadt, &[object])
        } else if fields.is_empty() {
            object
        } else {
            // an object, not a block, as the body of the arrows
            let doc = docvec![a, "(", object.doc, ")"];
            Js::code(doc, Head::Paren, &[object])
        };
        for field in fields.iter().rev() {
            value = self.lambda_of(field, value);
        }
        if !dicts.is_empty() {
            value = self.lambda_of(&dicts.join(", "), value);
        }
        self.export(&name, value)
    }

    /// Items in an order where everything an item uses is defined first.
    fn order(&self, items: &[Item]) -> Vec<usize> {
        let mut by_name: HashMap<String, usize> = HashMap::new();
        for (i, item) in items.iter().enumerate() {
            for name in defined(item) {
                by_name.insert(name, i);
            }
        }
        let mut uses = |i: usize| {
            let mut names = BTreeSet::new();
            item_uses(&items[i], self.module, &mut names);
            (names.iter())
                .filter_map(|n| by_name.get(n).copied())
                .collect()
        };
        post_order(items.len(), 0..items.len(), &mut uses)
    }
}

/// The JS names an item defines.
pub(super) fn defined(item: &Item) -> Vec<String> {
    match &item.kind {
        ItemKind::Value { name, .. } => vec![names::ident(name)],
        ItemKind::Destructure { pattern, .. } => {
            let mut out = Vec::new();
            pattern.binders(&mut out);
            out.into_iter().map(names::ident).collect()
        }
        ItemKind::Foreign(f) => vec![names::ident(&f.name)],
        ItemKind::Constructor(c) => vec![names::ident(&c.name)],
        ItemKind::Service { name, .. } => vec![names::service(name)],
        ItemKind::Instance { info, .. } => vec![names::instance(&info.name)],
    }
}

fn item_uses(item: &Item, module: &str, out: &mut BTreeSet<String>) {
    // the mapping of `catch` is read when a call throws, after the module
    // has started, so it does not order the foreign function after it
    if !matches!(item.kind, ItemKind::Foreign(_)) {
        item.each_body(&mut |e| expr_uses(e, module, out));
    }
    if let ItemKind::Instance { info, .. } = &item.kind {
        let derived = info.derived.iter().flat_map(|(fields, _)| fields);
        let extra = info.defaults.iter().flat_map(|(_, _, extra)| extra);
        for d in (info.supers.iter().map(|(_, d)| d))
            .chain(derived)
            .chain(extra)
        {
            dict_uses(d, module, out);
        }
    }
}

fn dict_uses(d: &Dict, module: &str, out: &mut BTreeSet<String>) {
    d.each_global(&mut |instance, m, name| {
        if m == module {
            out.insert(if instance {
                names::instance(name)
            } else {
                names::ident(name)
            });
        }
    });
}

fn expr_uses(e: &Expr, module: &str, out: &mut BTreeSet<String>) {
    e.walk_preorder(&mut |node| match &node.kind {
        ExprKind::Global {
            module: m, name, ..
        } if m == module => {
            out.insert(names::ident(name));
        }
        ExprKind::Con(c) if c.module == module => {
            out.insert(names::ident(&c.name));
        }
        ExprKind::Perform { effect: key, .. } | ExprKind::ServiceTag(key) => {
            if let Some((m, name)) = key.rsplit_once('.')
                && m == module
            {
                out.insert(names::service(name));
            }
        }
        ExprKind::Handle(h) => {
            for handled in &h.effects {
                if let Some((m, name)) = handled.effect.rsplit_once('.')
                    && m == module
                {
                    out.insert(names::service(name));
                }
            }
        }
        ExprKind::Method { dict, .. } => dict_uses(dict, module, out),
        ExprKind::Dicts(_, dicts) => {
            for d in dicts {
                dict_uses(d, module, out);
            }
        }
        _ => {}
    });
}
