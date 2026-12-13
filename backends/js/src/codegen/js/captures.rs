//! Free-variable analysis for lifting nested generator stages to module level
//! on the native JS runtime (#1074).

use std::collections::HashSet;

use super::names;
use crate::ir::{Arm, Expr, ExprKind, Lit, Param, Pat, Stmt as IrStmt};
use flick_ir::Dict;

/// Collects the ordered JS identifiers captured from outer scopes (including
/// curried outer parameters) by a yielding stage body. Returns `None` when the
/// stage reads or assigns an outer mutable variable, exits an outer control
/// loop, or would produce duplicate JS parameter names.
pub(super) fn stage_captures(
    params: &[Param],
    heads: &[String],
    outer_count: usize,
    looping: bool,
    body: &Expr,
    givens: &[(String, String)],
) -> Option<Vec<String>> {
    let mut collector = Collector {
        givens,
        bound_locals: HashSet::new(),
        bound_vars: HashSet::new(),
        bound_givens: Vec::new(),
        bound_loops: HashSet::new(),
        captures: Vec::new(),
        seen: HashSet::new(),
        abort: false,
    };

    if looping {
        for p in params {
            bind_pat(&p.pat, &mut collector.bound_locals);
        }
        for head in &heads[..outer_count] {
            if !head.is_empty() {
                collector.add_capture(head.clone());
            }
        }
    } else {
        for (p, head) in params[..outer_count].iter().zip(&heads[..outer_count]) {
            if !matches!(&p.pat, Pat::Bind(_) | Pat::Wild | Pat::Lit(Lit::Unit)) {
                bind_pat(&p.pat, &mut collector.bound_locals);
                collector.add_capture(head.clone());
            }
        }
        for p in &params[outer_count..] {
            bind_pat(&p.pat, &mut collector.bound_locals);
        }
    }

    collector.visit_expr(body);
    if collector.abort {
        return None;
    }

    // Verify all parameter names of the lifted `function*` are pairwise distinct.
    let mut all_params: HashSet<&str> =
        HashSet::with_capacity(collector.captures.len() + heads.len().saturating_sub(outer_count));
    for name in &collector.captures {
        if !all_params.insert(name.as_str()) {
            return None;
        }
    }
    for name in &heads[outer_count..] {
        if !all_params.insert(name.as_str()) {
            return None;
        }
    }

    Some(collector.captures)
}

struct Collector<'a, 'e> {
    givens: &'a [(String, String)],
    bound_locals: HashSet<&'e str>,
    bound_vars: HashSet<&'e str>,
    bound_givens: Vec<&'e str>,
    bound_loops: HashSet<&'e str>,
    captures: Vec<String>,
    seen: HashSet<String>,
    abort: bool,
}

impl<'e> Collector<'_, 'e> {
    fn add_capture(&mut self, js_name: String) {
        if self.seen.insert(js_name.clone()) {
            self.captures.push(js_name);
        }
    }

    fn visit_local(&mut self, name: &str) {
        if !self.bound_locals.contains(name) {
            self.add_capture(names::ident(name));
        }
    }

    fn visit_dict(&mut self, dict: &'e Dict) {
        if self.abort {
            return;
        }
        match dict {
            Dict::Instance { args, .. } => {
                for arg in args {
                    self.visit_dict(arg);
                }
            }
            Dict::Given(shown) => {
                if !self.bound_givens.contains(&shown.as_str()) {
                    if let Some((_, param)) = self.givens.iter().rev().find(|(g, _)| g == shown) {
                        self.add_capture(param.clone());
                    } else {
                        self.abort = true;
                    }
                }
            }
            Dict::Opened { binder, .. } => self.visit_local(binder),
            Dict::Field(local) => self.visit_local(local),
            Dict::Super { dict, .. } => self.visit_dict(dict),
            Dict::Lambda { params, body } => {
                let mark = self.bound_givens.len();
                for p in params {
                    self.bound_givens.push(p.as_str());
                }
                self.visit_dict(body);
                self.bound_givens.truncate(mark);
            }
            Dict::Apply { func, args } => {
                self.visit_dict(func);
                for arg in args {
                    self.visit_dict(arg);
                }
            }
            Dict::Structural { fields, .. } => {
                for f in fields {
                    self.visit_dict(f);
                }
            }
            Dict::Value { .. } | Dict::Site { .. } | Dict::Primitive { .. } | Dict::Error => {}
        }
    }

    fn visit_arm(&mut self, arm: &'e Arm) {
        let mut added = Vec::new();
        bind_pat_tracked(&arm.pat, &mut self.bound_locals, &mut added);
        if let Some(guard) = &arm.guard {
            self.visit_expr(guard);
        }
        self.visit_expr(&arm.body);
        for name in added {
            self.bound_locals.remove(name);
        }
    }

    fn visit_block(&mut self, stmts: &'e [IrStmt], result: &'e Expr) {
        let mut added_locals = Vec::new();
        let mut added_vars = Vec::new();
        for stmt in stmts {
            if self.abort {
                break;
            }
            match stmt {
                IrStmt::Let { pat, value, .. } => {
                    self.visit_expr(value);
                    bind_pat_tracked(pat, &mut self.bound_locals, &mut added_locals);
                }
                IrStmt::Var { name, value, .. } => {
                    self.visit_expr(value);
                    if self.bound_vars.insert(name.as_str()) {
                        added_vars.push(name.as_str());
                    }
                }
                IrStmt::Assign(name, value) => {
                    self.visit_expr(value);
                    if !self.bound_vars.contains(name.as_str()) {
                        self.abort = true;
                    }
                }
                IrStmt::Fun {
                    name,
                    rec,
                    dicts,
                    value,
                    ..
                } => {
                    if *rec && self.bound_locals.insert(name.as_str()) {
                        added_locals.push(name.as_str());
                    }
                    let gmark = self.bound_givens.len();
                    self.bound_givens.extend(dicts.iter().map(String::as_str));
                    self.visit_expr(value);
                    self.bound_givens.truncate(gmark);
                    if !*rec && self.bound_locals.insert(name.as_str()) {
                        added_locals.push(name.as_str());
                    }
                }
                IrStmt::Expr(e) => self.visit_expr(e),
            }
        }
        self.visit_expr(result);
        for name in added_locals {
            self.bound_locals.remove(name);
        }
        for name in added_vars {
            self.bound_vars.remove(name);
        }
    }

    #[allow(clippy::too_many_lines)]
    fn visit_expr(&mut self, e: &'e Expr) {
        if self.abort {
            return;
        }
        match &e.kind {
            ExprKind::Lit(_)
            | ExprKind::Global { .. }
            | ExprKind::Con(_)
            | ExprKind::Perform { .. }
            | ExprKind::ServiceTag(_)
            | ExprKind::Label(_)
            | ExprKind::ReadOwnerEvidence => {}
            ExprKind::Local(name) => self.visit_local(name),
            ExprKind::Var(name) => {
                if !self.bound_vars.contains(name.as_str()) {
                    self.abort = true;
                }
            }
            ExprKind::Method { dict, .. } => self.visit_dict(dict),
            ExprKind::Dicts(inner, dicts) => {
                self.visit_expr(inner);
                for d in dicts {
                    self.visit_dict(d);
                }
            }
            ExprKind::Abstract(shown, inner) => {
                let mark = self.bound_givens.len();
                self.bound_givens.extend(shown.iter().map(String::as_str));
                self.visit_expr(inner);
                self.bound_givens.truncate(mark);
            }
            ExprKind::App { func, arg, .. } => {
                self.visit_expr(func);
                self.visit_expr(arg);
            }
            ExprKind::Lambda { params, body } => {
                let mut added = Vec::new();
                for p in params {
                    bind_pat_tracked(&p.pat, &mut self.bound_locals, &mut added);
                }
                self.visit_expr(body);
                for name in added {
                    self.bound_locals.remove(name);
                }
            }
            ExprKind::Block(stmts, result) => self.visit_block(stmts, result),
            ExprKind::If(c, t, f) => {
                self.visit_expr(c);
                self.visit_expr(t);
                self.visit_expr(f);
            }
            ExprKind::Match(scrutinee, arms) => {
                self.visit_expr(scrutinee);
                for arm in arms {
                    self.visit_arm(arm);
                }
            }
            ExprKind::Tuple(items) | ExprKind::List(items) => {
                for item in items {
                    self.visit_expr(item);
                }
            }
            ExprKind::Record(fields) | ExprKind::Dictionary(fields) => {
                for (_, v) in fields {
                    self.visit_expr(v);
                }
            }
            ExprKind::Update(base, fields) => {
                self.visit_expr(base);
                for (_, v) in fields {
                    self.visit_expr(v);
                }
            }
            ExprKind::RecordOverlay(l, r)
            | ExprKind::Binary(_, l, r)
            | ExprKind::Loop {
                condition: l,
                body: r,
            }
            | ExprKind::WithOwnerEvidence(l, r) => {
                self.visit_expr(l);
                self.visit_expr(r);
            }
            ExprKind::Field(inner, _)
            | ExprKind::Not(inner)
            | ExprKind::Unwrap(inner)
            | ExprKind::Neg(_, inner)
            | ExprKind::Ignore(inner)
            | ExprKind::Await(inner)
            | ExprKind::Task(inner)
            | ExprKind::Yield(inner)
            | ExprKind::Lift(inner, _) => self.visit_expr(inner),
            ExprKind::Within(owner, call) => {
                self.visit_local(owner);
                self.visit_expr(call);
            }
            ExprKind::Generate { body, limit, .. } => {
                if let Some(limit) = limit {
                    self.visit_expr(limit);
                }
                self.visit_expr(body);
            }
            ExprKind::Each {
                stop,
                pat,
                source,
                body,
                ..
            } => {
                if let Some(stop) = stop {
                    self.visit_expr(stop);
                }
                self.visit_expr(source);
                let mut added = Vec::new();
                bind_pat_tracked(pat, &mut self.bound_locals, &mut added);
                self.visit_expr(body);
                for name in added {
                    self.bound_locals.remove(name);
                }
            }
            ExprKind::ControlLoop {
                id,
                condition,
                body,
                ..
            } => {
                let inserted = self.bound_loops.insert(id.as_str());
                if let Some(cond) = condition {
                    self.visit_expr(cond);
                }
                self.visit_expr(body);
                if inserted {
                    self.bound_loops.remove(id.as_str());
                }
            }
            ExprKind::LoopExit { id, value } => {
                if let Some(val) = value {
                    self.visit_expr(val);
                }
                if !self.bound_loops.contains(id.as_str()) {
                    self.abort = true;
                }
            }
            ExprKind::Handle(h) => {
                for handled in &h.effects {
                    for op in &handled.operations {
                        self.visit_expr(&op.function);
                    }
                }
                self.visit_expr(&h.body);
                if let Some(ret) = &h.ret {
                    self.visit_expr(ret);
                }
                for arm in &h.errors {
                    self.visit_arm(arm);
                }
            }
            ExprKind::Storage(storage) => {
                for operand in &storage.operands {
                    self.visit_expr(operand);
                }
            }
        }
    }
}

fn bind_pat<'e>(pat: &'e Pat, bound: &mut HashSet<&'e str>) {
    let mut names = Vec::new();
    pat.binders(&mut names);
    bound.extend(names);
}

fn bind_pat_tracked<'e>(pat: &'e Pat, bound: &mut HashSet<&'e str>, added: &mut Vec<&'e str>) {
    let mut names = Vec::new();
    pat.binders(&mut names);
    for name in names {
        if bound.insert(name) {
            added.push(name);
        }
    }
}
