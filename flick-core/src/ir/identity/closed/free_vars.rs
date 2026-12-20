//! Alpha-invariant free `IrType::Var` collection for standalone instance and default methods.

use std::collections::BTreeSet;

use flick_ir::{
    Expr, ExprKind, Handler, IrType, Pat, Stmt, StorageExpr, StorageOp, TypeRef, cmp_utf16,
};

/// Collects unbound `IrType::Var` names across a compiler-synthesized `$default_` class method
/// (which lowers with empty `type_params`) in canonical first-appearance order.
pub(in crate::ir::identity) fn collect_free_type_vars_for_value(
    ty: Option<&TypeRef>,
    body: &Expr,
) -> Vec<String> {
    let mut collector = FreeTypeVarCollector::default();
    if let Some(ty) = ty {
        collector.visit_type(ty);
    }
    collector.visit_expr(body);
    collector.out
}

/// Collects unbound `IrType::Var` names across an instance's methods in canonical
/// first-appearance order (after sorting methods by UTF-16 name), keeping standalone
/// instance canonicalization invariant under method reordering and type-variable alpha-renaming.
pub(super) fn collect_free_type_vars_for_instance(methods: &[(String, Expr)]) -> Vec<String> {
    let mut sorted: Vec<&(String, Expr)> = methods.iter().collect();
    sorted.sort_by(|(a, _), (b, _)| cmp_utf16(a, b));
    let mut collector = FreeTypeVarCollector::default();
    for (_, expr) in sorted {
        collector.visit_expr(expr);
    }
    collector.out
}

#[derive(Default)]
struct FreeTypeVarCollector {
    bound_type_vars: Vec<String>,
    bound_regions: Vec<String>,
    seen: BTreeSet<String>,
    out: Vec<String>,
}

impl FreeTypeVarCollector {
    fn record_var(&mut self, name: &str) {
        if self.bound_type_vars.iter().any(|b| b == name)
            || self.bound_regions.iter().any(|r| r == name)
        {
            return;
        }
        if self.seen.insert(name.to_owned()) {
            self.out.push(name.to_owned());
        }
    }

    fn visit_type(&mut self, ty: &TypeRef) {
        match &**ty {
            IrType::Var(name) => self.record_var(name),
            IrType::Named { args, .. } => {
                for arg in args {
                    self.visit_type(arg);
                }
            }
            IrType::App { head, args } => {
                self.visit_type(head);
                for arg in args {
                    self.visit_type(arg);
                }
            }
            IrType::Fun { param, result, .. } => {
                self.visit_type(param);
                self.visit_type(result);
            }
            IrType::Tuple(items) => {
                for item in items {
                    self.visit_type(item);
                }
            }
            IrType::Record { fields, tail } => {
                for (_, field) in fields {
                    self.visit_type(field);
                }
                if let Some(tail_var) = tail {
                    self.record_var(tail_var);
                }
            }
            IrType::Forall {
                vars,
                constraints,
                body,
            } => {
                let depth = self.bound_type_vars.len();
                self.bound_type_vars.extend(vars.iter().cloned());
                for constraint in constraints {
                    for arg in &constraint.args {
                        self.visit_type(arg);
                    }
                }
                self.visit_type(body);
                self.bound_type_vars.truncate(depth);
            }
            IrType::Exists { contract, body, .. } => {
                self.visit_type(contract);
                self.visit_type(body);
            }
        }
    }

    fn visit_pat(&mut self, pat: &Pat) {
        match pat {
            Pat::Con(ctor, subpats) => {
                for ty in ctor.fields.iter().chain(&ctor.type_args) {
                    self.visit_type(ty);
                }
                for sub in subpats {
                    self.visit_pat(sub);
                }
            }
            Pat::Tuple(parts) | Pat::Or(parts) => {
                for part in parts {
                    self.visit_pat(part);
                }
            }
            Pat::List(parts, rest) => {
                for part in parts {
                    self.visit_pat(part);
                }
                if let Some(rest) = rest {
                    self.visit_pat(rest);
                }
            }
            Pat::Record(fields) => {
                for (_, part) in fields {
                    self.visit_pat(part);
                }
            }
            Pat::As(inner, _) => self.visit_pat(inner),
            Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => {}
        }
    }

    fn visit_expr(&mut self, expr: &Expr) {
        if let Some(ty) = &expr.ty {
            self.visit_type(ty);
        }
        match &expr.kind {
            ExprKind::Global { type_args, .. } | ExprKind::Method { type_args, .. } => {
                for ty in type_args {
                    self.visit_type(ty);
                }
            }
            ExprKind::Con(ctor) => {
                for ty in ctor.fields.iter().chain(&ctor.type_args) {
                    self.visit_type(ty);
                }
            }
            ExprKind::Lambda { params, body } => {
                for param in params {
                    self.visit_pat(&param.pat);
                    if let Some(ty) = &param.ty {
                        self.visit_type(ty);
                    }
                    for (_, ty) in &param.binder_types {
                        self.visit_type(ty);
                    }
                }
                self.visit_expr(body);
                return;
            }
            ExprKind::Block(stmts, tail) => {
                for stmt in stmts {
                    self.visit_stmt(stmt);
                }
                self.visit_expr(tail);
                return;
            }
            ExprKind::Match(scrutinee, arms) => {
                self.visit_expr(scrutinee);
                for arm in arms {
                    self.visit_pat(&arm.pat);
                    for (_, ty) in &arm.binder_types {
                        self.visit_type(ty);
                    }
                    if let Some(guard) = &arm.guard {
                        self.visit_expr(guard);
                    }
                    self.visit_expr(&arm.body);
                }
                return;
            }
            ExprKind::Each {
                stop,
                pat,
                binder_types,
                source,
                body,
            } => {
                if let Some(stop) = stop {
                    self.visit_expr(stop);
                }
                self.visit_expr(source);
                self.visit_pat(pat);
                for (_, ty) in binder_types {
                    self.visit_type(ty);
                }
                self.visit_expr(body);
                return;
            }
            ExprKind::Handle(handler) => {
                self.visit_handler(handler);
                return;
            }
            ExprKind::Storage(storage) => {
                self.visit_storage(storage);
                return;
            }
            _ => {}
        }
        expr.each_child(&mut |child| self.visit_expr(child));
    }

    fn visit_handler(&mut self, handler: &Handler) {
        for handled in &handler.effects {
            for op in &handled.operations {
                self.visit_expr(&op.function);
            }
        }
        self.visit_expr(&handler.body);
        if let Some(ret) = &handler.ret {
            self.visit_expr(ret);
        }
        for arm in &handler.errors {
            self.visit_pat(&arm.pat);
            for (_, ty) in &arm.binder_types {
                self.visit_type(ty);
            }
            if let Some(guard) = &arm.guard {
                self.visit_expr(guard);
            }
            self.visit_expr(&arm.body);
        }
    }

    fn visit_storage(&mut self, storage: &StorageExpr) {
        match &storage.op {
            StorageOp::Region { region } | StorageOp::RegionParam { region } => {
                let depth = self.bound_regions.len();
                self.bound_regions.push(region.clone());
                for op in &storage.operands {
                    self.visit_expr(op);
                }
                self.bound_regions.truncate(depth);
            }
            StorageOp::Borrow { region } => {
                if let Some(receiver) = storage.operands.first() {
                    self.visit_expr(receiver);
                }
                let depth = self.bound_regions.len();
                self.bound_regions.push(region.clone());
                for op in storage.operands.iter().skip(1) {
                    self.visit_expr(op);
                }
                self.bound_regions.truncate(depth);
            }
            _ => {
                for op in &storage.operands {
                    self.visit_expr(op);
                }
            }
        }
    }

    fn visit_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let {
                pat,
                binder_types,
                value,
            } => {
                self.visit_expr(value);
                self.visit_pat(pat);
                for (_, ty) in binder_types {
                    self.visit_type(ty);
                }
            }
            Stmt::Var { ty, value, .. } => {
                self.visit_expr(value);
                if let Some(ty) = ty {
                    self.visit_type(ty);
                }
            }
            Stmt::Assign(_, value) | Stmt::Expr(value) => self.visit_expr(value),
            Stmt::Fun {
                type_params,
                dict_constraints,
                ty,
                value,
                ..
            } => {
                let depth = self.bound_type_vars.len();
                self.bound_type_vars.extend(type_params.iter().cloned());
                for constraint in dict_constraints {
                    for arg in &constraint.args {
                        self.visit_type(arg);
                    }
                }
                if let Some(ty) = ty {
                    self.visit_type(ty);
                }
                self.visit_expr(value);
                self.bound_type_vars.truncate(depth);
            }
        }
    }
}
