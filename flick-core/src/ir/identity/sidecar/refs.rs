//! IR module-reference collector for minimizing `SemanticSidecar.provenance`.

use std::collections::BTreeSet;

use flick_ir::{Dict, Expr, ExprKind, IrType, Item, ItemKind, Pat, Program, Stmt, TypeRef};

/// Collects every module name referenced by items, types, and expressions inside `program`.
pub(super) fn collect_program_referenced_modules(program: &Program, out: &mut BTreeSet<String>) {
    for module in &program.modules {
        out.insert(module.name.clone());
        for td in &module.types {
            if let Some(alias) = &td.alias {
                collect_ir_type_modules(alias, out);
            }
            for ctor in &td.constructors {
                for field in &ctor.fields {
                    collect_ir_type_modules(field, out);
                }
                for constraint in &ctor.constraints {
                    out.insert(constraint.module.clone());
                    for arg in &constraint.args {
                        collect_ir_type_modules(arg, out);
                    }
                }
                if let Some(args) = &ctor.result_args {
                    for arg in args {
                        collect_ir_type_modules(arg, out);
                    }
                }
            }
        }
        for item in &module.items {
            collect_item_modules(item, out);
        }
    }
}

fn collect_item_modules(item: &Item, out: &mut BTreeSet<String>) {
    match &item.kind {
        ItemKind::Value {
            dict_constraints,
            ty,
            body,
            ..
        } => {
            for c in dict_constraints {
                out.insert(c.module.clone());
                for arg in &c.args {
                    collect_ir_type_modules(arg, out);
                }
            }
            if let Some(ty) = ty {
                collect_ir_type_modules(ty, out);
            }
            collect_expr_modules(body, out);
        }
        ItemKind::Destructure {
            pattern,
            binder_types,
            body,
        } => {
            collect_pat_modules(pattern, out);
            for (_, ty) in binder_types {
                collect_ir_type_modules(ty, out);
            }
            collect_expr_modules(body, out);
        }
        ItemKind::Foreign(foreign) => {
            if let Some(catch) = &foreign.catch {
                collect_expr_modules(catch, out);
            }
        }
        ItemKind::Constructor(ctor) => {
            out.insert(ctor.module.clone());
            for ty in ctor.fields.iter().chain(&ctor.type_args) {
                collect_ir_type_modules(ty, out);
            }
        }
        ItemKind::Service { key, .. } => {
            if let Some((module, _)) = key.rsplit_once('.') {
                out.insert(module.to_owned());
            }
        }
        ItemKind::Instance { info, methods } => {
            out.insert(info.module.clone());
            out.insert(info.class.0.clone());
            for (_, dict) in &info.supers {
                collect_dict_modules(dict, out);
            }
            for (_, _, dicts) in &info.defaults {
                for dict in dicts {
                    collect_dict_modules(dict, out);
                }
            }
            if let Some((dicts, ctors)) = &info.derived {
                for dict in dicts {
                    collect_dict_modules(dict, out);
                }
                if let Some(ctors) = ctors {
                    for ctor in ctors {
                        out.insert(ctor.module.clone());
                    }
                }
            }
            for (_, body) in methods {
                collect_expr_modules(body, out);
            }
        }
    }
}

fn collect_expr_modules(expr: &Expr, out: &mut BTreeSet<String>) {
    if let Some(ty) = &expr.ty {
        collect_ir_type_modules(ty, out);
    }
    match &expr.kind {
        ExprKind::Global {
            module, type_args, ..
        } => {
            out.insert(module.clone());
            for ty in type_args {
                collect_ir_type_modules(ty, out);
            }
        }
        ExprKind::Method {
            dict, type_args, ..
        } => {
            collect_dict_modules(dict, out);
            for ty in type_args {
                collect_ir_type_modules(ty, out);
            }
        }
        ExprKind::Dicts(_, dicts) => {
            for dict in dicts {
                collect_dict_modules(dict, out);
            }
        }
        ExprKind::Con(ctor) => {
            out.insert(ctor.module.clone());
            for ty in ctor.fields.iter().chain(&ctor.type_args) {
                collect_ir_type_modules(ty, out);
            }
        }
        ExprKind::Perform { effect, .. } | ExprKind::ServiceTag(effect) => {
            if let Some((module, _)) = effect.rsplit_once('.') {
                out.insert(module.to_owned());
            }
        }
        ExprKind::Lambda { params, .. } => {
            for param in params {
                collect_pat_modules(&param.pat, out);
                if let Some(ty) = &param.ty {
                    collect_ir_type_modules(ty, out);
                }
                for (_, ty) in &param.binder_types {
                    collect_ir_type_modules(ty, out);
                }
            }
        }
        ExprKind::Block(stmts, _) => collect_stmt_modules(stmts, out),
        ExprKind::Match(_, arms) => {
            for arm in arms {
                collect_pat_modules(&arm.pat, out);
                for (_, ty) in &arm.binder_types {
                    collect_ir_type_modules(ty, out);
                }
            }
        }
        ExprKind::Each {
            pat, binder_types, ..
        } => {
            collect_pat_modules(pat, out);
            for (_, ty) in binder_types {
                collect_ir_type_modules(ty, out);
            }
        }
        ExprKind::Handle(handler) => {
            for handled in &handler.effects {
                if let Some((module, _)) = handled.effect.rsplit_once('.') {
                    out.insert(module.to_owned());
                }
            }
            for arm in &handler.errors {
                collect_pat_modules(&arm.pat, out);
                for (_, ty) in &arm.binder_types {
                    collect_ir_type_modules(ty, out);
                }
            }
        }
        _ => {}
    }
    expr.each_child(&mut |child| collect_expr_modules(child, out));
}

fn collect_stmt_modules(stmts: &[Stmt], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            Stmt::Let {
                pat, binder_types, ..
            } => {
                collect_pat_modules(pat, out);
                for (_, ty) in binder_types {
                    collect_ir_type_modules(ty, out);
                }
            }
            Stmt::Var { ty, .. } => {
                if let Some(ty) = ty {
                    collect_ir_type_modules(ty, out);
                }
            }
            Stmt::Fun {
                dict_constraints,
                ty,
                ..
            } => {
                for c in dict_constraints {
                    out.insert(c.module.clone());
                    for arg in &c.args {
                        collect_ir_type_modules(arg, out);
                    }
                }
                if let Some(ty) = ty {
                    collect_ir_type_modules(ty, out);
                }
            }
            Stmt::Assign(..) | Stmt::Expr(_) => {}
        }
    }
}

fn collect_pat_modules(pat: &Pat, out: &mut BTreeSet<String>) {
    match pat {
        Pat::Con(ctor, subpats) => {
            out.insert(ctor.module.clone());
            for ty in ctor.fields.iter().chain(&ctor.type_args) {
                collect_ir_type_modules(ty, out);
            }
            for sub in subpats {
                collect_pat_modules(sub, out);
            }
        }
        Pat::Tuple(parts) | Pat::Or(parts) => {
            for p in parts {
                collect_pat_modules(p, out);
            }
        }
        Pat::List(parts, rest) => {
            for p in parts {
                collect_pat_modules(p, out);
            }
            if let Some(rest) = rest {
                collect_pat_modules(rest, out);
            }
        }
        Pat::Record(fields) => {
            for (_, p) in fields {
                collect_pat_modules(p, out);
            }
        }
        Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => {}
    }
}

fn collect_dict_modules(dict: &Dict, out: &mut BTreeSet<String>) {
    match dict {
        Dict::Instance { module, args, .. } => {
            out.insert(module.clone());
            for arg in args {
                collect_dict_modules(arg, out);
            }
        }
        Dict::Value { module, .. } => {
            out.insert(module.clone());
        }
        Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => {
            collect_dict_modules(dict, out);
        }
        Dict::Apply { func, args } => {
            collect_dict_modules(func, out);
            for arg in args {
                collect_dict_modules(arg, out);
            }
        }
        Dict::Structural { fields, .. } => {
            for field in fields {
                collect_dict_modules(field, out);
            }
        }
        Dict::Given(_)
        | Dict::Opened { .. }
        | Dict::Field(_)
        | Dict::Primitive { .. }
        | Dict::Site { .. }
        | Dict::Error => {}
    }
}

fn collect_ir_type_modules(ty: &TypeRef, out: &mut BTreeSet<String>) {
    match &**ty {
        IrType::Named { module, args, .. } => {
            if !module.starts_with('$') {
                out.insert(module.clone());
            }
            for arg in args {
                collect_ir_type_modules(arg, out);
            }
        }
        IrType::App { head, args } => {
            collect_ir_type_modules(head, out);
            for arg in args {
                collect_ir_type_modules(arg, out);
            }
        }
        IrType::Fun { param, result, .. } => {
            collect_ir_type_modules(param, out);
            collect_ir_type_modules(result, out);
        }
        IrType::Tuple(items) => {
            for item in items {
                collect_ir_type_modules(item, out);
            }
        }
        IrType::Record { fields, .. } => {
            for (_, field) in fields {
                collect_ir_type_modules(field, out);
            }
        }
        IrType::Forall {
            constraints, body, ..
        } => {
            for c in constraints {
                out.insert(c.module.clone());
                for arg in &c.args {
                    collect_ir_type_modules(arg, out);
                }
            }
            collect_ir_type_modules(body, out);
        }
        IrType::Exists { contract, body, .. } => {
            collect_ir_type_modules(contract, out);
            collect_ir_type_modules(body, out);
        }
        IrType::Var(_) => {}
    }
}
