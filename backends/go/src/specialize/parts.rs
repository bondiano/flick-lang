//! Dictionaries, patterns, statements, parameters, handlers, and eta-box
//! unwrapping helpers for Go specialization materialization.

use flick_backend_support::specialize::{
    SpecArm, SpecDict, SpecExpr, SpecExprKind, SpecHandled, SpecHandler, SpecOpArm, SpecParam,
    SpecPat, SpecStmt, ValueRep,
};
use flick_ir::{
    Arm, Dict, ExprKind, Handled, Handler, OpArm, Param, Pat, Stmt, StorageExpr, TypeRef,
};

use super::materialize::{SymbolMap, spec_expr_to_ir};

pub(super) fn rep_to_ty(rep: &ValueRep) -> Option<TypeRef> {
    match rep {
        ValueRep::Unboxed(ty) => Some(ty.clone()),
        ValueRep::Boxed => None,
    }
}

pub(super) fn binder_reps_to_types(reps: &[(String, ValueRep)]) -> Vec<(String, TypeRef)> {
    reps.iter()
        .filter_map(|(name, rep)| rep_to_ty(rep).map(|ty| (name.clone(), ty)))
        .collect()
}

/// Unwraps synthetic `($box_arg_0, ...) -> Box(f(Unbox($box_arg_0), ...))`
/// (or `let $box_fn = e; ($box_arg_0, ...) -> Box($box_fn(Unbox($box_arg_0), ...))`)
/// wrappers emitted by `#743`'s `adapt_for_boxed_cell`, because Go closures,
/// constructors, and `global_value` adapt erased/typed ABIs directly.
pub(super) fn unwrap_eta_box_lambda(expr: &SpecExpr) -> Option<&SpecExpr> {
    if let SpecExprKind::Block(stmts, tail) = &expr.kind
        && let [
            SpecStmt::Let {
                pat: SpecPat::Bind(bound),
                value,
                ..
            },
        ] = stmts.as_slice()
        && bound == "$box_fn"
        && let Some(inner) = unwrap_eta_box_target(tail)
        && matches!(&inner.kind, SpecExprKind::Local(name) if name == bound)
    {
        return Some(value);
    }
    unwrap_eta_box_target(expr)
}

fn unwrap_eta_box_target(expr: &SpecExpr) -> Option<&SpecExpr> {
    let SpecExprKind::Lambda { params, body } = &expr.kind else {
        return None;
    };
    if params.is_empty() {
        return None;
    }
    let param_names: Vec<&str> = params
        .iter()
        .map(|p| match &p.pat {
            SpecPat::Bind(n) if n.starts_with("$box_arg_") => Some(n.as_str()),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;

    let mut cur: &SpecExpr = body;
    if let SpecExprKind::Box { expr: inner, .. } = &cur.kind {
        cur = inner;
    }
    for &expected in param_names.iter().rev() {
        let SpecExprKind::App {
            func,
            arg,
            arg_first: false,
            ..
        } = &cur.kind
        else {
            return None;
        };
        let mut arg_inner: &SpecExpr = arg;
        if let SpecExprKind::Unbox { expr: u, .. } = &arg_inner.kind {
            arg_inner = u;
        }
        let SpecExprKind::Local(local) = &arg_inner.kind else {
            return None;
        };
        if local != expected {
            return None;
        }
        cur = func;
    }
    matches!(
        cur.kind,
        SpecExprKind::Lambda { .. }
            | SpecExprKind::CallDirect { .. }
            | SpecExprKind::CallFallback { .. }
            | SpecExprKind::CallForeign { .. }
            | SpecExprKind::Construct { .. }
            | SpecExprKind::Local(_)
    )
    .then_some(cur)
}

pub(super) fn spec_dict_to_ir(dict: &SpecDict, sym_map: &SymbolMap<'_>) -> Dict {
    match dict {
        SpecDict::Instance {
            target,
            module,
            name,
            args,
        } => {
            let (m, n) = sym_map.resolve_instance(target, module, name);
            Dict::Instance {
                module: m,
                name: n,
                args: args.iter().map(|a| spec_dict_to_ir(a, sym_map)).collect(),
            }
        }
        SpecDict::Given(name) => Dict::Given(name.clone()),
        SpecDict::Value { target } => {
            let (module, name) = sym_map.resolve_def(target);
            Dict::Value { module, name }
        }
        SpecDict::Opened { binder, field } => Dict::Opened {
            binder: binder.clone(),
            field: field.clone(),
        },
        SpecDict::Field(name) => Dict::Field(name.clone()),
        SpecDict::Super { dict, class } => Dict::Super {
            dict: Box::new(spec_dict_to_ir(dict, sym_map)),
            class: class.clone(),
        },
        SpecDict::Lambda { params, body } => Dict::Lambda {
            params: params.clone(),
            body: Box::new(spec_dict_to_ir(body, sym_map)),
        },
        SpecDict::Apply { func, args } => Dict::Apply {
            func: Box::new(spec_dict_to_ir(func, sym_map)),
            args: args.iter().map(|a| spec_dict_to_ir(a, sym_map)).collect(),
        },
        SpecDict::Structural { class, fields } => Dict::Structural {
            class: class.clone(),
            fields: fields.iter().map(|f| spec_dict_to_ir(f, sym_map)).collect(),
        },
        SpecDict::Primitive { constraint, labels } => Dict::Primitive {
            constraint: constraint.clone(),
            labels: labels.clone(),
        },
        SpecDict::Site { place, definition } => Dict::Site {
            place: place.clone(),
            definition: definition.clone(),
        },
        SpecDict::Error => Dict::Error,
    }
}

pub(super) fn spec_param_to_ir(p: &SpecParam) -> Param {
    Param {
        pat: spec_pat_to_ir(&p.pat),
        stage: p.stage,
        ty: rep_to_ty(&p.rep),
        binder_types: binder_reps_to_types(&p.binder_reps),
    }
}

pub(super) fn spec_stmt_to_ir(stmt: &SpecStmt, sym_map: &SymbolMap<'_>) -> Stmt {
    match stmt {
        SpecStmt::Let {
            pat,
            binder_reps,
            value,
        } => Stmt::Let {
            pat: spec_pat_to_ir(pat),
            binder_types: binder_reps_to_types(binder_reps),
            value: spec_expr_to_ir(value, sym_map),
        },
        SpecStmt::Var { name, rep, value } => Stmt::Var {
            name: name.clone(),
            ty: rep_to_ty(rep),
            value: spec_expr_to_ir(value, sym_map),
        },
        SpecStmt::Assign(name, value) => {
            Stmt::Assign(name.clone(), spec_expr_to_ir(value, sym_map))
        }
        SpecStmt::Fun {
            name,
            rec,
            dicts,
            rep,
            value,
            ..
        } => Stmt::Fun {
            name: name.clone(),
            rec: *rec,
            type_params: Vec::new(),
            dicts: dicts.clone(),
            dict_constraints: Vec::new(),
            ty: rep_to_ty(rep),
            value: spec_expr_to_ir(value, sym_map),
        },
        SpecStmt::Expr(expr) => Stmt::Expr(spec_expr_to_ir(expr, sym_map)),
    }
}

pub(super) fn spec_arm_to_ir(arm: &SpecArm, sym_map: &SymbolMap<'_>) -> Arm {
    Arm {
        pat: spec_pat_to_ir(&arm.pat),
        binder_types: binder_reps_to_types(&arm.binder_reps),
        guard: arm.guard.as_ref().map(|g| spec_expr_to_ir(g, sym_map)),
        body: spec_expr_to_ir(&arm.body, sym_map),
    }
}

pub(super) fn spec_pat_to_ir(pat: &SpecPat) -> Pat {
    match pat {
        SpecPat::Wild => Pat::Wild,
        SpecPat::Bind(name) => Pat::Bind(name.clone()),
        SpecPat::Lit(lit) => Pat::Lit(lit.clone()),
        SpecPat::Tuple(items) => Pat::Tuple(items.iter().map(spec_pat_to_ir).collect()),
        SpecPat::List(items, rest) => Pat::List(
            items.iter().map(spec_pat_to_ir).collect(),
            rest.as_ref().map(|r| Box::new(spec_pat_to_ir(r))),
        ),
        SpecPat::Record { fields, .. } => Pat::Record(
            fields
                .iter()
                .map(|(label, _, sub)| (label.clone(), spec_pat_to_ir(sub)))
                .collect(),
        ),
        SpecPat::Con { ctor, args, .. } => {
            Pat::Con(ctor.clone(), args.iter().map(spec_pat_to_ir).collect())
        }
        SpecPat::Or(alts) => Pat::Or(alts.iter().map(spec_pat_to_ir).collect()),
        SpecPat::As(inner, name) => Pat::As(Box::new(spec_pat_to_ir(inner)), name.clone()),
    }
}

pub(super) fn spec_handler_to_ir(h: &SpecHandler, sym_map: &SymbolMap<'_>) -> Handler {
    Handler {
        effects: h
            .effects
            .iter()
            .map(|e| spec_handled_to_ir(e, sym_map))
            .collect(),
        body: spec_expr_to_ir(&h.body, sym_map),
        ret: h.ret.as_ref().map(|r| spec_expr_to_ir(r, sym_map)),
        errors: h
            .errors
            .iter()
            .map(|a| spec_arm_to_ir(a, sym_map))
            .collect(),
    }
}

fn spec_handled_to_ir(h: &SpecHandled, sym_map: &SymbolMap<'_>) -> Handled {
    Handled {
        effect: h.effect.clone(),
        operations: h
            .operations
            .iter()
            .map(|op| spec_op_arm_to_ir(op, sym_map))
            .collect(),
    }
}

fn spec_op_arm_to_ir(op: &SpecOpArm, sym_map: &SymbolMap<'_>) -> OpArm {
    OpArm {
        name: op.name.clone(),
        class: op.class,
        dicts: op.dicts,
        arity: op.arity,
        covers: op.covers,
        function: spec_expr_to_ir(&op.function, sym_map),
    }
}

pub(super) fn spec_expr_kind_tail(expr: &SpecExpr, sym_map: &SymbolMap<'_>) -> ExprKind {
    match &expr.kind {
        SpecExprKind::Dicts(inner, dicts) => ExprKind::Dicts(
            Box::new(spec_expr_to_ir(inner, sym_map)),
            dicts.iter().map(|d| spec_dict_to_ir(d, sym_map)).collect(),
        ),
        SpecExprKind::Abstract(names, inner) => {
            ExprKind::Abstract(names.clone(), Box::new(spec_expr_to_ir(inner, sym_map)))
        }
        SpecExprKind::Lambda { params, body } => ExprKind::Lambda {
            params: params.iter().map(spec_param_to_ir).collect(),
            body: Box::new(spec_expr_to_ir(body, sym_map)),
        },
        SpecExprKind::Block(stmts, tail) => ExprKind::Block(
            stmts.iter().map(|s| spec_stmt_to_ir(s, sym_map)).collect(),
            Box::new(spec_expr_to_ir(tail, sym_map)),
        ),
        SpecExprKind::If(c, t, e) => ExprKind::If(
            Box::new(spec_expr_to_ir(c, sym_map)),
            Box::new(spec_expr_to_ir(t, sym_map)),
            Box::new(spec_expr_to_ir(e, sym_map)),
        ),
        SpecExprKind::Match(scrut, arms) => ExprKind::Match(
            Box::new(spec_expr_to_ir(scrut, sym_map)),
            arms.iter().map(|a| spec_arm_to_ir(a, sym_map)).collect(),
        ),
        SpecExprKind::Tuple(items) => {
            ExprKind::Tuple(items.iter().map(|i| spec_expr_to_ir(i, sym_map)).collect())
        }
        SpecExprKind::List(items) => {
            ExprKind::List(items.iter().map(|i| spec_expr_to_ir(i, sym_map)).collect())
        }
        SpecExprKind::Record { fields, .. } => ExprKind::Record(
            fields
                .iter()
                .map(|(l, v)| (l.clone(), spec_expr_to_ir(v, sym_map)))
                .collect(),
        ),
        SpecExprKind::Dictionary(fields) => ExprKind::Dictionary(
            fields
                .iter()
                .map(|(l, v)| (l.clone(), spec_expr_to_ir(v, sym_map)))
                .collect(),
        ),
        SpecExprKind::Binary(op, l, r) => ExprKind::Binary(
            *op,
            Box::new(spec_expr_to_ir(l, sym_map)),
            Box::new(spec_expr_to_ir(r, sym_map)),
        ),
        SpecExprKind::Not(inner) => ExprKind::Not(Box::new(spec_expr_to_ir(inner, sym_map))),
        SpecExprKind::Unwrap(inner) => ExprKind::Unwrap(Box::new(spec_expr_to_ir(inner, sym_map))),
        SpecExprKind::Neg(num, inner) => {
            ExprKind::Neg(*num, Box::new(spec_expr_to_ir(inner, sym_map)))
        }
        SpecExprKind::Ignore(inner) => ExprKind::Ignore(Box::new(spec_expr_to_ir(inner, sym_map))),
        SpecExprKind::Await(inner) => ExprKind::Await(Box::new(spec_expr_to_ir(inner, sym_map))),
        SpecExprKind::Task(inner) => ExprKind::Task(Box::new(spec_expr_to_ir(inner, sym_map))),
        SpecExprKind::Within(owner, inner) => {
            ExprKind::Within(owner.clone(), Box::new(spec_expr_to_ir(inner, sym_map)))
        }
        SpecExprKind::Storage(op, args, evidence) => ExprKind::Storage(Box::new(StorageExpr {
            evidence: evidence.clone(),
            op: op.clone(),
            operands: args
                .iter()
                .map(|arg| spec_expr_to_ir(arg, sym_map))
                .collect(),
        })),
        SpecExprKind::ReadOwnerEvidence => ExprKind::ReadOwnerEvidence,
        SpecExprKind::WithOwnerEvidence(ev, inner) => ExprKind::WithOwnerEvidence(
            Box::new(spec_expr_to_ir(ev, sym_map)),
            Box::new(spec_expr_to_ir(inner, sym_map)),
        ),
        SpecExprKind::Handle(h) => ExprKind::Handle(Box::new(spec_handler_to_ir(h, sym_map))),
        SpecExprKind::Lift(inner, lift) => {
            ExprKind::Lift(Box::new(spec_expr_to_ir(inner, sym_map)), lift.clone())
        }
        _ => unreachable!("handled in spec_expr_to_ir / spec_expr_kind_rest"),
    }
}
