//! Constructor layout registry, pattern matching, and strict closed pure
//! scalar tail-resume handler recognition (`#2530`).

use std::collections::{BTreeMap, HashMap};

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecHandled, SpecOpArm, SpecPat, SpecStmt,
};
use flick_ir::{IrType, OpClass, Program, Span, TypeRef};

use super::CodegenError;
use super::types::LlvmType;
use super::unboxed::UnboxedCatalog;

/// Metadata for one nominal ADT constructor.
#[derive(Debug, Clone)]
pub struct CtorInfo {
    pub tag: u32,
    pub is_enum: bool,
    pub rep: flick_ir::Rep,
    pub field_types: Vec<LlvmType>,
    pub dict_count: usize,
}

/// Deterministic lookup table of constructors and closed record field layouts.
#[derive(Debug, Default)]
pub struct TypeRegistry {
    pub ctors: HashMap<String, HashMap<String, CtorInfo>>,
    fallback_tags: HashMap<String, u32>,
}

impl TypeRegistry {
    /// Indexes every nominal data type constructor across all modules of `program`.
    #[must_use]
    pub fn build(program: &Program, catalog: &mut UnboxedCatalog) -> Self {
        let mut ctors: HashMap<String, HashMap<String, CtorInfo>> = HashMap::new();
        let mut fallback_tags: HashMap<String, u32> = HashMap::new();
        let mut next_error_tag: u32 = 0x10000;
        for module in &program.modules {
            for decl in &module.types {
                if decl.error {
                    catalog.force_boxed(&module.name, &decl.name);
                }
                let is_enum = !decl.error
                    && !decl.constructors.is_empty()
                    && decl.constructors.iter().all(|c| {
                        c.fields.is_empty()
                            && c.constraints.is_empty()
                            && !matches!(
                                c.rep,
                                flick_ir::Rep::Literal(flick_ir::EnumLit::String(_))
                            )
                    });
                for (idx, ctor) in decl.constructors.iter().enumerate() {
                    let field_types = if !decl.params.is_empty() && !decl.error {
                        vec![LlvmType::Ptr; ctor.fields.len()]
                    } else {
                        ctor.fields
                            .iter()
                            .map(|ty| catalog.resolve_type(program, ty))
                            .collect()
                    };
                    let tag = if decl.error {
                        let t = next_error_tag;
                        next_error_tag = next_error_tag.saturating_add(1);
                        t
                    } else {
                        u32::try_from(idx).unwrap_or(0)
                    };
                    fallback_tags.entry(ctor.name.clone()).or_insert(tag);
                    ctors.entry(module.name.clone()).or_default().insert(
                        ctor.name.clone(),
                        CtorInfo {
                            tag,
                            is_enum,
                            rep: ctor.rep.clone(),
                            field_types,
                            dict_count: ctor.constraints.len(),
                        },
                    );
                }
            }
        }
        Self {
            ctors,
            fallback_tags,
        }
    }

    #[must_use]
    pub fn lookup(&self, module: &str, name: &str) -> Option<&CtorInfo> {
        self.ctors.get(module)?.get(name)
    }

    #[must_use]
    pub fn tag_for_name(&self, preferred_modules: &[&str], name: &str) -> Option<u32> {
        for &m in preferred_modules {
            if let Some(info) = self.lookup(m, name) {
                return Some(info.tag);
            }
        }
        self.fallback_tags.get(name).copied()
    }
}

/// Recognizes a closed covering handler arm whose sole action is a single
/// pure total scalar tail `resume <expr>` (or `OpClass::Tail` pure expression).
#[derive(Debug, Clone)]
pub struct InlineOpArm {
    pub param_pat: SpecPat,
    pub body: SpecExpr,
    pub is_control: bool,
}

/// Attempts to recognize an inlineable closed pure tail-resume operation arm.
///
/// Conservatively rejects non-covering arms, missing `resume`, work after
/// `resume`, multiple `resume` calls, forwarding, or impure bodies.
#[must_use]
pub fn match_inline_op_arm(arm: &SpecOpArm) -> Option<InlineOpArm> {
    if !arm.covers || arm.dicts != 0 || arm.arity != 1 {
        return None;
    }
    let SpecExprKind::Lambda { params, body } = &strip_coercions(&arm.function).kind else {
        return None;
    };
    match arm.class {
        OpClass::Tail => {
            if params.len() != 1 {
                return None;
            }
            let (param_pat, collapsed) =
                collapse_param_match(&params[0].pat, strip_coercions(body).clone());
            let final_body = strip_coercions(&collapsed).clone();
            if !is_pure_total_expr(&final_body) {
                return None;
            }
            Some(InlineOpArm {
                param_pat,
                body: final_body,
                is_control: false,
            })
        }
        OpClass::Control => {
            if params.len() != 2 {
                return None;
            }
            let SpecPat::Bind(resume_name) = &params[1].pat else {
                return None;
            };
            let unwrapped = unwrap_single_tail_resume(body, resume_name)?;
            if expr_mentions_local(&unwrapped, resume_name) || !is_pure_total_expr(&unwrapped) {
                return None;
            }
            let (param_pat, final_body) = collapse_param_match(&params[0].pat, unwrapped);
            Some(InlineOpArm {
                param_pat,
                body: final_body,
                is_control: true,
            })
        }
        OpClass::Abort => None,
    }
}

/// Unwraps a body whose every control-flow exit is `resume <expr>` with zero
/// work after `resume` and no other mention of `resume`, allowing general
/// (possibly allocating or calling) expressions inside `<expr>`.
#[must_use]
pub(super) fn unwrap_tail_resume_any(expr: &SpecExpr, resume_name: &str) -> Option<SpecExpr> {
    let unwrapped = unwrap_tail_resume_inner(expr, resume_name, false)?;
    (!expr_mentions_local(&unwrapped, resume_name)).then_some(unwrapped)
}

/// Unwraps a body whose every control-flow exit is `resume <pure_expr>` with zero work after `resume`.
fn unwrap_single_tail_resume(expr: &SpecExpr, resume_name: &str) -> Option<SpecExpr> {
    unwrap_tail_resume_inner(expr, resume_name, true)
}

fn unwrap_tail_resume_inner(
    expr: &SpecExpr,
    resume_name: &str,
    require_pure: bool,
) -> Option<SpecExpr> {
    match &expr.kind {
        SpecExprKind::Box { expr: inner, .. }
        | SpecExprKind::Unbox { expr: inner, .. }
        | SpecExprKind::Lift(inner, _) => {
            unwrap_tail_resume_inner(inner, resume_name, require_pure)
        }
        SpecExprKind::App {
            func,
            arg,
            arg_first: false,
            ..
        } => {
            if is_resume_ref(func, resume_name) {
                Some(strip_coercions(arg).clone())
            } else {
                None
            }
        }
        SpecExprKind::If(cond, t, e) => {
            if expr_mentions_local(cond, resume_name) {
                return None;
            }
            let t_unwrapped = unwrap_tail_resume_inner(t, resume_name, require_pure)?;
            let e_unwrapped = unwrap_tail_resume_inner(e, resume_name, require_pure)?;
            let ty = t_unwrapped.ty.clone().or_else(|| e_unwrapped.ty.clone());
            let rep = t_unwrapped.rep.clone();
            Some(SpecExpr {
                kind: SpecExprKind::If(cond.clone(), Box::new(t_unwrapped), Box::new(e_unwrapped)),
                span: expr.span,
                ty,
                rep,
            })
        }
        SpecExprKind::Block(stmts, tail) => {
            for stmt in stmts {
                if stmt_mentions_local(stmt, resume_name)
                    || (require_pure && !is_pure_total_stmt(stmt))
                {
                    return None;
                }
            }
            let tail_unwrapped = unwrap_tail_resume_inner(tail, resume_name, require_pure)?;
            Some(SpecExpr {
                kind: SpecExprKind::Block(stmts.clone(), Box::new(tail_unwrapped.clone())),
                span: expr.span,
                ty: tail_unwrapped.ty.clone(),
                rep: tail_unwrapped.rep.clone(),
            })
        }
        SpecExprKind::Match(scrut, arms) => {
            if expr_mentions_local(scrut, resume_name) || arms.is_empty() {
                return None;
            }
            let mut new_arms = Vec::with_capacity(arms.len());
            for arm in arms {
                if arm.guard.as_ref().is_some_and(|g| {
                    expr_mentions_local(g, resume_name) || (require_pure && !is_pure_total_expr(g))
                }) {
                    return None;
                }
                let unwrapped_body =
                    unwrap_tail_resume_inner(&arm.body, resume_name, require_pure)?;
                let mut cloned = arm.clone();
                cloned.body = unwrapped_body;
                new_arms.push(cloned);
            }
            let arm_ty = new_arms[0].body.ty.clone();
            let arm_rep = new_arms[0].body.rep.clone();
            Some(SpecExpr {
                kind: SpecExprKind::Match(scrut.clone(), new_arms),
                span: expr.span,
                ty: arm_ty,
                rep: arm_rep,
            })
        }
        _ => None,
    }
}

/// Simplifies synthetic `match $arg with | v -> body` produced by the parser for single-arm handlers.
fn collapse_param_match(outer_pat: &SpecPat, body: SpecExpr) -> (SpecPat, SpecExpr) {
    if let SpecPat::Bind(outer_name) = outer_pat
        && let SpecExprKind::Match(scrut, arms) = &body.kind
        && is_resume_ref(scrut, outer_name)
        && arms.len() == 1
        && arms[0].guard.is_none()
        && matches!(&arms[0].pat, SpecPat::Bind(_) | SpecPat::Wild)
    {
        return (arms[0].pat.clone(), arms[0].body.clone());
    }
    (outer_pat.clone(), body)
}

fn strip_coercions(mut expr: &SpecExpr) -> &SpecExpr {
    loop {
        match &expr.kind {
            SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. }
            | SpecExprKind::Lift(inner, _) => expr = inner,
            _ => return expr,
        }
    }
}

fn is_resume_ref(expr: &SpecExpr, name: &str) -> bool {
    matches!(&strip_coercions(expr).kind, SpecExprKind::Local(n) if n == name)
}

/// Checks that every effect arm in `effects` qualifies for closed pure inline lowering.
pub fn collect_inline_handlers(
    effects: &[SpecHandled],
    span: Span,
) -> Result<BTreeMap<(String, String), InlineOpArm>, CodegenError> {
    let mut map = BTreeMap::new();
    for handled in effects {
        for arm in &handled.operations {
            let Some(inlined) = match_inline_op_arm(arm) else {
                return Err(CodegenError::at(
                    span,
                    format!(
                        "non-inlineable effect handler arm `{}.{}` requires full runtime suspension support",
                        handled.effect, arm.name
                    ),
                ));
            };
            map.insert((handled.effect.clone(), arm.name.clone()), inlined);
        }
    }
    Ok(map)
}

/// Conservatively verifies an expression performs no effects, calls, or allocation.
#[must_use]
pub fn is_pure_total_expr(expr: &SpecExpr) -> bool {
    match &expr.kind {
        SpecExprKind::Lit(_) | SpecExprKind::Local(_) | SpecExprKind::Var(_) => true,
        SpecExprKind::Binary(_, l, r) => is_pure_total_expr(l) && is_pure_total_expr(r),
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::Lift(e, _) => is_pure_total_expr(e),
        SpecExprKind::If(c, t, e) => {
            is_pure_total_expr(c) && is_pure_total_expr(t) && is_pure_total_expr(e)
        }
        SpecExprKind::Block(stmts, tail) => {
            stmts.iter().all(is_pure_total_stmt) && is_pure_total_expr(tail)
        }
        SpecExprKind::Match(scrut, arms) => {
            is_pure_total_expr(scrut)
                && arms.iter().all(|a| {
                    a.guard.as_ref().is_none_or(is_pure_total_expr) && is_pure_total_expr(&a.body)
                })
        }
        SpecExprKind::Tuple(elems) => elems.iter().all(is_pure_total_expr),
        SpecExprKind::FieldOffset { record, .. } => is_pure_total_expr(record),
        _ => false,
    }
}

fn is_pure_total_stmt(stmt: &SpecStmt) -> bool {
    match stmt {
        SpecStmt::Let { value, .. }
        | SpecStmt::Var { value, .. }
        | SpecStmt::Assign(_, value)
        | SpecStmt::Expr(value) => is_pure_total_expr(value),
        SpecStmt::Fun { .. } => false,
    }
}

fn expr_mentions_local(expr: &SpecExpr, name: &str) -> bool {
    match &expr.kind {
        SpecExprKind::Local(n) | SpecExprKind::Var(n) => n == name,
        SpecExprKind::Binary(_, l, r) | SpecExprKind::RecordOverlay(l, r) => {
            expr_mentions_local(l, name) || expr_mentions_local(r, name)
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. } => expr_mentions_local(e, name),
        SpecExprKind::App { func, arg, .. } => {
            expr_mentions_local(func, name) || expr_mentions_local(arg, name)
        }
        SpecExprKind::If(c, t, e) => {
            expr_mentions_local(c, name)
                || expr_mentions_local(t, name)
                || expr_mentions_local(e, name)
        }
        SpecExprKind::Block(stmts, tail) => {
            stmts.iter().any(|s| stmt_mentions_local(s, name)) || expr_mentions_local(tail, name)
        }
        SpecExprKind::Match(scrut, arms) => {
            expr_mentions_local(scrut, name)
                || arms.iter().any(|a| {
                    a.guard
                        .as_ref()
                        .is_some_and(|g| expr_mentions_local(g, name))
                        || expr_mentions_local(&a.body, name)
                })
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) => {
            es.iter().any(|e| expr_mentions_local(e, name))
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            fields.iter().any(|(_, e)| expr_mentions_local(e, name))
        }
        SpecExprKind::Lambda { body, .. } => expr_mentions_local(body, name),
        _ => false,
    }
}

fn stmt_mentions_local(stmt: &SpecStmt, name: &str) -> bool {
    match stmt {
        SpecStmt::Let { value, .. }
        | SpecStmt::Var { value, .. }
        | SpecStmt::Expr(value)
        | SpecStmt::Fun { value, .. } => expr_mentions_local(value, name),
        SpecStmt::Assign(target, value) => target == name || expr_mentions_local(value, name),
    }
}

/// Collects every bound variable name in a [`SpecPat`].
pub fn collect_pat_binders<'a>(pat: &'a SpecPat, out: &mut Vec<&'a str>) {
    match pat {
        SpecPat::Wild | SpecPat::Lit(_) => {}
        SpecPat::Bind(name) => out.push(name.as_str()),
        SpecPat::Tuple(pats) | SpecPat::Con { args: pats, .. } => {
            for p in pats {
                collect_pat_binders(p, out);
            }
        }
        SpecPat::List(items, rest) => {
            for p in items {
                collect_pat_binders(p, out);
            }
            if let Some(r) = rest {
                collect_pat_binders(r, out);
            }
        }
        SpecPat::Record { fields, .. } => {
            for (_, _, p) in fields {
                collect_pat_binders(p, out);
            }
        }
        SpecPat::Or(alts) => {
            if let Some(first) = alts.first() {
                collect_pat_binders(first, out);
            }
        }
        SpecPat::As(inner, name) => {
            collect_pat_binders(inner, out);
            out.push(name.as_str());
        }
    }
}

/// Infers whether a pattern binds a single concrete variable name (`Pat::Bind(name)`).
#[must_use]
pub fn simple_param_name(pat: &SpecPat, fallback_idx: usize) -> String {
    match pat {
        SpecPat::Bind(name) => name.clone(),
        _ => format!("_arg{fallback_idx}"),
    }
}

/// Returns the LLVM type of a tuple or record's fields from its `TypeRef` if monomorphic.
#[must_use]
pub fn aggregate_field_types(
    program: &Program,
    catalog: &mut UnboxedCatalog,
    ty: Option<&TypeRef>,
) -> Option<Vec<LlvmType>> {
    let ty = ty?;
    match &**ty {
        IrType::Tuple(elems) => Some(
            elems
                .iter()
                .map(|t| catalog.resolve_type(program, t))
                .collect(),
        ),
        IrType::Record { fields, .. } => {
            let mut sorted: Vec<(&String, &TypeRef)> = fields.iter().map(|(l, t)| (l, t)).collect();
            sorted.sort_by(|(a, _), (b, _)| flick_ir::cmp_utf16(a, b));
            Some(
                sorted
                    .into_iter()
                    .map(|(_, t)| catalog.resolve_type(program, t))
                    .collect(),
            )
        }
        _ => None,
    }
}
