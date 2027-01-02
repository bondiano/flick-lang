//! Whether a `Program` holds together: what a plugin's pass or optimization
//! over the IR gives back is checked before the compiler uses it.
//!
//! Checks both form (unique modules, bound locals and variables, valid globals
//! and loop exits, spans in files of the build, owner evidence) and types
//! (well-formed IR types, type argument arity, agreement of layout-relevant
//! annotations across constructors, binders, calls, literals and results).
//! Missing (`None` / empty) type annotations stay valid for erased paths.

mod agree;
mod checker;
mod decls;
mod exprs;
mod items;
mod ownership;
mod ownership_safety;
mod part;
mod patterns;
mod records;
mod scheme;
mod storage;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod typed_tests;

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use crate::{
    Expr, ExprKind, FileId, FileMap, Handler, Pat, Program, ProgramView, Span, Stage, Stmt,
    TypeRef, is_name,
};
pub use checker::ModuleChecker;
use decls::TypeIndex;
use part::Part;

/// What is wrong with `program`, in order: module/form errors and type
/// well-formedness or consistency errors.
pub fn validate(
    program: &Program,
    external: &dyn Fn(&str) -> bool,
    files: &BTreeSet<FileId>,
) -> Vec<String> {
    validate_view(&program.as_view(), external, files)
}

/// Same structural and type validation as [`validate`], directly over a
/// borrowed [`ProgramView`] with per-module span remapping.
pub fn validate_view(
    program: &ProgramView<'_>,
    external: &dyn Fn(&str) -> bool,
    files: &BTreeSet<FileId>,
) -> Vec<String> {
    let checker = ModuleChecker::new(program, external);
    let mut problems = Vec::new();
    let mut seen = BTreeSet::new();
    for (at, view) in program.modules.iter().enumerate() {
        let name = view.module.name();
        if !seen.insert(name) {
            problems.push(format!("module `{name}` is there twice"));
        }
        problems.extend(checker.module(at, external, files));
    }
    problems
}

/// Invocation operands must be captured before installing contextual evidence.
fn evidence_invocation(invocation: &Expr) -> bool {
    let evaluated = |e: &Expr| matches!(e.kind, ExprKind::Local(_) | ExprKind::Lit(_));
    match &invocation.kind {
        ExprKind::App {
            func, arg, stage, ..
        } => *stage != Stage::Pure && evaluated(func) && evaluated(arg),
        ExprKind::Await(task) => evaluated(task),
        _ => false,
    }
}

struct LocalBinding {
    name: String,
    ty: Option<TypeRef>,
    /// Non-empty when bound by a polymorphic local `Stmt::Fun`.
    type_params: Vec<String>,
}

struct Validator<'p> {
    modules: &'p BTreeSet<&'p str>,
    external: &'p dyn Fn(&str) -> bool,
    files: &'p BTreeSet<FileId>,
    file_map: &'p FileMap,
    types: &'p TypeIndex<'p>,
    module: &'p str,
    /// The locals in scope, innermost last.
    scope: Vec<String>,
    /// The names `Var` binds, of every block entered; a name is a variable
    /// where its innermost binder in `scope` is one.
    vars: Vec<String>,
    /// Typed local bindings in scope, parallel to `scope`.
    local_types: Vec<LocalBinding>,
    /// Typed `Var` bindings in scope, parallel to `vars`.
    var_types: Vec<(String, Option<TypeRef>)>,
    loops: Vec<String>,
    storage_regions: Vec<String>,
    storage_lambda_entry: bool,
    storage_param_regions: Vec<String>,
    /// Depth inside match arms on indexed (GADT) constructors where rigid
    /// type variables may be refined by local equalities.
    gadt_depth: usize,
    problems: Vec<String>,
    /// The part that is held to more, if there is one.
    part: Option<Part<'p>>,
}

impl Validator<'_> {
    fn span(&mut self, span: Span) {
        let file = self.file_map.map(span.file);
        if self.part.is_none() && !self.files.contains(&file) {
            let module = self.module;
            self.problems.push(format!(
                "a span of `{module}` is in no file of the build: {file:?}"
            ));
        }
    }

    fn push_local(&mut self, name: String, ty: Option<TypeRef>, type_params: Vec<String>) {
        self.check_name(&name);
        self.push_known(name, ty, type_params);
    }

    fn check_name(&mut self, name: &str) {
        if !is_name(name) {
            let module = self.module;
            self.problems
                .push(format!("`{module}` binds `{name}`, which is no name"));
        }
    }

    /// Also for a dictionary, whose name is its constraint.
    fn push_known(&mut self, name: String, ty: Option<TypeRef>, type_params: Vec<String>) {
        self.scope.push(name.clone());
        self.local_types.push(LocalBinding {
            name,
            ty,
            type_params,
        });
    }

    fn push_pat(&mut self, pat: &Pat, binder_types: &[(String, TypeRef)]) {
        let map: BTreeMap<&str, &TypeRef> =
            binder_types.iter().map(|(n, t)| (n.as_str(), t)).collect();
        let mut names = Vec::new();
        bind(pat, &mut names);
        for name in names {
            let ty = map.get(name.as_str()).copied().cloned();
            self.push_local(name, ty, Vec::new());
        }
    }

    /// `body` with `names` bound around it (untyped dictionary binders).
    fn within(&mut self, names: &[String], body: &Expr) {
        let mark = self.scope.len();
        for name in names {
            self.push_known(name.clone(), None, Vec::new());
        }
        self.expr(body);
        self.scope.truncate(mark);
        self.local_types.truncate(mark);
    }

    fn used(&mut self, name: &str) {
        if !self.scope.iter().any(|s| s == name) {
            let module = self.module;
            self.problems.push(format!(
                "`{module}` uses the local `{name}`, which nothing binds there"
            ));
        }
    }

    /// A read or an assignment of `name`, whose binders in scope are `Var`s.
    fn variable(&mut self, name: &str, what: &str) {
        let binders = self.scope.iter().filter(|s| *s == name).count();
        let vars = self.vars.iter().filter(|s| *s == name).count();
        if binders == 0 || binders != vars {
            let module = self.module;
            self.problems.push(format!(
                "`{module}` {what} `{name}`, which is not a variable in scope there"
            ));
        }
    }

    fn loop_exit(&mut self, id: &str, value: Option<&Expr>) {
        if !self.loops.iter().any(|loop_id| loop_id == id) {
            self.problems.push(format!("exit targets no loop: `{id}`"));
        }
        if let Some(value) = value {
            self.expr(value);
        }
    }

    fn control_loop(&mut self, id: &str, condition: Option<&Expr>, body: &Expr) {
        self.loops.push(id.to_owned());
        if let Some(condition) = condition {
            self.expr(condition);
        }
        self.expr(body);
        self.loops.pop();
    }

    #[allow(clippy::too_many_lines)]
    fn expr(&mut self, e: &Expr) {
        let part = self.enters_part(e);
        self.span(e.span);
        let storage_lambda_entry = mem::take(&mut self.storage_lambda_entry);
        let storage_param_regions = mem::take(&mut self.storage_param_regions);
        if let Some(ty) = &e.ty {
            self.check_type_wf(ty, None);
        }
        let (mark, vars) = (self.scope.len(), self.vars.len());
        match &e.kind {
            ExprKind::Storage(storage) => {
                self.check_storage(e, storage, storage_lambda_entry, &storage_param_regions);
            }
            ExprKind::ControlLoop {
                id,
                condition,
                body,
                ..
            } => {
                self.control_loop(id, condition.as_deref(), body);
            }
            ExprKind::LoopExit { id, value } => self.loop_exit(id, value.as_deref()),
            ExprKind::Local(name) => {
                self.used(name);
                self.check_local_use(name, e.ty.as_ref());
            }
            ExprKind::Var(name) => {
                self.variable(name, "reads");
                self.check_var_use(name, e.ty.as_ref());
            }
            ExprKind::Global {
                module,
                name,
                type_args,
            } => {
                if !self.modules.contains(module.as_str()) && !(self.external)(module) {
                    let here = self.module;
                    self.problems
                        .push(format!("`{here}` uses `{module}`, a module of no build"));
                }
                self.check_global_use(module, name, type_args, e.ty.as_ref());
            }
            ExprKind::Method { type_args, .. } => {
                for a in type_args {
                    self.check_type_wf_arg(a, None);
                }
            }
            ExprKind::Con(c) => {
                self.check_con_use(c, e.ty.as_ref());
            }
            ExprKind::Within(name, inner) => {
                self.used(name);
                self.expr(inner);
            }
            ExprKind::WithOwnerEvidence(owner, invocation) => {
                if !evidence_invocation(invocation) {
                    self.problems.push(
                        "owner evidence requires an immediate non-pure call or await with evaluated operands".into(),
                    );
                }
                self.expr(owner);
                self.expr(invocation);
            }
            ExprKind::Abstract(names, inner) => self.within(names, inner),
            ExprKind::Lambda { params, body } => {
                if params.is_empty() {
                    let module = self.module;
                    self.problems
                        .push(format!("`{module}` has a function that takes no argument"));
                }
                for p in params {
                    if let Some(ty) = &p.ty {
                        self.check_type_wf(ty, None);
                    }
                    self.check_pat_binders(&p.pat, &p.binder_types, p.ty.as_ref());
                    if p.binder_types.is_empty()
                        && let Pat::Bind(name) = &p.pat
                    {
                        self.push_local(name.clone(), p.ty.clone(), Vec::new());
                    } else {
                        self.push_pat(&p.pat, &p.binder_types);
                    }
                }
                // a local arrow is Sync, or a runtime arrow when it may fail
                // or needs other services beside its region
                self.storage_lambda_entry = params.last().is_some_and(|p| p.stage != Stage::Pure);
                if !self.storage_lambda_entry
                    && params.last().is_some_and(|p| p.stage == Stage::Pure)
                {
                    for p in params {
                        if let Some(ty) = &p.ty {
                            storage::collect_local_regions(ty, &mut self.storage_param_regions);
                        }
                    }
                }
                self.expr(body);
                self.check_lambda(params, body, e.ty.as_ref());
            }
            ExprKind::Each {
                pat,
                binder_types,
                source,
                body,
                stop,
            } => {
                if let Some(stop) = stop {
                    self.expr(stop);
                }
                self.expr(source);
                self.check_pat_binders(pat, binder_types, None);
                self.push_pat(pat, binder_types);
                self.expr(body);
            }
            ExprKind::Match(scrutinee, arms) => {
                self.expr(scrutinee);
                let scrut_ty = self.effective_expr_type(scrutinee);
                for arm in arms {
                    self.arm(
                        &arm.pat,
                        &arm.binder_types,
                        arm.guard.as_ref(),
                        &arm.body,
                        scrut_ty.as_ref(),
                        e.ty.as_ref(),
                    );
                }
            }
            ExprKind::Block(stmts, result) => {
                // a group of local functions may call one another
                for stmt in stmts {
                    if let Stmt::Fun {
                        name,
                        rec: true,
                        type_params,
                        ty,
                        ..
                    } = stmt
                    {
                        self.push_local(name.clone(), ty.clone(), type_params.clone());
                    }
                }
                for stmt in stmts {
                    match stmt {
                        Stmt::Let {
                            pat,
                            binder_types,
                            value,
                        } => {
                            self.expr(value);
                            let val_ty = self.effective_expr_type(value);
                            self.check_pat_binders(pat, binder_types, val_ty.as_ref());
                            if binder_types.is_empty()
                                && let Pat::Bind(name) = pat
                            {
                                self.push_local(name.clone(), val_ty, Vec::new());
                            } else {
                                self.push_pat(pat, binder_types);
                            }
                        }
                        Stmt::Var { name, ty, value } => {
                            if let Some(ty) = ty {
                                self.check_type_wf(ty, None);
                            }
                            self.expr(value);
                            let val_ty = self.effective_expr_type(value);
                            let effective = ty.clone().or_else(|| val_ty.clone());
                            if let (Some(decl), Some(actual)) = (ty, &val_ty) {
                                self.expect_agree(
                                    decl,
                                    actual,
                                    &format!("variable `{name}` initializer"),
                                );
                            }
                            self.push_local(name.clone(), effective.clone(), Vec::new());
                            self.vars.push(name.clone());
                            self.var_types.push((name.clone(), effective));
                        }
                        Stmt::Assign(name, value) => {
                            self.expr(value);
                            self.variable(name, "assigns");
                            self.check_assign(name, value);
                        }
                        Stmt::Fun {
                            name,
                            type_params,
                            dicts,
                            dict_constraints,
                            ty,
                            value,
                            ..
                        } => {
                            self.check_fun_stmt(
                                name,
                                type_params,
                                dicts,
                                dict_constraints,
                                ty.as_ref(),
                                value,
                            );
                            self.within(dicts, value);
                            self.push_local(
                                name.clone(),
                                ty.clone().or_else(|| value.ty.clone()),
                                type_params.clone(),
                            );
                        }
                        Stmt::Expr(value) => self.expr(value),
                    }
                }
                self.expr(result);
                if let (Some(bt), Some(rt)) = (&e.ty, self.effective_expr_type(result)) {
                    self.expect_agree(bt, &rt, "block result");
                }
            }
            ExprKind::Handle(handler) => self.handler(handler, e.ty.as_ref()),
            _ => {
                e.each_child(&mut |child| self.expr(child));
                self.check_expr_consistency(e);
            }
        }
        if self.in_part() {
            self.check_new(e);
        }
        if part {
            self.leaves_part();
        }
        self.scope.truncate(mark);
        self.local_types.truncate(mark);
        self.vars.truncate(vars);
        self.var_types.truncate(vars);
    }

    fn arm(
        &mut self,
        pat: &Pat,
        binder_types: &[(String, TypeRef)],
        guard: Option<&Expr>,
        body: &Expr,
        scrutinee_ty: Option<&TypeRef>,
        match_ty: Option<&TypeRef>,
    ) {
        let mark = self.scope.len();
        let is_gadt = self.pat_is_gadt(pat) && !self.in_part();
        if is_gadt {
            self.gadt_depth += 1;
        }
        self.check_pat_binders(pat, binder_types, scrutinee_ty);
        self.push_pat(pat, binder_types);
        if let Some(guard) = guard {
            self.expr(guard);
            if let Some(gt) = self.effective_expr_type(guard) {
                self.check_bool(&gt, "match guard");
            }
        }
        self.expr(body);
        if let (Some(mt), Some(bt)) = (match_ty, self.effective_expr_type(body)) {
            self.expect_agree(mt, &bt, "match arm body");
        }
        if is_gadt {
            self.gadt_depth -= 1;
        }
        self.scope.truncate(mark);
        self.local_types.truncate(mark);
    }

    fn handler(&mut self, handler: &Handler, ty: Option<&TypeRef>) {
        for handled in &handler.effects {
            for op in &handled.operations {
                self.expr(&op.function);
            }
        }
        self.expr(&handler.body);
        if let Some(ret) = &handler.ret {
            self.expr(ret);
        }
        let error = self.in_part().then(|| self.error_type());
        for arm in &handler.errors {
            self.arm(
                &arm.pat,
                &arm.binder_types,
                arm.guard.as_ref(),
                &arm.body,
                error.as_ref(),
                ty.filter(|_| error.is_some()),
            );
        }
    }
}

/// Pushes the names `pat` binds onto `scope`.
pub(super) fn bind(pat: &Pat, scope: &mut Vec<String>) {
    match pat {
        Pat::Bind(name) => scope.push(name.clone()),
        Pat::Tuple(items) | Pat::Con(_, items) => {
            for p in items {
                bind(p, scope);
            }
        }
        Pat::Or(alternatives) => {
            let common = alternatives
                .iter()
                .fold(None, |common: Option<BTreeSet<String>>, p| {
                    let mut names = Vec::new();
                    bind(p, &mut names);
                    let names: BTreeSet<_> = names.into_iter().collect();
                    Some(match common {
                        Some(common) => common.intersection(&names).cloned().collect(),
                        None => names,
                    })
                });
            scope.extend(common.into_iter().flatten());
        }
        Pat::List(items, rest) => {
            for p in items {
                bind(p, scope);
            }
            if let Some(rest) = rest {
                bind(rest, scope);
            }
        }
        Pat::Record(fields) => fields.iter().for_each(|(_, p)| bind(p, scope)),
        Pat::As(inner, name) => {
            bind(inner, scope);
            scope.push(name.clone());
        }
        Pat::Wild | Pat::Lit(_) => {}
    }
}
