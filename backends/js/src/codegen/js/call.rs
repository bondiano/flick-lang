//! Applications and the stages they run at: a pure call is a JS call, a
//! Sync one in a generator runs with the fiber's services, a runtime one
//! is `yield*` of its effect.

#[cfg(feature = "release-opt")]
use std::cmp::Ordering;

use flick_pretty::docvec;

use super::Gen;
use super::doc::{After, Before, Form, Head, Js, MULTILINE, YIELD_TEXT, YIELDS, call};
#[cfg(feature = "release-opt")]
use super::names;
#[cfg(feature = "release-opt")]
use crate::codegen::Known;
#[cfg(feature = "release-opt")]
use crate::ir::Param;
use crate::ir::{Expr, ExprKind, Lit, Pat, Stage};
#[cfg(feature = "release-opt")]
use flick_ir::Dict;

/// A resolved release worker call: the callee, leading dictionaries, value
/// arguments, and optional multi-arg callback arities when calling `$u<n>`
/// directly (#1070, #1071).
#[cfg(feature = "release-opt")]
struct WorkerCall<'d, 'e> {
    callee: Js<'d>,
    dicts: &'e [Dict],
    args: Vec<&'e Expr>,
    raw_callbacks: Option<Vec<Option<usize>>>,
}

impl<'d> Gen<'_, 'd> {
    pub(super) fn app(
        &mut self,
        e: &Expr,
        func: &Expr,
        arg: &Expr,
        stage: Stage,
        arg_first: bool,
    ) -> Js<'d> {
        let a = self.a;
        #[cfg(feature = "release-opt")]
        if let Some(value) = self.constructed(e) {
            return value;
        }
        #[cfg(feature = "release-opt")]
        if let Some(value) = self.primitive_sort_or_method(e) {
            return value;
        }
        #[cfg(feature = "release-opt")]
        if let Some(wc) = self.worker_call(e) {
            let owner = self.owner.take();
            let mut js: Vec<Js<'d>> = wc.dicts.iter().map(|d| self.dict(d)).collect();
            let arg_js = match wc.raw_callbacks {
                Some(cbs) => self.ordered_callbacks(&wc.args, &cbs),
                None => self.ordered(&wc.args),
            };
            js.extend(arg_js);
            let js = self.before_sync(stage, owner.is_some(), js);
            let applied = call(a, wc.callee, &js).marked_by(a, mark!(self, e.span));
            if owner.is_none() && stage != Stage::Pure && self.is_sync_foreign(e) {
                return applied;
            }
            return self.staged(stage, owner, applied);
        }
        let owner = self.owner.take();
        let (f, x) = if arg_first {
            let x = self.expr(arg);
            let x = self.spill(x);
            (self.expr(func), x)
        } else {
            let js = self.ordered(&[func, arg]);
            (js[0], js[1])
        };
        let lambda = match &func.kind {
            ExprKind::Lambda { params, .. } => Some(params),
            _ => None,
        };
        // `(fun () -> e) x`, which a composition lowers to: the arrow takes no
        // parameter, so its call passes none; the argument still runs first
        let nullary = lambda.is_some_and(|params| {
            matches!(params.first().map(|p| &p.pat), Some(Pat::Lit(Lit::Unit)))
        });
        let operands = if nullary {
            if x.atom().is_none() {
                let ran = self.expr_stmt(x);
                self.buf.push(ran);
            }
            vec![f]
        } else {
            vec![f, x]
        };
        let mut operands = self.before_sync(stage, owner.is_some(), operands);
        let f = operands.remove(0);
        // `(x) => (y)` ends with `)` too, yet needs parentheses to be called
        let f = if f.atom().is_some() || f.form == Form::Call {
            f
        } else {
            // TypeScript types any other inline callee itself, and a `() =>`
            // in it, as in a conditional of arrows, refuses the argument
            let (open, close) = if self.options.typescript() && lambda.is_none() {
                ("((", ") as any)")
            } else {
                ("(", ")")
            };
            let doc = docvec![a, open, f.at(a, Before::Delimiter, After::Delimiter), close];
            Js::code(doc, f.after_paren(), &[f])
        };
        let applied = call(a, f, &operands)
            .call()
            .marked_by(a, mark!(self, e.span));
        #[cfg(feature = "release-opt")]
        if owner.is_none() && stage != Stage::Pure && self.is_sync_foreign(e) {
            return applied;
        }
        self.staged(stage, owner, applied)
    }

    #[cfg(feature = "release-opt")]
    fn is_sync_foreign(&self, e: &Expr) -> bool {
        if !self.kernel || !self.options.release {
            return false;
        }
        let Some(sync_foreigns) = self.options.sync_foreigns else {
            return false;
        };
        let mut arity = 0usize;
        let mut head = e;
        while let ExprKind::App { func, .. } = &head.kind {
            arity += 1;
            head = func;
        }
        let (dicts, target) = match &head.kind {
            ExprKind::Dicts(inner, ds) => (ds.len(), &**inner),
            _ => (0, head),
        };
        let ExprKind::Global { module, name, .. } = &target.kind else {
            return false;
        };
        sync_foreigns
            .get(&(module.clone(), name.clone()))
            .is_some_and(|&(d, a)| d == dicts && a == arity)
    }

    /// The operands of a Sync call in a generator as constants when one
    /// yields: `$rt.sync` wraps the call in an arrow, where `yield*` is
    /// not allowed.
    fn before_sync(&mut self, stage: Stage, within: bool, js: Vec<Js<'d>>) -> Vec<Js<'d>> {
        let wrapped = if self.kernel {
            within
        } else {
            stage == Stage::Sync
        };
        if !wrapped || !self.generator || !js.iter().any(|j| j.flags & YIELD_TEXT != 0) {
            return js;
        }
        js.into_iter().map(|j| self.spill(j)).collect()
    }

    /// The JS call `applied` of `stage` made at the current stage: a Sync
    /// one in a generator runs with the fiber's services.
    fn staged(&mut self, stage: Stage, owner: Option<String>, applied: Js<'d>) -> Js<'d> {
        if self.kernel {
            return if stage == Stage::Pure {
                applied
            } else {
                self.run(owner, applied)
            };
        }
        match stage {
            Stage::Sync if self.generator => {
                let sync = self.rt("sync");
                let effect = call(self.a, sync, &[self.thunk(applied)]);
                self.yield_star(effect)
            }
            Stage::Pure | Stage::Sync => applied,
            Stage::Runtime => self.run(owner, applied),
        }
    }

    /// `(yield* effect)`.
    pub(super) fn yield_star(&self, effect: Js<'d>) -> Js<'d> {
        let a = self.a;
        let doc = docvec![a, "yield* ", effect.at(a, Before::Other, After::Delimiter)];
        // release runs a lone one without a generator
        let alone = effect.flags & (YIELDS | MULTILINE) == 0;
        Js {
            effect: alone.then(|| (effect.at(a, Before::Arrow, After::Delimiter), effect.flags)),
            ..Js::code(doc, Head::Ident, &[effect])
                .with(YIELD_TEXT | YIELDS)
                .in_parens()
        }
    }

    /// Runs the effect `js`, in `owner` when a `Within` gave one: in a
    /// generator with `yield*`, in a Sync stage at once with the services
    /// of the context.
    pub(super) fn run(&mut self, owner: Option<String>, js: Js<'d>) -> Js<'d> {
        if self.kernel {
            return self.kernel_run(owner, js);
        }
        let js = match owner {
            Some(owner) => {
                let within = self.rt("within");
                call(self.a, within, &[self.leaf(&owner), js])
            }
            None => js,
        };
        if self.generator {
            self.yield_star(js)
        } else {
            assert!(
                self.sync,
                "a runtime call runs inside a runtime or Sync stage"
            );
            let run_in = self.rt("runIn");
            call(self.a, run_in, &[js])
        }
    }

    /// The constant of `method` of `dict`, a canonical instance whose
    /// method is emitted on its own: given the dictionaries of its context.
    /// In release, a closed application to context dictionaries is hoisted once
    /// per module (#1071).
    #[cfg(feature = "release-opt")]
    pub(super) fn direct_method(&mut self, dict: &Dict, method: &str) -> Option<Js<'d>> {
        let Dict::Instance { module, name, args } = dict else {
            return None;
        };
        let constant = if module == self.module {
            let constant = self.direct.get(&(name.clone(), method.to_owned()))?;
            self.leaf(constant)
        } else {
            let constant = format!("{}${method}", names::instance(name));
            self.options
                .is_direct(module, name, method)
                .then(|| self.global(module, &constant))?
        };
        if args.is_empty() {
            return Some(constant);
        }
        if self.options.release && super::decl::is_closed_dict(dict) {
            return Some(self.hoisted_direct_method(module, name, method, dict, args, constant));
        }
        let args: Vec<Js<'d>> = args.iter().map(|d| self.dict(d)).collect();
        Some(call(self.a, constant, &args))
    }

    /// A known full application of a function with a worker, its value stages
    /// before the last pure and none evaluating its argument first (#1070, #1071).
    #[cfg(feature = "release-opt")]
    fn worker_call<'e>(&mut self, e: &'e Expr) -> Option<WorkerCall<'d, 'e>> {
        let mut args = Vec::new();
        let mut head = e;
        let mut last = true;
        while let ExprKind::App {
            func,
            arg,
            stage,
            arg_first: false,
        } = &head.kind
        {
            if *stage == Stage::Runtime && !last {
                return None;
            }
            last = false;
            args.push(&**arg);
            head = func;
        }
        args.reverse();
        let (dicts, target) = match &head.kind {
            ExprKind::Dicts(inner, ds) => (ds.as_slice(), &**inner),
            _ => (&[][..], head),
        };
        #[cfg(feature = "release-opt")]
        if dicts.is_empty()
            && let ExprKind::Local(name) = &target.kind
            && let Some(&arity) = self.local_uncurried.get(name)
            && args.len() == arity
        {
            return Some(WorkerCall {
                callee: self.leaf(&names::ident(name)),
                dicts,
                args,
                raw_callbacks: None,
            });
        }
        let ExprKind::Global { module, name, .. } = &target.kind else {
            return None;
        };
        if dicts.is_empty()
            && self.options.release
            && let Some((callee, cbs)) = self.raw_callback_target(module, name, &args)
        {
            return Some(WorkerCall {
                callee,
                dicts,
                args,
                raw_callbacks: Some(cbs),
            });
        }
        if module != self.module {
            let w = self
                .options
                .worker(module, name)
                .filter(|w| w.dicts == dicts.len() && w.arity == args.len())?;
            let worker = self.global(module, &format!("{}${}", names::ident(name), w.total()));
            return Some(WorkerCall {
                callee: worker,
                dicts,
                args,
                raw_callbacks: None,
            });
        }
        if dicts.is_empty()
            && let Some((arity, alias)) = self.direct_foreigns.get(name)
        {
            return (args.len() == *arity).then(|| WorkerCall {
                callee: self.leaf(alias),
                dicts,
                args,
                raw_callbacks: None,
            });
        }
        let (d, arity, _) = *self.workers.get(name)?;
        (d == dicts.len() && arity == args.len()).then(|| {
            let worker = self.leaf(&format!("{}${}", names::ident(name), d + arity));
            WorkerCall {
                callee: worker,
                dicts,
                args,
                raw_callbacks: None,
            }
        })
    }

    /// When every multi-argument pure callback in `args` is a pure-stage lambda
    /// of the callback's arity, returns the uncurried-callback callee (`$f_name`
    /// in-module or `name$u<n>` cross-module) and callback arity mask (#1070).
    #[cfg(feature = "release-opt")]
    fn raw_callback_target(
        &mut self,
        module: &str,
        name: &str,
        args: &[&Expr],
    ) -> Option<(Js<'d>, Vec<Option<usize>>)> {
        if self.options.typescript() {
            return None;
        }
        if module == self.module {
            let (arity, alias, cbs) = self.callback_foreigns.get(name)?;
            if *arity != args.len() || !all_callbacks_uncurriable(args, cbs) {
                return None;
            }
            return Some((self.leaf(alias), cbs.clone()));
        }
        let w = self
            .options
            .worker(module, name)
            .filter(|w| w.dicts == 0 && w.arity == args.len())?;
        let cbs = w.raw_callbacks.as_ref()?;
        if !all_callbacks_uncurriable(args, cbs) {
            return None;
        }
        let callee = self.global(module, &format!("{}$u{}", names::ident(name), w.arity));
        Some((callee, cbs.clone()))
    }

    /// Evaluates `args` left to right, emitting multi-arg pure callback lambdas
    /// uncurried to their JS arity (#1070).
    #[cfg(feature = "release-opt")]
    fn ordered_callbacks(&mut self, args: &[&Expr], cbs: &[Option<usize>]) -> Vec<Js<'d>> {
        let mut out: Vec<Js<'d>> = Vec::new();
        for (i, &arg) in args.iter().enumerate() {
            let mark = self.buf.len();
            let js = match cbs.get(i).copied().flatten() {
                Some(n) if n >= 2 => {
                    let (params, body) =
                        uncurriable_lambda(arg, n).expect("verified uncurriable callback");
                    self.lambda(&params, body, None, true)
                }
                _ => self.expr(arg),
            };
            if self.buf.len() > mark {
                let mut spills = Vec::new();
                for prev in &mut out {
                    if !self.is_stable_expr(*prev) {
                        let t = self.temp();
                        spills.push(self.constant(&t, *prev));
                        *prev = self.leaf(&t);
                    }
                }
                self.buf.splice(mark..mark, spills);
            }
            out.push(js);
        }
        out
    }
}

#[cfg(feature = "release-opt")]
#[derive(Clone, Copy)]
pub(super) enum DirectGet<'e> {
    List {
        idx: &'e Expr,
        src: &'e Expr,
        piped: bool,
    },
    StringCode {
        idx: &'e Expr,
        src: &'e Expr,
        piped: bool,
    },
}

#[cfg(feature = "release-opt")]
pub(super) fn list_range_call<'e>(
    e: &'e Expr,
    lang: &Known<'_>,
) -> Option<(&'e Expr, &'e Expr, bool)> {
    let (head, args, piped) = pure_call_parts(e, lang)?;
    let (ExprKind::Global { module, name, .. }, [from, until]) = (&head.kind, args.as_slice())
    else {
        return None;
    };
    (matches!(module.as_str(), "List.Core" | "List") && name == "range")
        .then_some((from, until, piped))
}

#[cfg(feature = "release-opt")]
pub(super) fn list_zip_call<'e>(
    e: &'e Expr,
    lang: &Known<'_>,
) -> Option<(&'e Expr, &'e Expr, bool)> {
    let (head, args, piped) = pure_call_parts(e, lang)?;
    let (ExprKind::Global { module, name, .. }, [left, right]) = (&head.kind, args.as_slice())
    else {
        return None;
    };
    (matches!(module.as_str(), "List.Core" | "List") && name == "zip")
        .then_some((left, right, piped))
}

#[cfg(feature = "release-opt")]
pub(super) fn direct_get_call<'e>(e: &'e Expr, lang: &Known<'_>) -> Option<DirectGet<'e>> {
    let (head, args, piped) = pure_call_parts(e, lang)?;
    let (ExprKind::Global { module, name, .. }, [idx, src]) = (&head.kind, args.as_slice()) else {
        return None;
    };
    if matches!(module.as_str(), "List.Core" | "List") && name == "get" {
        return Some(DirectGet::List { idx, src, piped });
    }
    if module == "String" && name == "char_code_at" {
        return Some(DirectGet::StringCode { idx, src, piped });
    }
    None
}

/// The head, arguments and pipe of a pure call, unless its head is a global
/// of one of the program's own modules: every fast path knows built-in
/// functions by their module and name, and an own module of a built-in name,
/// as a project's `List` without `std`, is ordinary code.
#[cfg(feature = "release-opt")]
pub(super) fn pure_call_parts<'e>(
    e: &'e Expr,
    lang: &Known<'_>,
) -> Option<(&'e Expr, Vec<&'e Expr>, bool)> {
    let (mut head, mut piped_arg) = (e, None);
    if let ExprKind::App {
        func,
        arg,
        stage: Stage::Pure,
        arg_first: true,
    } = &e.kind
    {
        head = func;
        piped_arg = Some(&**arg);
    }
    let mut args = Vec::new();
    while let ExprKind::App {
        func,
        arg,
        stage: Stage::Pure,
        arg_first: false,
    } = &head.kind
    {
        args.push(&**arg);
        head = func;
    }
    args.reverse();
    let piped = piped_arg.is_some();
    if let Some(a) = piped_arg {
        args.push(a);
    }
    let callee = match &head.kind {
        ExprKind::Dicts(inner, _) => inner,
        _ => head,
    };
    if let ExprKind::Global { module, .. } = &callee.kind
        && !lang.builtin(module)
    {
        return None;
    }
    (!args.is_empty()).then_some((head, args, piped))
}

/// Whether every multi-argument pure callback position in `args` is a pure
/// lambda of at least the callback's arity (#1070).
#[cfg(feature = "release-opt")]
fn all_callbacks_uncurriable(args: &[&Expr], cbs: &[Option<usize>]) -> bool {
    if args.len() != cbs.len() {
        return false;
    }
    args.iter().zip(cbs).all(|(arg, cb)| match cb {
        Some(n) if *n >= 2 => uncurriable_lambda(arg, *n).is_some(),
        _ => true,
    })
}

/// Extracts `n` leading pure parameters and the body of `e` when `e` is a
/// lambda (or nested lambdas with nothing between them) taking `n` pure stages
/// (#1070). Returns `None` if any stage computes between parameters or is not pure.
#[cfg(feature = "release-opt")]
pub(super) fn uncurriable_lambda(mut e: &Expr, n: usize) -> Option<(Vec<Param>, &Expr)> {
    let mut collected = Vec::with_capacity(n);
    while collected.len() < n {
        let ExprKind::Lambda { params, body } = &e.kind else {
            return None;
        };
        let need = n - collected.len();
        match params.len().cmp(&need) {
            Ordering::Less => {
                if params.iter().any(|p| p.stage != Stage::Pure) {
                    return None;
                }
                collected.extend(params.iter().cloned());
                e = body;
            }
            Ordering::Equal => {
                if params.iter().any(|p| p.stage != Stage::Pure) {
                    return None;
                }
                collected.extend(params.iter().cloned());
                return Some((collected, body));
            }
            Ordering::Greater => {
                // More parameters than the callback arity: keep the adapter so the
                // remaining stages stay curried without allocating an intermediate AST.
                return None;
            }
        }
    }
    Some((collected, e))
}
