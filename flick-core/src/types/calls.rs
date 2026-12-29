//! Names, application and operators. Operators are fixed: arithmetic on the
//! numeric types, `++` on `String` or `List`, comparisons on the numeric
//! types and `String`; operands never mix types or coerce.

#[cfg(test)]
mod suggestions;

use std::mem;

use super::call_args::applied_where_written;
use super::ownership::{ActiveBorrow, ForeignLoan};
use super::stub::StubHint;
use super::ty::{Effects, Type};
use super::typing::{Ref, range};
use super::{Checker, Domain, Local, Operator};
use crate::diagnostics::suggest::{MAX_SUGGESTIONS, closest_all};
use crate::diagnostics::{Diagnostic, codes};
use crate::iface::Namespace;
use crate::sort::sort_strings;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::lang::{self, Lang};

impl Checker<'_> {
    /// Binds `name`, written at `at`, to `ty`.
    pub fn push_local(&mut self, name: &str, at: u32, ty: Type) {
        self.cx.locals.push(Local {
            name: name.to_owned(),
            at: Some(at),
            generated: at >= self.generated,
            ty,
            rec: None,
            binding: super::mutation::Binding::Other,
        });
    }

    /// The type of a value or constructor reference, instantiated.
    pub fn name(&mut self, node: &Node) -> Type {
        let mut ty = self.name_type(node);
        self.attach_provides(node, &mut ty);
        let declared = self.gadt.declared.take();
        let ty = self.value_bound(ty);
        let ty = if matches!(self.typing.names.get(&node.range()), Some(Ref::Local)) {
            ty
        } else {
            self.lend_or_drop(node, &ty);
            Type::Bounded {
                ty: Box::new(ty),
                captures: Box::new(Type::empty_row()),
            }
        };
        match declared {
            Some(declared) => self.note_refined(range(self.span(node)), &ty, &declared),
            None => self.note_type(self.span(node), &ty),
        }
        ty
    }

    fn name_type(&mut self, node: &Node) -> Type {
        let tokens: Vec<_> = node.child_tokens().filter(|t| t.kind != K::Dot).collect();
        let parts: Vec<&str> = tokens.iter().map(|t| t.text(self.text)).collect();
        let Some((&name, qualifier)) = parts.split_last() else {
            return Type::Error;
        };
        let span = self.span(node);
        // a companion `T$schema` of generated code is a value, its token one
        let namespace = if tokens.last().is_some_and(|t| t.kind == K::Con) {
            Namespace::Constructor
        } else {
            Namespace::Value
        };
        if !qualifier.is_empty() {
            let qualifier = qualifier.join(".");
            if namespace == Namespace::Value
                && let Some(lemma) = self.imported_lemma(&qualifier, name, span)
            {
                return lemma;
            }
            return self.qualified(&qualifier, namespace, name, span);
        }
        if namespace == Namespace::Value
            && let Some(i) = (self.cx.locals.iter())
                .rposition(|l| l.name == name && l.generated == (span.start >= self.generated))
        {
            self.record_name(span, Ref::Local);
            if let Some(at) = self.cx.locals[i].at {
                if span.start < self.generated {
                    let end = at + u32::try_from(name.len()).expect("source fits in u32");
                    self.typing
                        .binders
                        .insert((span.start, span.end), (at, end));
                }
                if self.cx.locals[i].binding == super::mutation::Binding::Mut {
                    self.proof_note_mut_read(node.range(), at);
                }
            }
            self.gadt.declared = self.declared_local(i);
            return self.use_local(i, span);
        }
        if namespace == Namespace::Value
            && self.cx.proof.is_some()
            && let Some(ty) = self.proof_rule(name, range(span))
        {
            return ty;
        }
        if let Some(module) = self.opened_with(namespace, name) {
            return self.qualified(&module, namespace, name, span);
        }
        match self.env.find(namespace, name) {
            super::env::Found::Entity(entity) => {
                let (mut ty, type_args) =
                    if entity.module == self.env.module && namespace == Namespace::Value {
                        self.top_value_args(name, span)
                    } else {
                        let scheme = self.env.value(&entity).cloned();
                        scheme.map_or((Type::Error, Vec::new()), |s| {
                            let live = self.live_scheme(&s);
                            self.instantiate_args(&live, span)
                        })
                    };
                self.record_entity_args(&entity, &mut ty, type_args, span);
                ty
            }
            super::env::Found::Unknown => {
                self.cx.trusted = true;
                Type::Error
            }
            super::env::Found::Missing if namespace == Namespace::Constructor => {
                if let super::env::Found::Entity(e) = self.env.find(Namespace::Type, name) {
                    self.record_name(span, Ref::ServiceTag(format!("{}.{}", e.module, e.name)));
                }
                self.service_tag(name, span).unwrap_or_else(|| {
                    self.error_guess(
                        codes::T001,
                        span,
                        format!("cannot find constructor `{name}`"),
                        |this| {
                            closest_all(name, this.env.names(namespace))
                                .map(str::to_owned)
                                .collect()
                        },
                    );
                    Type::Error
                })
            }
            super::env::Found::Missing => self.missing_name_error(namespace, name, span),
        }
    }

    fn missing_name_error(&mut self, namespace: Namespace, name: &str, span: Span) -> Type {
        if let Some(value) = name.strip_suffix("$server") {
            self.not_a_server_fn(value, span);
            return Type::Error;
        }
        if name == "resume" && self.cx.catch_arm > 0 {
            self.error(
                codes::T001,
                span,
                "cannot find value `resume`: `catch` handles typed errors only; `resume` is only available in `control` operation arms of `try … with`",
            );
            return Type::Error;
        }
        let what = match namespace {
            Namespace::Constructor => "constructor",
            _ => "value",
        };
        self.error_guess(
            codes::T001,
            span,
            format!("cannot find {what} `{name}`"),
            |this| {
                // An exact exported name beats a typo. Names can be used
                // as values or partially applied, so do not require full arity.
                let mut imported: Vec<_> = this
                    .env
                    .imported_values(name)
                    .filter(|&q| !this.opened_modules.iter().any(|o| o.alias == q))
                    .map(|q| format!("{q}.{name}"))
                    .collect();
                if !imported.is_empty() {
                    sort_strings(&mut imported);
                    imported.truncate(MAX_SUGGESTIONS);
                    return imported;
                }
                let locals = this
                    .cx
                    .locals
                    .iter()
                    .filter(|l| l.generated == (span.start >= this.generated))
                    .map(|l| l.name.as_str());
                closest_all(name, this.env.names(namespace).chain(locals))
                    .map(str::to_owned)
                    .collect()
            },
        );
        Type::Error
    }

    pub fn use_local(&mut self, index: usize, span: Span) -> Type {
        if self.cx.locals[index].binding == super::mutation::Binding::Erased {
            if self.erased_used_at_runtime(index, span) {
                return Type::Error;
            }
        } else {
            self.cx.regions.uses.push(index);
            self.ownership_use_local(index, span);
            self.mutable_use(index, span, false);
        }
        if self.lazy_unforced(index, span) {
            return Type::Error;
        }
        let Local { ty, rec, .. } = self.cx.locals[index].clone();
        // a local `let rec` is in scope only in its own body
        let ty = match rec {
            Some(rec) => self.own_regions(&ty, &self.recs[rec].skolems),
            None => ty,
        };
        let ty = self.instantiate(&ty, span);
        if let Some(rec) = rec {
            // compared with the signature, which has no inferred qualifier
            let used = self.whnf_captured(&ty).0;
            self.recs[rec].uses.push((used, span, true));
        }
        ty
    }

    /// `FLICK-T003` on a callee of type `ty` given `args[i..]`, which are
    /// still checked; `head` takes the arguments before them.
    fn not_a_function(
        &mut self,
        ty: &Type,
        span: Span,
        (head, args, i): (&Node, &[&Node], usize),
    ) -> Type {
        let shown = self.show(ty);
        let mut diagnostic = Diagnostic::error(
            codes::T003,
            format!(
                "this is not a function: it has type `{shown}`, so it cannot take another argument"
            ),
            span,
        );
        // `user .name`: the accessor was meant as a field of the value before it
        let accessors = super::detached::leading_accessors(&args[i..]);
        if !accessors.is_empty() {
            let value = (i == 0).then_some(head);
            diagnostic.fixes.push(self.detached_fix(value, &accessors));
        }
        self.diagnostic(diagnostic);
        for arg in &args[i..] {
            self.infer(arg);
        }
        Type::Error
    }

    /// `f a b` is `(f a) b`: each argument is one stage, and a runtime arrow
    /// at a stage makes the application a runtime call.
    pub(super) fn apply(&mut self, head: &Node, args: &[&Node], hint: &StubHint<'_>) -> Type {
        let mut defaults = Vec::new();
        let provided = self.cx.regions.provided.len();
        let ty = self.apply_args(head, args, hint, &mut defaults);
        if !defaults.is_empty() {
            self.grow();
        }
        self.settle_defaults(defaults);
        self.settle_provided(provided);
        ty
    }

    fn apply_args(
        &mut self,
        head: &Node,
        args: &[&Node],
        hint: &StubHint<'_>,
        defaults: &mut Vec<(Type, usize)>,
    ) -> Type {
        // a pipeline around this application checks the accessors it leaves
        // once it has applied it: `users |> List.map .address.town`
        let piped = self.piped_late.take();
        let mut late = Vec::new();
        let ty = self.apply_each(head, args, hint, defaults, &mut late);
        match piped {
            Some(_) => self.piped_late = Some(late),
            None => self.check_late(head, args, late),
        }
        ty
    }

    fn apply_each(
        &mut self,
        head: &Node,
        args: &[&Node],
        hint: &StubHint<'_>,
        defaults: &mut Vec<(Type, usize)>,
        late: &mut Vec<(usize, Type)>,
    ) -> Type {
        let (mut state, mut ty) = self.open_apply(head, args);
        let mut callee_range = head.range();
        for (i, arg) in args.iter().enumerate() {
            let span = Span::new(self.file, head.range().0, arg.range().1);
            let checked = state.first.take();
            if checked.is_none() && self.try_gather_args(head, &mut ty, &args[i..], (i, state.end))
            {
                break;
            }
            match self.prepare_apply_step(head, args, i, span, &ty, &state) {
                Ok(step) => {
                    let argument = if let Type::Erased(inner) = self.whnf(&step.param) {
                        self.check_erased_arg(arg, &inner, span)
                    } else {
                        match checked {
                            Some(argument) => argument,
                            None if state.watched.is_none()
                                && self.late_accessor(arg, &step.param) =>
                            {
                                late.push((i, (*step.param).clone()));
                                (*step.param).clone()
                            }
                            None => self.argument(
                                head,
                                (arg, i),
                                &step.param,
                                defaults,
                                &mut state.given,
                                (state.watched.is_some(), &state.marked),
                            ),
                        }
                    };
                    ty = self.finish_fun_arg(
                        head, arg, i, span, &ty, step, &argument, &mut state, defaults,
                    );
                    let app_range = (span.start, span.end);
                    self.record_pure_impl_step(callee_range, app_range, arg.range());
                    callee_range = app_range;
                }
                Err(non_fun) => match self.apply_non_fun(
                    head,
                    args,
                    i,
                    span,
                    non_fun,
                    checked,
                    &mut state.unknown,
                ) {
                    Ok(next) => {
                        if let Some(next) = next {
                            ty = next;
                        }
                    }
                    Err(err) => return err,
                },
            }
        }
        self.close_apply(head, args, hint, &mut ty, &mut state);
        ty
    }

    #[cfg_attr(target_arch = "wasm32", inline)]
    #[cfg_attr(not(target_arch = "wasm32"), inline(never))]
    fn apply_written_first(&mut self, head: &Node, args: &[&Node]) -> Option<Type> {
        (!args.is_empty() && applied_where_written(head)).then(|| {
            let argument = self.infer(args[0]);
            self.given_param = Some(argument.clone());
            argument
        })
    }

    #[cfg_attr(target_arch = "wasm32", inline)]
    #[cfg_attr(not(target_arch = "wasm32"), inline(never))]
    fn apply_meta(
        &mut self,
        head: &Node,
        args: &[&Node],
        i: usize,
        span: Span,
        meta: &Type,
        checked: Option<Type>,
    ) -> Result<Type, Type> {
        let (param, result) = (self.fresh(), self.fresh());
        let arrow = Type::pure_fun(param.clone(), result.clone());
        // a number literal's variable stands for a number only
        if self.unify(meta, &arrow).is_err() {
            return Err(self.not_a_function(meta, span, (head, args, i)));
        }
        self.assume_pure(head, &arrow);
        match checked {
            Some(argument) => {
                self.expect(&argument, &param, self.span(args[i]));
            }
            None => self.check(args[i], &param),
        }
        Ok(result)
    }

    #[cfg_attr(target_arch = "wasm32", inline)]
    #[cfg_attr(not(target_arch = "wasm32"), inline(never))]
    fn finish_apply(
        &mut self,
        head: &Node,
        args: &[&Node],
        params: &[Type],
        watched: Option<(String, String)>,
        given: Vec<super::facts::Given>,
    ) {
        if let Some((module, name)) = watched {
            let span = Span::new(self.file, head.range().0, head.range().1);
            self.watched_call(&module, &name, span, given);
        }
        self.note_construction(head, args, params);
        if let [first, second] = params
            && self.is_builtin(head, Lang::LayerMerge)
        {
            let span = Span::new(self.file, head.range().0, args[1].range().1);
            self.merge_conflicts(first, second, span);
        }
    }

    /// `head` names the value `name` of the built-in module `module`.
    fn is_builtin(&self, head: &Node, item: Lang) -> bool {
        let Some(item) = lang::table().find(item) else {
            return false;
        };
        let parts: Vec<&str> = head
            .child_tokens()
            .filter(|t| t.kind != K::Dot)
            .map(|t| t.text(self.text))
            .collect();
        head.kind == K::NameExpr
            && parts.len() == 2
            && parts[1] == item.name
            && self
                .env
                .qualified_module(parts[0])
                .is_some_and(|(m, _)| m == item.module)
    }
}

include!("calls_apply.rs");
include!("calls_prefix.rs");
