//! Names, application and operators. Operators are fixed: arithmetic on the
//! numeric types, `++` on `String` or `List`, comparisons on the numeric
//! types and `String`; operands never mix types or coerce.

use std::mem;

use super::call_args::applied_where_written;
use super::ty::Type;
use super::typing::{Ref, range};
use super::{Checker, Domain, Local, Operator};
use crate::diagnostics::suggest::closest;
use crate::diagnostics::{Diagnostic, codes};
use crate::iface::Namespace;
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
            if let Some(at) = self.cx.locals[i].at
                && span.start < self.generated
            {
                let end = at + u32::try_from(name.len()).expect("source fits in u32");
                self.typing
                    .binders
                    .insert((span.start, span.end), (at, end));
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
                let (ty, type_args) =
                    if entity.module == self.env.module && namespace == Namespace::Value {
                        self.top_value_args(name, span)
                    } else {
                        let scheme = self.env.value(&entity).cloned();
                        scheme.map_or((Type::Error, Vec::new()), |s| {
                            let live = self.live_scheme(&s);
                            self.instantiate_args(&live, span)
                        })
                    };
                self.record_entity_args(&entity, &ty, type_args, span);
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
                self.service_tag(name).unwrap_or_else(|| {
                    self.error_guess(
                        codes::T001,
                        span,
                        format!("cannot find constructor `{name}`"),
                        |this| closest(name, this.env.names(namespace)).map(str::to_owned),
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
                let locals = this.cx.locals.iter().map(|l| l.name.as_str());
                closest(name, this.env.names(namespace).chain(locals)).map(str::to_owned)
            },
        );
        Type::Error
    }

    pub fn use_local(&mut self, index: usize, span: Span) -> Type {
        self.cx.regions.uses.push(index);
        self.ownership_use_local(index, span);
        self.mutable_use(index, span, false);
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
            self.recs[rec].uses.push((ty.clone(), span, true));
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
    pub fn apply(&mut self, head: &Node, args: &[&Node]) -> Type {
        let mut defaults = Vec::new();
        let provided = self.cx.regions.provided.len();
        let ty = self.apply_args(head, args, &mut defaults);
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
        defaults: &mut Vec<(Type, usize)>,
    ) -> Type {
        // a pipeline around this application checks the accessors it leaves
        // once it has applied it: `users |> List.map .address.town`
        let piped = self.piped_late.take();
        let mut late = Vec::new();
        let ty = self.apply_each(head, args, defaults, &mut late);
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
        defaults: &mut Vec<(Type, usize)>,
        late: &mut Vec<(usize, Type)>,
    ) -> Type {
        let since = self.diagnostics.len();
        // a local `forall v. τ^v -> σ` keeps its argument out of its result
        let parametric = self.local_parametric(head);
        // `.email user`, `(fun r -> r.id) p`: a function applied where it is
        // written takes the type of its parameter from the argument, inferred
        // first, as `let r = user` would give it
        let mut first = self.apply_written_first(head, args);
        let mut ty = self.infer(head);
        let layer_run_ro = self.layer_run_outputs(head, &ty);
        let mut unknown = Vec::new();
        let mut params = Vec::new();
        // the places a plugin watches: read before any argument, so an
        // application of a name none watches pays only the lookup
        let watched = self.watched_name(head);
        let marked = self.suspended_params(head);
        let mut given = Vec::new();
        let end = args.last().map_or(head.range().1, |last| last.range().1);
        for (i, arg) in args.iter().enumerate() {
            let span = Span::new(self.file, head.range().0, arg.range().1);
            let checked = first.take();
            if checked.is_none()
                && let Some(gathered) = self.gather(head, &ty, &args[i..], (i, end))
            {
                ty = gathered;
                break;
            }
            match self.ui_callable(&ty, (span.start, span.end), self.span(head)) {
                Type::Fun {
                    mut param,
                    mut effects,
                    result,
                } => {
                    self.attach_discharged_arrow(&mut param, &mut effects, &result);
                    let provides_ro = effects
                        .as_deref()
                        .and_then(|e| e.provides.clone())
                        .or_else(|| (i == 1).then(|| layer_run_ro.clone()).flatten());
                    let marks = (
                        self.cx.regions.provided.len(),
                        self.cx.regions.provided_late.len(),
                        self.cx.subrows.len(),
                    );
                    let entered_layer_run =
                        self.begin_layer_run_arg(head, arg, provides_ro.as_ref(), span);
                    let argument = match checked {
                        Some(argument) => argument,
                        None if watched.is_none() && self.late_accessor(arg, &param) => {
                            late.push((i, (*param).clone()));
                            (*param).clone()
                        }
                        None => self.argument(
                            head,
                            (arg, i),
                            &param,
                            defaults,
                            &mut given,
                            (watched.is_some(), &marked),
                        ),
                    };
                    if entered_layer_run {
                        self.cx.regions.immediate_provide = None;
                    }
                    if let Some(ro) = provides_ro.as_ref() {
                        self.finish_layer_run_arg(
                            head,
                            &ty,
                            &param,
                            effects.as_deref(),
                            ro,
                            span,
                            entered_layer_run,
                            marks,
                            defaults,
                        );
                    } else if let Some(e) = effects {
                        self.call_effects(&self.live_call(&ty, &e), span);
                    }
                    let is_layer_arg = self.layer_parts(&param).is_some();
                    params.push(*param);
                    let result = self.instantiate(&result, span);
                    ty =
                        self.application_result(result, &ty, &argument, parametric && i == 0, span);
                    self.refine_after_arg(i == 0, is_layer_arg, layer_run_ro.as_ref(), &mut ty);
                    ty = self.ownership_partial_apply(ty, &argument);
                }
                Type::Error => {
                    let inferred = checked.unwrap_or_else(|| self.infer(arg));
                    unknown.push(inferred);
                }
                meta @ Type::Meta(_) => {
                    match self.apply_meta(head, args, i, span, &meta, checked) {
                        Ok(result) => ty = result,
                        Err(err) => return err,
                    }
                }
                other => return self.not_a_function(&other, span, (head, args, i)),
            }
        }
        // a call that gave all but its children has none
        if !self.typing.gathered.contains_key(&(head.range().0, end))
            && let Some(gathered) = self.gather(head, &ty, &[], (args.len(), end))
        {
            ty = gathered;
        }
        self.finish_apply(since, head, args, &unknown, &params, watched, given);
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
    #[allow(clippy::too_many_arguments)]
    fn finish_apply(
        &mut self,
        since: usize,
        head: &Node,
        args: &[&Node],
        unknown: &[Type],
        params: &[Type],
        watched: Option<(String, String)>,
        given: Vec<super::facts::Given>,
    ) {
        if unknown.len() == args.len() && head.kind == K::NameExpr {
            self.stub_fix(since, head, args, unknown);
        }
        if let Some((module, name)) = watched {
            let span = Span::new(self.file, head.range().0, head.range().1);
            self.watched_call(&module, &name, span, given);
        }
        self.note_construction(head, args);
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

    pub fn prefix(&mut self, node: &Node, children: &[&Node]) -> Type {
        let Some(op) = node.child_tokens().next() else {
            return Type::Error;
        };
        if op.kind == K::EchoKw {
            return self.echo(node, op, children.first().copied());
        }
        // a bare `not` is the function `Bool -> Bool`
        if op.kind == K::NotKw && children.is_empty() {
            let bool_ = Type::lang(Lang::Bool);
            return Type::pure_fun(bool_.clone(), bool_);
        }
        let Some(operand) = children.first() else {
            return Type::Error;
        };
        match op.kind {
            K::NotKw => {
                let bool_ = Type::lang(Lang::Bool);
                self.check(operand, &bool_);
                bool_
            }
            K::IgnoreKw => {
                let ty = self.infer(operand);
                self.want_discard(&ty, self.span(operand));
                self.note_type(self.token_span(op), &ty);
                Type::lang(Lang::Unit)
            }
            K::AwaitKw => {
                let awaiting = mem::replace(&mut self.cx.awaiting, operand.kind == K::NameExpr);
                let ty = self.infer(operand);
                self.cx.awaiting = awaiting;
                self.note_type(self.token_span(op), &ty);
                self.await_expression(node, operand, &ty)
            }
            _ => {
                let ty = self.infer(operand);
                // `-2147483648` is a literal of `Int`, though `2147483648` is not
                let at = self.span(operand);
                if operand.kind == K::Literal
                    && let Some(literal) = self.literals.last_mut()
                    && literal.span == at
                {
                    literal.value = literal.value.map(|v| -v);
                }
                self.cx.operators.push(Operator {
                    ty: ty.clone(),
                    span: self.span(node),
                    op: "-",
                    domain: Domain::Numeric,
                    givens: self.classes.givens.clone(),
                });
                ty
            }
        }
    }
}
