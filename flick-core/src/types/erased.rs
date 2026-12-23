//! User-defined erased witness parameters (`#1665`): type eligibility,
//! call-site argument admission, runtime escape rejection, and erased single-arm
//! GADT matching.

mod equalities;

use std::collections::{HashMap, HashSet};
use std::mem;

use super::Checker;
use super::env::{Form, Found};
use super::gadt::scheme::{built, dicts};
use super::mutation::Binding;
use super::sugar_lints::unparen;
use super::ty::Type;
use super::typing::{Range, range};
use crate::diagnostics::codes;
use crate::iface::{Entity, Namespace};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

/// Per-item erased-witness checking context.
#[derive(Default)]
pub(super) struct ErasedCx {
    /// True while checking a syntactic slot that accepts an erased witness
    /// (an erased call argument or the scrutinee of an erased match).
    pub(super) use_ok: bool,
    /// True while binding the pattern of an erased match arm so any bound
    /// variables also remain erased.
    pub(super) match_arm: bool,
}

/// Erased witness sites recorded during type checking and omitted during IR lowering.
#[derive(Debug, Default)]
pub struct ErasedTyping {
    pub params: HashSet<Range>,
    pub calls: HashSet<Range>,
    pub matches: HashSet<Range>,
    /// Rigid skolem equalities statically forced by single-constructor erased
    /// witness parameters, applied when lowering checker types into IR types.
    pub skolems: HashMap<u32, Type>,
}

impl Checker<'_> {
    /// Binds one function parameter pattern, recording `erased` parameters and
    /// marking their bound locals as compile-time-only witnesses.
    pub(super) fn bind_function_param(&mut self, param: &Node, ty: &Type) {
        if let Type::Erased(inner) = self.whnf(ty) {
            self.typing.erased.params.insert(param.range());
            self.record_erased_skolem_equalities(&inner);
            let locals_before = self.cx.locals.len();
            let pat = self.bind_pattern(param, &inner);
            for local in &mut self.cx.locals[locals_before..] {
                local.binding = Binding::Erased;
            }
            self.irrefutable(&pat, &inner, param, None);
        } else {
            let pat = self.bind_pattern(param, ty);
            self.irrefutable(&pat, ty, param, None);
        }
    }

    /// Verifies that `ty` is an eligible erased witness: a user-defined ADT/GADT
    /// whose instantiation has a single statically determined constructor with
    /// no payload fields and no dictionary constraints.
    pub(super) fn validate_erased_witness_type(&mut self, ty: &Type, span: Span) {
        if ty.contains(&mut |t| matches!(t, Type::Error)) {
            return;
        }
        let bare = self.whnf(ty);
        let (head, _) = bare.spine();
        let Type::Con { module, name } = head else {
            let shown = self.show(ty);
            self.error(
                codes::T111,
                span,
                format!(
                    "erased witness `{shown}` must be a user-defined data type with a single payload-free constructor"
                ),
            );
            return;
        };
        let Some(def) = self.env.type_def(module, name).cloned() else {
            return;
        };
        if def.native.is_some() {
            let shown = self.show(ty);
            self.error(
                codes::T111,
                span,
                format!("native type `{shown}` cannot be used as an `erased` witness"),
            );
            return;
        }
        let Form::Adt { constructors, .. } = &def.form else {
            let shown = self.show(ty);
            self.error(
                codes::T111,
                span,
                format!(
                    "erased witness `{shown}` must be a user-defined data type with a single payload-free constructor"
                ),
            );
            return;
        };
        let mut compatible: Vec<(String, Type)> = Vec::new();
        for ctor in constructors {
            let entity = Entity {
                module: module.to_string(),
                namespace: Namespace::Constructor,
                name: ctor.clone(),
            };
            let Some(scheme) = self.env.value(&entity).cloned() else {
                let shown = self.show(ty);
                self.error(
                    codes::T111,
                    span,
                    format!(
                        "erased witness `{shown}` requires visible constructors to verify a single payload-free witness"
                    ),
                );
                return;
            };
            if self.constructor_matches_witness(&scheme, &bare) {
                compatible.push((ctor.clone(), scheme));
            }
        }
        match compatible.as_slice() {
            [] => {
                let shown = self.show(ty);
                self.error(
                    codes::T111,
                    span,
                    format!("erased witness `{shown}` has no matching constructor"),
                );
            }
            [(ctor, scheme)] => self.check_erased_ctor_payload(ctor, scheme, span),
            many => {
                let shown = self.show(ty);
                let names: Vec<&str> = many.iter().map(|(c, _)| c.as_str()).collect();
                self.error(
                    codes::T111,
                    span,
                    format!(
                        "erased witness `{shown}` has multiple matching constructors ({}); an erased witness must have a single statically determined constructor",
                        names.join(", ")
                    ),
                );
            }
        }
    }

    fn check_erased_ctor_payload(&mut self, ctor: &str, scheme: &Type, span: Span) {
        if dicts(scheme) > 0 {
            self.error(
                codes::T111,
                span,
                format!(
                    "erased witness constructor `{ctor}` carries class constraints and cannot be erased"
                ),
            );
            return;
        }
        let body = match scheme {
            Type::Forall { body, .. } => body.as_ref(),
            other => other,
        };
        if matches!(self.whnf(body), Type::Fun { .. }) {
            self.error(
                codes::T111,
                span,
                format!(
                    "erased witness constructor `{ctor}` carries runtime payload fields and cannot be erased"
                ),
            );
        }
    }

    /// Tests inside a rolled-back trial whether a constructor of `scheme` can
    /// build some instantiation of `witness_ty` (treating free type variables
    /// in `witness_ty` as unconstrained metas).
    fn constructor_matches_witness(&mut self, scheme: &Type, witness_ty: &Type) -> bool {
        let Err(fits) = self.inference_trial::<(), bool>(|this| {
            let built_ty = match scheme {
                Type::Forall { vars, body, .. } => {
                    let subst: Vec<(String, Type)> = vars
                        .iter()
                        .map(|v| (v.name.clone(), this.fresh()))
                        .collect();
                    built(&body.substitute(&subst)).clone()
                }
                other => built(other).clone(),
            };
            let mut var_map = HashMap::new();
            let query = replace_vars_with_fresh(this, witness_ty, &mut var_map);
            Err(this.unify(&built_ty, &query).is_ok())
        }) else {
            unreachable!("trial always rolls back via Err");
        };
        fits
    }

    /// If `node` (unwrapping parens) is a bare local bound as an erased witness,
    /// returns its index in `self.cx.locals`.
    pub(super) fn erased_local(&self, node: &Node) -> Option<usize> {
        let node = unparen(node);
        if node.kind != K::NameExpr {
            return None;
        }
        let tokens: Vec<_> = node.child_tokens().filter(|t| t.kind != K::Dot).collect();
        let [tok] = tokens.as_slice() else {
            return None;
        };
        if tok.kind != K::Ident {
            return None;
        }
        let name = tok.text(self.text);
        let generated = tok.start >= self.generated;
        let idx = self
            .cx
            .locals
            .iter()
            .rposition(|l| l.name == name && l.generated == generated)?;
        (self.cx.locals[idx].binding == Binding::Erased).then_some(idx)
    }

    /// Emits `FLICK-T111` if `index` names an erased witness being used outside
    /// an erased call argument or erased match scrutinee.
    pub(super) fn erased_used_at_runtime(&mut self, index: usize, span: Span) -> bool {
        if self.cx.locals[index].binding != Binding::Erased || self.cx.erased.use_ok {
            return false;
        }
        let name = self.cx.locals[index].name.clone();
        self.error(
            codes::T111,
            span,
            format!("erased witness `{name}` cannot be used as a runtime value"),
        );
        true
    }

    /// Whether `arg` is syntactically admitted in an erased argument slot:
    /// either a forwarded `erased` parameter or a payload-free, dictionary-free
    /// constructor.
    pub(super) fn admitted_erased_arg(&self, arg: &Node) -> bool {
        let node = unparen(arg);
        if node.kind != K::NameExpr {
            return false;
        }
        if self.erased_local(node).is_some() {
            return true;
        }
        let tokens: Vec<_> = node.child_tokens().filter(|t| t.kind != K::Dot).collect();
        let Some(last) = tokens.last() else {
            return false;
        };
        if last.kind != K::Con {
            return false;
        }
        let parts: Vec<&str> = tokens.iter().map(|t| t.text(self.text)).collect();
        let (&name, qualifier) = parts.split_last().expect("non-empty");
        let entity = if !qualifier.is_empty() {
            let qualifier = qualifier.join(".");
            let Some((module, _)) = self.env.qualified_module(&qualifier) else {
                return false;
            };
            Entity {
                module: module.to_owned(),
                namespace: Namespace::Constructor,
                name: name.to_owned(),
            }
        } else if let Some(module) = self.opened_with(Namespace::Constructor, name) {
            Entity {
                module,
                namespace: Namespace::Constructor,
                name: name.to_owned(),
            }
        } else if let Found::Entity(entity) = self.env.find(Namespace::Constructor, name) {
            entity
        } else {
            return false;
        };
        let Some(scheme) = self.env.value(&entity) else {
            return false;
        };
        if dicts(scheme) > 0 {
            return false;
        }
        let body = match scheme {
            Type::Forall { body, .. } => body.as_ref(),
            other => other,
        };
        !matches!(self.whnf(body), Type::Fun { .. })
    }

    /// Checks an argument passed to an `erased inner` parameter of an
    /// application spanning `call_span`, recording it for pre-opt IR erasure.
    pub(super) fn check_erased_arg(&mut self, arg: &Node, inner: &Type, call_span: Span) -> Type {
        if !self.admitted_erased_arg(arg) {
            self.error(
                codes::T111,
                self.span(arg),
                "an `erased` argument must be a payload-free witness constructor or a forwarded `erased` parameter",
            );
            let actual = self.check_value(arg, inner);
            return Type::Erased(Box::new(actual));
        }
        let prev = mem::replace(&mut self.cx.erased.use_ok, true);
        let actual = self.check_value(arg, inner);
        self.cx.erased.use_ok = prev;
        self.typing.erased.calls.insert(range(call_span));
        Type::Erased(Box::new(actual))
    }

    /// Checks the left operand of `lhs |> rhs` when `rhs` expects `erased inner`.
    pub(super) fn check_erased_pipe(&mut self, arg: &Type, lhs: &Node, inner: &Type, call: Range) {
        if !self.admitted_erased_arg(lhs) {
            self.error(
                codes::T111,
                self.span(lhs),
                "an `erased` argument must be a payload-free witness constructor or a forwarded `erased` parameter",
            );
            self.expect(arg, inner, self.span(lhs));
            return;
        }
        self.expect(arg, inner, self.span(lhs));
        self.typing.erased.calls.insert(call);
    }

    /// Checks a `match` whose scrutinee is an erased local parameter: allows
    /// only a single unguarded, non-branching arm that refines type indices and
    /// is eliminated before IR optimization.
    pub(super) fn check_erased_match(
        &mut self,
        node: &Node,
        scrutinee_node: &Node,
        expected: Option<&Type>,
    ) -> Type {
        let prev_ok = mem::replace(&mut self.cx.erased.use_ok, true);
        let scrutinee = self.infer(scrutinee_node);
        self.cx.erased.use_ok = prev_ok;

        let arms: Vec<&Node> = node.nodes().filter(|n| n.kind == K::MatchArm).collect();
        let mut valid_erased = arms.len() == 1;
        if arms.len() != 1 {
            self.error(
                codes::T111,
                self.span(node),
                "cannot branch at runtime on an erased witness; match it with a single unguarded arm",
            );
        }
        for arm in &arms {
            if let Some(guard) = arm.nodes().find(|n| n.kind == K::Guard) {
                valid_erased = false;
                self.error(
                    codes::T111,
                    self.span(guard),
                    "cannot guard a match arm on an erased witness",
                );
            }
            if let Some(pat) = arm
                .nodes()
                .find(|n| super::patterns::is_pattern(n.kind))
                .map(unparen_pat)
                && pat.kind == K::OrPat
            {
                valid_erased = false;
                self.error(
                    codes::T111,
                    self.span(pat),
                    "cannot branch at runtime on an erased witness",
                );
            }
        }
        let prev_arm = mem::replace(&mut self.cx.erased.match_arm, true);
        let result = self.match_arms(node, &scrutinee, expected);
        self.cx.erased.match_arm = prev_arm;
        if valid_erased
            && let [arm] = arms.as_slice()
            && !self.typing.dead_arms.contains(&range(self.span(arm)))
        {
            self.typing.erased.matches.insert(node.range());
        }
        result
    }
}

fn unparen_pat(mut node: &Node) -> &Node {
    while matches!(node.kind, K::ParenPat | K::AsPat) {
        match node.nodes().next() {
            Some(inner) => node = inner,
            None => break,
        }
    }
    node
}

fn replace_vars_with_fresh(
    checker: &mut Checker<'_>,
    ty: &Type,
    vars: &mut HashMap<String, Type>,
) -> Type {
    match ty {
        Type::Var(name) => vars
            .entry(name.clone())
            .or_insert_with(|| checker.fresh())
            .clone(),
        Type::Forall {
            vars: bound,
            constraints,
            body,
        } => {
            let mut inner = vars.clone();
            for b in bound {
                inner.remove(&b.name);
            }
            Type::Forall {
                vars: bound.clone(),
                constraints: constraints
                    .iter()
                    .map(|c| replace_vars_with_fresh(checker, c, &mut inner))
                    .collect(),
                body: Box::new(replace_vars_with_fresh(checker, body, &mut inner)),
            }
        }
        _ => ty.map_children(&mut |c| replace_vars_with_fresh(checker, c, vars)),
    }
}
