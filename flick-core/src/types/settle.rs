//! Operators and number literals, settled once a declaration is inferred:
//! an operand or literal type nothing determined gets its default, and on a
//! type variable both go through the closed numeric classes.

use crate::numeric::NumLang;
use std::collections::HashSet;
use std::mem;

use super::classes::{Dict, NUMERIC_CLASSES, Outcome, has_metas, split, which};
use super::env::{Abi, Form, TypeDef};
use super::gadt::branch::as_field_given;
use super::gadt::scheme::dicts;
use super::ty::Type;
use super::typing::Identity;
use super::{Checker, Domain, EqualityOp, NumLiteral, Operator};
use crate::diagnostics::codes;
use crate::iface::{Entity, Namespace};
use crate::numeric::{Num, default_num};
use crate::source::Span;
use crate::types::lang::{self, Lang};

enum EqLookup {
    Solved(Dict),
    Conflict(Type, Vec<String>),
    None,
}

impl Checker<'_> {
    /// The type of a number literal: any numeric type, a floating one when it
    /// is `fractional`, settled with the operators.
    pub fn number_literal(
        &mut self,
        span: Span,
        value: Option<i128>,
        fractional: bool,
        pattern: bool,
    ) -> Type {
        let ty = self.store.fresh_numeric(fractional);
        self.literals.push(NumLiteral {
            ty: ty.clone(),
            span,
            value,
            fractional,
            pattern,
            givens: self.classes.givens.clone(),
        });
        ty
    }

    /// The type of a suffixed number literal (`42u8`, `-128i8`, `1.5f32`):
    /// fixed to `num` immediately, while still participating in negative
    /// literal folding and range checking during settlement.
    pub fn suffixed_number_literal(
        &mut self,
        span: Span,
        num: Num,
        value: Option<i128>,
        fractional: bool,
        pattern: bool,
    ) -> Type {
        let ty = Type::lang(num.lang());
        self.literals.push(NumLiteral {
            ty: ty.clone(),
            span,
            value,
            fractional,
            pattern,
            givens: self.classes.givens.clone(),
        });
        ty
    }

    /// Checks the operand types of operators and the types of integer
    /// literals once the declaration is inferred; an operand type nothing
    /// determined becomes the first allowed type (`Int`, or `String` for
    /// `++`), a literal's becomes `Int`.
    pub fn settle_operators(&mut self) {
        let chosen = self.chosen_by_classes();
        let waits = |checker: &Self, ty: &Type| {
            checker
                .whnf(ty)
                .inference_meta_root()
                .is_some_and(|m| chosen.contains(&m))
        };
        // a literal of the wrong type explains an operator's error better
        for literal in mem::take(&mut self.literals) {
            if waits(self, &literal.ty) {
                self.literals.push(literal);
            } else {
                self.under(&literal.givens, |this| this.settle_literal(&literal));
            }
        }
        self.settle_signatures();
        for op in mem::take(&mut self.cx.operators) {
            if waits(self, &op.ty) {
                self.cx.operators.push(op);
                continue;
            }
            self.under(&op.givens, |this| this.settle_operator(&op));
        }
        let has_wanted = self
            .classes
            .wanted
            .iter()
            .any(|w| !super::classes::ownership::is_ownership_constraint(&w.constraint));
        for eq in mem::take(&mut self.equalities) {
            if has_wanted && has_metas(&self.zonk(&eq.ty)) {
                self.equalities.push(eq);
                continue;
            }
            let type_givens: Vec<Type> = eq.givens.iter().map(|(g, _)| g.clone()).collect();
            self.under(&type_givens, |this| this.settle_equality(&eq));
        }
    }

    fn settle_equality(&mut self, eq: &EqualityOp) {
        let key = super::typing::range(eq.span);
        let ty = self.whnf(&eq.ty);
        let (head, _) = ty.spine();
        if is_identity_scalar(head) {
            self.typing.identity_eq.insert(key, Identity::Value);
            return;
        }
        if head.is_lang(Lang::Float) || head.is_lang(Lang::Float32) || head.is_lang(Lang::Unit) {
            return;
        }
        let eq_lookup = if !matches!(head, Type::Error | Type::Meta(_))
            && lang::table().find(Lang::Eq).is_some()
        {
            self.solve_eq_instance(&ty, &eq.givens, &eq.local)
        } else {
            EqLookup::None
        };
        match eq_lookup {
            EqLookup::Conflict(part, paths) => {
                let shown = self.show(&part);
                self.error(
                    codes::C003,
                    eq.span,
                    format!(
                        "conflicting evidence for `{shown}`: matched by {}",
                        paths.join(" and ")
                    ),
                );
                return;
            }
            EqLookup::Solved(dict) => {
                if self.needs_eq_dispatch(&dict) {
                    self.record_eq_dict(eq.span, dict);
                    self.typing.generic_eq.insert(key);
                    return;
                }
            }
            EqLookup::None => {
                if !matches!(head, Type::Error | Type::Meta(_))
                    && self.contains_mutable_storage(&ty)
                {
                    let shown = self.show(&ty);
                    self.error(
                        codes::T003,
                        eq.span,
                        format!(
                            "`{}` cannot compare mutable or atomic storage `{shown}` structurally",
                            eq.op
                        ),
                    );
                    return;
                }
            }
        }
        if let Some(identity) = self.identity(&ty) {
            self.typing.identity_eq.insert(key, identity);
        }
    }

    fn solve_eq_instance(
        &mut self,
        ty: &Type,
        givens: &[(Type, String)],
        local: &[(Type, Dict)],
    ) -> EqLookup {
        let constraint = Type::app(Type::lang(Lang::Eq), ty.clone());
        let saved_local = mem::replace(&mut self.classes.local, local.to_vec());
        let saved_steps = mem::replace(&mut self.classes.steps, 0);
        let mut conflict = None;
        let solved = self.inference_trial(|this| {
            let closed = this.closure_named(givens);
            let canonical = this.canon(&constraint);
            match this.entail(&canonical, &closed, &mut Vec::new()) {
                Outcome::Solved(dict) if dict != Dict::Error => Ok(dict),
                Outcome::Conflict(part, paths) => {
                    conflict = Some((part, paths));
                    Err(())
                }
                _ => Err(()),
            }
        });
        self.classes.local = saved_local;
        self.classes.steps = saved_steps;
        if let Some((part, paths)) = conflict {
            EqLookup::Conflict(part, paths)
        } else {
            solved.map_or(EqLookup::None, EqLookup::Solved)
        }
    }

    /// Whether `dict` for `Eq` differs from canonical structural `==` / `===`
    /// and must therefore dispatch through the instance's `eq` method.
    fn needs_eq_dispatch(&self, dict: &Dict) -> bool {
        match dict {
            Dict::Given(_)
            | Dict::Super { .. }
            | Dict::Lambda { .. }
            | Dict::Apply { .. }
            | Dict::Field(_)
            | Dict::Value { .. }
            | Dict::Opened { .. } => true,
            Dict::Structural { fields, .. } => {
                fields.iter().any(|field| self.needs_eq_dispatch(field))
            }
            Dict::Instance { module, name, args } => {
                if self.is_builtin_structural_eq(module, name) {
                    args.iter().any(|arg| self.needs_eq_dispatch(arg))
                } else {
                    true
                }
            }
            Dict::Primitive { .. } | Dict::Site { .. } | Dict::Error => false,
        }
    }

    /// Whether `module.name` is an `Eq` instance for a built-in scalar or
    /// structural container (`List`, `Option`, `Result`, `Ordering`) whose
    /// behavior equals structural `==` whenever its element dictionaries do.
    fn is_builtin_structural_eq(&self, module: &str, name: &str) -> bool {
        let Some(instance) = self
            .env
            .instances()
            .find(|i| i.module == module && i.name == name)
        else {
            return false;
        };
        let Some((_, args)) = split(&instance.head) else {
            return false;
        };
        let Some(target) = args.first() else {
            return false;
        };
        let (head, _) = target.spine();
        is_identity_scalar(head)
            || [
                Lang::Float,
                Lang::Float32,
                Lang::Unit,
                Lang::List,
                Lang::Option,
                Lang::Result,
            ]
            .into_iter()
            .any(|item| head.is_lang(item))
            || matches!(
                head,
                Type::Con {
                    module: con_mod,
                    name: con_name
                } if *con_mod == lang::item(Lang::Eq).module && con_name == "Ordering"
            )
    }

    fn settle_operator(&mut self, op: &Operator) {
        {
            let ty = self.whnf(&op.ty);
            let (head, _) = ty.spine();
            // on a type variable, the methods of its `Numeric` constraint; a
            // comparison without one, its `Ord`
            if op.domain != Domain::Concat && matches!(head, Type::Skolem(_)) {
                let key = super::typing::range(op.span);
                if op.domain == Domain::Numeric || numeric_given(&op.givens, &ty) {
                    let class = numeric_class(Lang::Numeric, ty.clone());
                    self.want_under(class, op.span, op.givens.clone());
                    self.typing.generic_numeric.insert(key);
                } else {
                    let class = Type::app(Type::lang(Lang::Ord), ty.clone());
                    self.want_under(class, op.span, op.givens.clone());
                    self.typing.generic_ordered.insert(key);
                }
                return;
            }
            // any other type a comparison orders by its `Ord`, as it does a type
            // variable: `Bool`, a derived type, a record, a list
            if op.domain == Domain::Ordered
                && !matches!(head, Type::Error | Type::Meta(_))
                && !op.domain.allows(head)
            {
                let class = Type::app(Type::lang(Lang::Ord), ty.clone());
                self.want_under(class, op.span, op.givens.clone());
                self.typing
                    .generic_ordered
                    .insert(super::typing::range(op.span));
                return;
            }
            let allowed = op.domain.names();
            let fits = match head {
                Type::Error => true,
                Type::Meta(_) => {
                    let _ = self.unify(&ty, &Type::lang(allowed[0]));
                    true
                }
                head => op.domain.allows(head),
            };
            if op.domain == Domain::Numeric
                && let Some(num) = Num::ALL
                    .into_iter()
                    .find(|n| self.whnf(&ty).is_lang(n.lang()))
            {
                self.typing
                    .numeric
                    .insert(super::typing::range(op.span), num);
            }
            // a comparison the logic of `T.prove` reads: primitive, on `Int` or `Float`
            if op.domain == Domain::Ordered
                && let Some(num) = [Num::Int, Num::Float]
                    .into_iter()
                    .find(|n| self.whnf(&ty).is_lang(n.lang()))
            {
                self.note_compared(super::typing::range(op.span), num);
            }
            if op.op == "++" && ty.spine().0.is_lang(Lang::List) {
                self.typing
                    .list_concat
                    .insert(super::typing::range(op.span));
            }
            // an operand already reported inside the operator explains it better
            let reported = || {
                self.diagnostics.iter().any(|d| {
                    d.span
                        .is_some_and(|s| s.start >= op.span.start && s.end <= op.span.end)
                })
            };
            if !fits && !reported() {
                let shown = self.show(&ty);
                let allowed = allowed
                    .iter()
                    .map(|a| format!("`{}`", lang::item(*a).name))
                    .collect::<Vec<_>>()
                    .join(" or ");
                let (code, detail) = match ty {
                    Type::Skolem(_) => (
                        codes::T008,
                        format!("`{shown}` stands for any type the caller chooses"),
                    ),
                    _ => (codes::T003, format!("not on `{shown}`")),
                };
                self.error(
                    code,
                    op.span,
                    format!("`{}` works on {allowed}, {detail}", op.op),
                );
            }
        }
    }

    /// The types of integer literals that a pending class constraint may
    /// still choose, as `HasField` chooses a field's type; solving the
    /// classes settles them.
    fn chosen_by_classes(&self) -> HashSet<u32> {
        let mut chosen = HashSet::new();
        if self.literals.is_empty() {
            return chosen;
        }
        for w in &self.classes.wanted {
            if super::classes::ownership::is_ownership_constraint(&w.constraint) {
                continue;
            }
            self.zonk(&w.constraint).visit(&mut |t| {
                if let Some(m) = t.inference_meta_root()
                    && self.store.is_numeric(m)
                {
                    chosen.insert(m);
                }
            });
        }
        chosen
    }

    fn settle_literal(&mut self, literal: &NumLiteral) {
        let ty = self.whnf(&literal.ty);
        let num = match ty.spine().0 {
            Type::Error => return,
            Type::Meta(_) => {
                let fractional = literal.fractional
                    || ty
                        .inference_meta_root()
                        .is_some_and(|m| self.store.is_fractional(m));
                let num = default_num(fractional);
                let _ = self.unify(&ty, &Type::lang(num.lang()));
                num
            }
            // on a type variable, a method of its `Numeric` or `Floating`
            // constraint makes the value
            Type::Skolem(_) if !literal.pattern => {
                // `from_int` takes an `Int`
                if !literal.fractional && !literal.value.is_some_and(|v| Num::Int.holds(v)) {
                    self.error(
                        codes::T003,
                        literal.span,
                        "this number does not fit in `Int`",
                    );
                    return;
                }
                let class = if literal.fractional {
                    Lang::Floating
                } else {
                    Lang::Numeric
                };
                self.want_under(
                    numeric_class(class, ty.clone()),
                    literal.span,
                    literal.givens.clone(),
                );
                self.typing
                    .generic_numeric
                    .insert(super::typing::range(literal.span));
                return;
            }
            head => {
                let found = Num::of_type(head);
                if let Some(num) = found {
                    num
                } else {
                    let shown = self.show(&ty);
                    let (code, detail) = if let Type::Skolem(_) = head {
                        (
                            codes::T008,
                            format!(": `{shown}` stands for any type the caller chooses"),
                        )
                    } else {
                        (codes::T003, String::new())
                    };
                    self.error(
                        code,
                        literal.span,
                        format!("expected `{shown}`, found a number{detail}"),
                    );
                    return;
                }
            }
        };
        if !literal.fractional && !literal.value.is_some_and(|v| num.holds(v)) {
            self.error(
                codes::T003,
                literal.span,
                format!("this number does not fit in `{}`", num.name()),
            );
        }
        self.typing
            .numeric
            .insert(super::typing::range(literal.span), num);
    }
}

/// Whether `givens` hold a numeric class of `ty`.
fn numeric_given(givens: &[Type], ty: &Type) -> bool {
    givens.iter().any(|g| {
        let g = as_field_given(g).map_or(g, |(_, c)| c);
        split(g).is_some_and(|((module, name), args)| {
            which(&NUMERIC_CLASSES, module, name).is_some() && args.first() == Some(&ty)
        })
    })
}

/// The constraint `class ty` of the closed numeric classes.
fn numeric_class(class: Lang, ty: Type) -> Type {
    Type::apps(Type::lang(class), [ty])
}

/// Whether `head` is a built-in scalar whose `==` and `Eq` are both `===`.
fn is_identity_scalar(head: &Type) -> bool {
    [
        Lang::Int,
        Lang::Int8,
        Lang::Int16,
        Lang::Int64,
        Lang::UInt8,
        Lang::UInt16,
        Lang::UInt32,
        Lang::UInt64,
        Lang::String,
        Lang::Bool,
        Lang::BigInt,
    ]
    .into_iter()
    .any(|p| head.is_lang(p))
}

impl Checker<'_> {
    /// Whether `===` decides `==` on `ty`: `Int`, `String`, `Bool` and `BigInt`
    /// by value, a tagged type whose constructors have no fields by tag.
    fn identity(&mut self, ty: &Type) -> Option<Identity> {
        let ty = self.whnf(ty);
        let (head, _) = ty.spine();
        if is_identity_scalar(head) {
            return Some(Identity::Value);
        }
        let Type::Con { module, name } = head else {
            return None;
        };
        let form = self.env.type_def(module, name).map(TypeDef::typing);
        // an enum's values are its literals, an opaque one's too
        if let Some(Form::Nominal { literals, .. }) = form
            && !literals.is_empty()
        {
            return Some(Identity::Value);
        }
        let Some(Form::Adt { constructors, abi }) = form else {
            return None;
        };
        // an enum's values are its literals
        if matches!(abi, Abi::Literal(_)) {
            return Some(Identity::Value);
        }
        let nullary = |c: &String| {
            let entity = Entity {
                module: module.clone(),
                namespace: Namespace::Constructor,
                name: c.clone(),
            };
            self.env
                .value(&entity)
                .is_some_and(|s| !matches!(strip(s), Type::Fun { .. }) && dicts(s) == 0)
        };
        (abi.is_tagged() && constructors.iter().all(nullary)).then_some(Identity::Tag)
    }
}

/// `scheme` without its `forall`s.
fn strip(scheme: &Type) -> &Type {
    let mut t = scheme;
    while let Type::Forall { body, .. } = t {
        t = body;
    }
    t
}
