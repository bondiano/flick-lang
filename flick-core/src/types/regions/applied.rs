//! What an application returns: pure parametric code returns only what its
//! function and argument hold, and a local `forall v. τ^v -> σ` with `v`
//! not in `σ` nothing of what its argument holds.

use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::kinds::Kind;
use crate::types::ty::{Norm, Type};

impl Checker<'_> {
    /// Pure parametric code can return only captures from its function and
    /// argument. Refine abstract results, not independent concrete scalars.
    pub fn application_result(
        &mut self,
        result: Type,
        function: &Type,
        argument: &Type,
        parametric: bool,
        span: Span,
    ) -> Type {
        self.check_storage_call(function, argument, span);
        let result = self.value_bound(result);
        // A constructor, a partial application or an abstract factory can hide
        // its argument's private storage behind a concrete result type.
        if !self.cx.regions.storage_blocks.is_empty() && !self.scalar(&result) {
            let environment = self.bound_captures(function);
            let mut captures = Norm::default();
            if let Some(environment) = environment {
                self.capture_row(&environment, &mut captures);
            }
            if !parametric {
                self.collect_captures(argument, &mut captures);
            }
            if let Some(held) = self.private_storage_bound(&result, captures) {
                return held;
            }
        }
        // under `live.rs` a function, task or lazy holds nothing it needs live;
        // a value-bounded (`Type::Bounded`) curried function carries its bound
        // across pure stages onto its callable result
        if self.is_callable(&result) {
            if matches!(self.whnf(function), Type::Fun { effects: None, stage, .. } if stage.is_pure())
            {
                return self.carry_bound(function, result);
            }
            return result;
        }
        if !self.refinable_result(&result)
            || matches!(
                self.whnf(function),
                Type::Fun { effects, stage, .. } if effects.is_some() || !stage.is_pure()
            )
        {
            return result;
        }
        let mut captures = self.captures_of(function);
        // a result of `forall v. τ^v -> σ` holds nothing of its argument
        let arg = if parametric {
            Norm::default()
        } else {
            self.captures_of(argument)
        };
        captures.entries.extend(arg.entries);
        captures.tails.extend(arg.tails);
        // A reader region is the lending function's own, not data a result
        // stores; its holds report every escape.
        captures.entries.retain(
            |(_, atom)| !matches!(atom, Type::Skolem(s) if self.cx.regions.lent.contains(s)),
        );
        // a type variable is no use of what it stands for
        let held = captures.entries.len();
        captures.entries.retain(|(_, atom)| {
            matches!(self.store.resolve(atom), Type::Meta(_))
                || matches!(
                    self.atom_kind(atom, &[]),
                    Some(Kind::Region | Kind::CaptureRow)
                )
        });
        // a bound cannot take a type variable's own captures away, so an
        // empty one over it says nothing where a variable was left out
        if captures.entries.is_empty() && captures.tails.is_empty() && held > 0 {
            match self.whnf(&result) {
                Type::Var(_) | Type::Skolem(_) => return result,
                unknown @ Type::Meta(_) => self.cx.regions.unnamed_bounds.push(unknown),
                _ => {}
            }
        }
        Type::Bounded {
            ty: Box::new(result),
            captures: Box::new(captures.into_type()),
        }
    }

    /// Whether `head` names a local whose type, before a use instantiates
    /// it, is parametric in its argument (`parametric_in_argument`).
    pub(in crate::types) fn local_parametric(&self, head: &Node) -> bool {
        if head.kind != K::NameExpr {
            return false;
        }
        let tokens: Vec<_> = head.child_tokens().filter(|t| t.kind != K::Dot).collect();
        let [token] = tokens[..] else {
            return false;
        };
        let (name, span) = (token.text(self.text), self.span(head));
        (self.cx.locals.iter())
            .rposition(|l| l.name == name && l.generated == (span.start >= self.generated))
            .is_some_and(|i| self.parametric_in_argument(&self.cx.locals[i].ty))
    }

    /// Whether `function`, the type of a local before a use instantiates it,
    /// is `forall v. τ^v -> σ` under its own qualifier with `v` not in `σ`:
    /// by parametricity what it returns holds nothing of what its argument
    /// holds, as `f` of `Some (f x)` in `Option.map`.
    fn parametric_in_argument(&self, function: &Type) -> bool {
        let Type::Forall { vars, body, .. } = self.whnf_captured(function).0 else {
            return false;
        };
        let Type::Fun { param, result, .. } = &*body else {
            return false;
        };
        let Type::Bounded { captures, .. } = &**param else {
            return false;
        };
        let Type::Var(v) = &**captures else {
            return false;
        };
        vars.iter()
            .any(|b| b.name == *v && b.kind == Kind::CaptureRow)
            && !result.contains(&mut |t| matches!(t, Type::Var(x) if x == v))
    }
}
