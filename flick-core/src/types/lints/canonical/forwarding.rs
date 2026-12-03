//! The forwarding and composition forms of T097. A function that only
//! passes its parameters on to a call is that call's function: `fun x -> f x`
//! is `f`. With arguments written before them, `fun x -> f a x` is `f a`
//! only when making `f a` runs nothing: `f` is a constructor or a top-level
//! function of this module with more written parameters than the arguments,
//! and each argument is a value. Otherwise it is the application hole
//! `f a _`, which is checked and lowered as that `fun`, so every evaluation
//! stays at the call. A composition evaluates its operands once, where it is
//! written: an accessor composed with an operator section is the anonymous
//! section of both only when the section's operand is a value.

use std::iter;

use super::super::super::Checker;
use super::super::super::holes::{app_hole, has_hole};
use super::super::super::kinds::Kind;
use super::super::super::pipes::composition;
use super::super::super::sugar_lints::unparen;
use super::super::super::ty::Type;
use super::super::super::typing::Ref;
use super::{Family, Function};
use crate::iface::{Entity, Namespace};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

/// The application hole `f a _` as the function it stands for.
pub(super) fn hole_function(call: &Node) -> Option<Function<'_>> {
    let hole = app_hole(call)?;
    Some(Function {
        family: Family::ApplicationHole,
        declaration: false,
        uses: vec![vec![hole.range()]],
        body: call,
    })
}

impl Checker<'_> {
    /// Each shorter spelling of `f` whose body is a call that takes the
    /// parameters as arguments: a reference, a partial application or an
    /// application hole.
    pub(super) fn forwarding_forms(&self, f: &Function) -> Vec<(String, Family)> {
        let mut out = Vec::new();
        let call = unparen(f.body);
        let hole = f.family == Family::ApplicationHole;
        // a declaration keeps its parameters: its written form is what its
        // interface and contracts are compared against
        if f.declaration
            || call.kind != K::AppExpr
            || has_hole(call) != hole
            || f.uses.iter().any(|u| u.len() != 1)
            || self.source_of(call).contains('\n')
        {
            return out;
        }
        let parts: Vec<&Node> = call.nodes().collect();
        let Some((&head, args)) = parts.split_first() else {
            return out;
        };
        // an operator by name is its section's to shorten
        if unparen(head).kind != K::NameExpr && unparen(head).kind != K::FieldExpr {
            return out;
        }
        let parameter = |arg: &Node| {
            let at = unparen(arg).range();
            f.uses.iter().position(|u| u[0] == at)
        };
        let positions: Vec<Option<usize>> = args.iter().map(|a| parameter(a)).collect();
        // each parameter is an argument of the call, and nothing else uses it
        let n = f.uses.len();
        if positions.iter().flatten().count() != n {
            return out;
        }
        let applied = args.len().checked_sub(n).map(|k| &args[..k]);
        let trailing = applied.is_some_and(|applied| {
            (positions[applied.len()..].iter().enumerate()).all(|(i, p)| *p == Some(i))
        });
        // a call lifted or converted to the type its `fun` has is not that type
        let retyped = [f.body.range(), call.range()].iter().any(|at| {
            self.typing.lifts.contains_key(at)
                || self.typing.coercions.contains_key(at)
                || self.typing.hole_body_lifts.contains_key(at)
                || self.typing.hole_body_coercions.contains_key(at)
        });
        if let Some(applied) = applied.filter(|_| trailing && !retyped)
            && self.made_by_nothing(head, applied)
        {
            let text = iter::once(head)
                .chain(applied.iter().copied())
                .map(|n| self.source_of(n).trim())
                .collect::<Vec<_>>()
                .join(" ");
            let family = if applied.is_empty() {
                Family::Reference
            } else {
                Family::PartialApplication
            };
            out.push((text, family));
        }
        if n == 1 && !hole {
            let text = iter::once(self.source_of(head).trim())
                .chain(args.iter().zip(&positions).map(|(a, p)| match p {
                    Some(_) => "_",
                    None => self.source_of(a).trim(),
                }))
                .collect::<Vec<_>>()
                .join(" ");
            out.push((text, Family::ApplicationHole));
        }
        out
    }

    /// Whether evaluating `head` applied to `applied` runs nothing: `head`
    /// is a value, each argument is one, and the application only builds a
    /// function, of a constructor or of a top-level function of this module
    /// that names more parameters than it is given.
    fn made_by_nothing(&self, head: &Node, applied: &[&Node]) -> bool {
        let head = unparen(head);
        if !self.is_pure_value(head) || !applied.iter().all(|a| self.is_pure_value(a)) {
            return false;
        }
        match self.typing.names.get(&head.range()) {
            // `T.prove` and a constructor with an invariant are no function
            // to name alone: each is only applied, where its argument is proved
            Some(Ref::Constructor(c)) => self.proofs.bound(&c.module, &c.name).is_none(),
            Some(Ref::Local) => applied.is_empty(),
            Some(Ref::Value { module, name }) => {
                // the value is checked against the `fun`'s type as a whole
                // rather than applied: only a type that checks the same way
                let scheme = if *module == self.env.module {
                    self.signed_type(name)
                } else {
                    let entity = Entity {
                        module: module.clone(),
                        namespace: Namespace::Value,
                        name: name.clone(),
                    };
                    self.env.value(&entity).cloned()
                };
                scheme.is_some_and(|t| plain(&t))
                    && (applied.is_empty()
                        || (*module == self.env.module
                            && self.written_params(name) > applied.len()))
            }
            _ => false,
        }
    }

    /// `.price >> (* 0.9)` or `(* 0.9) << .price` as `(_.price * 0.9)`: the
    /// composition `node` of an accessor and an operator section whose
    /// operand is a value, evaluated at each call once it is in the body.
    pub(super) fn composition_form(&self, node: &Node) -> Option<String> {
        let (operands, operators) = composition(node)?;
        let ([first, second], [op]) = (&operands[..], &operators[..]) else {
            return None;
        };
        let (accessor, section) = match op.kind {
            K::GtGt => (unparen(first), unparen(second)),
            _ => (unparen(second), unparen(first)),
        };
        let path = self.source_of(accessor).trim();
        if accessor.kind != K::AccessorExpr
            || path.contains('?')
            || section.kind != K::OperatorSection
        {
            return None;
        }
        let operator = section.child_tokens().find(|t| t.kind.is_section_op())?;
        let [operand] = section.nodes().collect::<Vec<_>>()[..] else {
            return None;
        };
        if !self.is_pure_value(operand) {
            return None;
        }
        let (text, value) = (operator.text(self.text), self.source_of(operand).trim());
        // `(* 0.9)` takes the accessor's field on the left, `(10 -)` on the right
        Some(if operand.range().0 > operator.start {
            format!("(_{path} {text} {value})")
        } else {
            format!("({value} {text} _{path})")
        })
    }
}

/// Whether a function of type `t` checks as a reference the way its `fun`
/// checks as an application: quantified at the top only, over no region,
/// and with no capture qualifier or packed module inside. A region or a
/// capture of the value is checked against the `fun`'s whole type, which
/// may refuse what the application accepts.
fn plain(t: &Type) -> bool {
    fn inner(t: &Type) -> bool {
        match t {
            Type::Forall { .. }
            | Type::Captured { .. }
            | Type::Bounded { .. }
            | Type::Exists { .. } => false,
            Type::App { head, arg } => inner(head) && inner(arg),
            Type::Fun {
                param,
                effects,
                result,
            } => {
                inner(param)
                    && inner(result)
                    && effects
                        .as_ref()
                        .is_none_or(|e| inner(&e.services) && inner(&e.errors))
            }
            Type::Tuple(items) => items.iter().all(inner),
            Type::Record(row) | Type::Row(row) => {
                row.entries.iter().all(|(_, t)| inner(t)) && row.tail.as_deref().is_none_or(inner)
            }
            Type::Union(a, b) => inner(a) && inner(b),
            Type::Without { row, .. } => inner(row),
            _ => true,
        }
    }
    match t {
        Type::Forall { vars, body, .. } => {
            vars.iter().all(|v| v.kind != Kind::Region) && inner(body)
        }
        _ => inner(t),
    }
}
