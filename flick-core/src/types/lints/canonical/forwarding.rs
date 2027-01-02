//! The forwarding and composition forms of T097. A function that only
//! passes its parameters on to a call is that call's function: `fun x -> f x`
//! is `f`. With arguments written before them, `fun x -> f a x` is `f a`
//! only when making `f a` runs nothing: `f` is a constructor or a top-level
//! function, of this module or as its interface records it, with more
//! written parameters than the arguments, and each argument is a value. A
//! class method or a service operation is `f` unapplied. Otherwise it is the application hole
//! `f a _`, which is checked and lowered as that `fun`, so every evaluation
//! stays at the call. A composition evaluates its operands once, where it is
//! written: an accessor composed with an operator section is the anonymous
//! section of both only when the section's operand is a value.

use std::iter;

use super::super::super::Checker;
use super::super::super::bindings::signature_name;
use super::super::super::env::{Form, Found};
use super::super::super::holes::{app_hole, has_hole};
use super::super::super::kinds::Kind;
use super::super::super::lang::{self, Lang};
use super::super::super::pipes::composition;
use super::super::super::sugar_lints::unparen;
use super::super::super::ty::Type;
use super::super::super::typing::Ref;
use super::super::single;
use super::{Family, Function, has_excluded_construct, walk};
use crate::iface::{Entity, Namespace};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

/// The application hole `f a _` as the function it stands for.
pub(super) fn hole_function(call: &Node) -> Option<Function<'_>> {
    let hole = app_hole(call)?;
    Some(Function {
        family: Family::ApplicationHole,
        declaration: false,
        own_type: false,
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
        if call.kind != K::AppExpr
            || has_hole(call) != hole
            || f.uses.iter().any(|u| u.len() != 1)
            || self.source_of(call).contains('\n')
            || has_excluded_construct(call)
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
                || self.typing.data_lifts.contains_key(at)
                || self.typing.coercions.contains_key(at)
                || self.typing.hole_body_lifts.contains_key(at)
                || self.typing.hole_body_data_lifts.contains_key(at)
                || self.typing.hole_body_coercions.contains_key(at)
        });
        let owned = if f.declaration {
            f.own_type
        } else {
            self.declared_alone(call)
        };
        if let Some(applied) = applied.filter(|_| trailing && !retyped)
            && self.made_by_nothing(head, applied, owned)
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

    /// `fun x -> x` as `identity`, where that name is the one `std` declares.
    pub(super) fn identity_form(&self, f: &Function) -> Option<(String, Family)> {
        let body = unparen(f.body);
        let lifted = |at: &(u32, u32)| {
            self.typing.lifts.contains_key(at)
                || self.typing.data_lifts.contains_key(at)
                || self.typing.coercions.contains_key(at)
        };
        let alone = f.uses == [vec![body.range()]];
        let typed = !f.declaration || self.signed_alike(body);
        let unlifted = !lifted(&f.body.range()) && !lifted(&body.range());
        (alone && typed && unlifted && self.std_identity(body))
            .then(|| ("identity".to_owned(), Family::Reference))
    }

    /// Whether the declaration whose body is `body` is signed `t -> t` as
    /// written, or not signed, with no `~` parameter: at `String -> UserId`
    /// or `ElemOrSelf (List Int) -> Int` its parameter is returned through
    /// an equality that `identity` is checked against apart.
    fn signed_alike(&self, body: &Node) -> bool {
        let Some((decl, block)) = self
            .top_node(body)
            .and_then(|top| declaration(top, None, body))
        else {
            return false;
        };
        let name = decl.nodes().next().map_or("", |n| self.source_of(n).trim());
        let Some(block) = block else {
            let plain_param = match self.signed_type(name) {
                None => true,
                Some(Type::Forall { body, .. }) => fun_param(&body).is_some_and(plain),
                Some(t) => fun_param(&t).is_some_and(plain),
            };
            let sig = self.signature_span(name).map(|span| {
                self.root
                    .and_then(|r| r.nodes().find(|n| n.range() == (span.start, span.end)))
            });
            let suspended = self.typing.suspended.iter().any(|(n, _)| n == name);
            return plain_param
                && !suspended
                && sig.is_none_or(|s| s.is_some_and(|s| self.written_alike(s)));
        };
        // a local signature stands just before its declaration
        let sig = (block.nodes())
            .take_while(|n| n.range() != decl.range())
            .find(|n| n.kind == K::Signature && signature_name(n, self.text) == Some(name));
        sig.is_none_or(|s| self.written_alike(s))
    }

    /// Whether the signature `sig` is written `t -> t`, whatever the effects
    /// between: a computed index such as `Label (Rebuild "a") -> Label "a"`
    /// is the type-level equality its declaration shows.
    fn written_alike(&self, sig: &Node) -> bool {
        let typed = |n: &&Node| matches!(n.kind, K::ArrowType | K::ForallType | K::ConstrainedType);
        let mut ty = sig.nodes().find(typed);
        while let Some(t) = ty.filter(|t| t.kind != K::ArrowType) {
            ty = t.nodes().find(typed);
        }
        let text = |n: &Node| self.source_of(n).split_whitespace().collect::<String>();
        let parts: Vec<&Node> = ty.map_or_else(Vec::new, |a| {
            a.nodes().filter(|n| n.kind != K::EffectAnnot).collect()
        });
        matches!(parts[..], [param, result] if text(unwrap_named_param(param)) == text(result))
    }

    /// The top-level declaration around `at`.
    fn top_node(&self, at: &Node) -> Option<&Node> {
        let (start, end) = at.range();
        self.root?
            .nodes()
            .find(|n| n.range().0 <= start && end <= n.range().1)
    }

    /// Whether `identity` written in place of `at` is the one `std`
    /// declares: the module sees it, binds no other, and the declaration
    /// around `at` neither binds the name nor uses another, so it is no
    /// recursion either.
    pub(in crate::types::lints) fn std_identity(&self, at: &Node) -> bool {
        let identity = |module: &str, name: &str| lang::is(Lang::Identity, module, name);
        let Found::Entity(entity) = self.env.find(Namespace::Value, "identity") else {
            return false;
        };
        if !identity(&entity.module, &entity.name) || !self.env.value(&entity).is_some_and(plain) {
            return false;
        }
        let Some(decl) = self.top_node(at) else {
            return false;
        };
        let mut uses = Vec::new();
        walk(decl, &mut |n| {
            if n.kind == K::NameExpr
                && matches!(self.typing.names.get(&n.range()),
                    Some(Ref::Value { module, name }) if identity(module, name))
            {
                uses.push(n.range());
            }
        });
        !decl.tokens().into_iter().any(|t| {
            t.kind == K::Ident
                && t.text(self.text) == "identity"
                && !uses.iter().any(|&(s, e)| s <= t.start && t.end <= e)
        })
    }

    /// Whether evaluating `head` applied to `applied` runs nothing: each
    /// argument is a value, and the application only builds a function, of
    /// a constructor or of a top-level function that names more parameters
    /// than it is given. A local, a class method or a service operation is
    /// that only unapplied: a method's instance and an operation's service
    /// are found when it is called.
    fn made_by_nothing(&self, head: &Node, applied: &[&Node], owned: bool) -> bool {
        let head = unparen(head);
        let made = |a: &&Node| {
            if owned {
                self.builds_nothing(a)
            } else {
                self.is_pure_value(a)
            }
        };
        if self.has_purity_overlay(head.range()) || !applied.iter().all(made) {
            return false;
        }
        // the value is checked against the `fun`'s type as a whole rather
        // than applied: only a type that checks the same way
        let imported = |module: &str, name: &str| {
            let entity = Entity {
                module: module.to_owned(),
                namespace: Namespace::Value,
                name: name.to_owned(),
            };
            self.env.value(&entity).is_some_and(plain)
        };
        match self.typing.names.get(&head.range()) {
            // `T.prove` and a constructor with an invariant are no function
            // to name alone: each is only applied, where its argument is proved
            Some(Ref::Constructor(c)) => {
                self.is_pure_value(head) && self.proofs.bound(&c.module, &c.name).is_none()
            }
            Some(Ref::Local) => self.is_pure_value(head) && applied.is_empty(),
            Some(Ref::Value { module, name }) if *module == self.env.module => {
                self.is_pure_value(head)
                    && self.signed_type(name).is_some_and(|t| plain(&t))
                    && (applied.is_empty() || self.written_params(name) > applied.len())
            }
            Some(Ref::Value { module, name }) => {
                self.is_pure_value(head)
                    && imported(module, name)
                    && (applied.is_empty()
                        || (owned && self.imported_params(module, name) > applied.len()))
            }
            Some(Ref::Method { module, name }) => {
                owned && applied.is_empty() && imported(module, name)
            }
            Some(Ref::Operation { service, name, .. }) => {
                owned
                    && applied.is_empty()
                    && self.declared_operation(service, name).is_some_and(plain)
            }
            _ => false,
        }
    }

    /// Whether evaluating the argument `arg` runs nothing: it is a value, or
    /// a function written there, whose body runs only when it is called.
    fn builds_nothing(&self, arg: &Node) -> bool {
        self.is_pure_value(arg)
            || (!self.has_purity_overlay(arg.range())
                && matches!(
                    unparen(arg).kind,
                    K::FunExpr
                        | K::SectionExpr
                        | K::OperatorSection
                        | K::AccessorExpr
                        | K::ProjectionExpr
                ))
    }

    /// Whether `call` is all a top-level declaration without parameters
    /// is, `let f = g a _`, under a plain signature: the type the call is
    /// checked against is then the declaration's own.
    fn declared_alone(&self, call: &Node) -> bool {
        let Some(root) = self.root else { return false };
        (root.nodes().filter(|n| n.kind == K::LetDecl)).any(|decl| {
            let parts: Vec<&Node> = decl.nodes().collect();
            let name = parts.first().map_or("", |n| self.source_of(n).trim());
            !parts.iter().any(|n| n.kind == K::Params)
                && (parts.iter().find(|n| n.kind == K::Block))
                    .and_then(|b| single(b))
                    .is_some_and(|b| unparen(b).range() == call.range())
                && self.signed_type(name).is_some_and(|t| plain(&t))
        })
    }

    /// The parameters the definition of `module`'s exported value `name`
    /// names, as its interface records them; none when it does not.
    fn imported_params(&self, module: &str, name: &str) -> usize {
        (self.env.interface(module).into_iter())
            .flat_map(|i| &i.params)
            .find(|(n, _)| n == name)
            .map_or(0, |(_, params)| *params)
    }

    /// The type the service `service` (`Module.Service`) declares for its
    /// operation `name`.
    fn declared_operation(&self, service: &str, name: &str) -> Option<&Type> {
        let (module, service) = service.rsplit_once('.')?;
        match &self.env.type_def(module, service)?.form {
            Form::Service { operations, .. } => {
                (operations.iter()).find(|o| o.name == name).map(|o| &o.ty)
            }
            _ => None,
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

/// The declaration under `node` whose body is `body`, and the block it
/// stands in, `None` at the top level.
fn declaration<'n>(
    node: &'n Node,
    block: Option<&'n Node>,
    body: &Node,
) -> Option<(&'n Node, Option<&'n Node>)> {
    let own = (node.nodes().find(|n| n.kind == K::Block))
        .and_then(single)
        .is_some_and(|b| unparen(b).range() == body.range());
    if node.kind == K::LetDecl && own {
        return Some((node, block));
    }
    let (start, end) = body.range();
    let inner = node
        .nodes()
        .find(|n| n.range().0 <= start && end <= n.range().1)?;
    declaration(
        inner,
        (node.kind == K::Block).then_some(node).or(block),
        body,
    )
}

/// The parameter of the function type `t`.
fn fun_param(t: &Type) -> Option<&Type> {
    match t {
        Type::Fun { param, .. } => Some(param),
        _ => None,
    }
}

/// Whether a function of type `t` checks as a reference the way its `fun`
/// checks as an application: quantified at the top only, over no region,
/// and with no capture qualifier or packed module inside. A region or a
/// capture of the value is checked against the `fun`'s whole type, which
/// may refuse what the application accepts.
pub(super) fn plain(t: &Type) -> bool {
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
                ..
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

fn unwrap_named_param(n: &Node) -> &Node {
    if n.kind == K::NamedParamType {
        n.nodes()
            .find(|c| super::super::super::is_type(c.kind))
            .unwrap_or(n)
    } else {
        n
    }
}
