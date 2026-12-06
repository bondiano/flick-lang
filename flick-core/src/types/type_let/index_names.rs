//! Name and constructor lookup in type-level expressions.

use crate::diagnostics::codes;
use crate::iface::Namespace;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::env::{Form, Found};
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};
use crate::types::ty::{Builtin, Ctor, Term, Type};

use super::{Elab, reported};

impl Checker<'_> {
    /// A name in an expression and its kind: a bound name, a variable of the
    /// signature around it, or a type-level name in scope; a term is an
    /// error of its phase.
    pub(super) fn index_name(&mut self, node: &Node, cx: &mut Elab) -> Option<(Term, Kind)> {
        let lowercase = node
            .child_tokens()
            .last()
            .is_some_and(|t| t.kind == K::Ident);
        if !lowercase {
            let (ctor, kind) = self.index_con(node)?;
            return Some((con_term(ctor), kind));
        }
        let name = node.child_tokens().last()?.text(self.text).to_owned();
        if let Some(position) = cx.locals.iter().rposition(|(n, _)| *n == name) {
            return Some((
                Term::Var(cx.index_of(position)),
                cx.locals[position].1.clone(),
            ));
        }
        if let Some(var) = self.cx.tyvars.iter().rev().find(|v| v.name == name) {
            return Some((Term::Ty(var.ty.clone(), Vec::new()), var.kind.clone()));
        }
        if let Some(free) = cx.free {
            // a variable the type brings in here is bound outside the expression
            let (ty, kind) = self.type_name(node, free)?;
            cx.locals.insert(0, (name, kind.clone()));
            cx.outer.insert(0, ty);
            return Some((Term::Var(cx.index_of(0)), kind));
        }
        let span = self.span(node);
        if cx.terms.contains(&name)
            || !matches!(self.env.find(Namespace::Value, &name), Found::Missing)
        {
            self.error(
                codes::T095,
                span,
                format!(
                    "`{name}` is a term, and a type-level expression uses only type-level names: a type-level function is declared with `type let` and capitalized"
                ),
            );
        } else {
            self.error(
                codes::T001,
                span,
                format!(
                    "unknown type-level variable `{name}`: bind it as a parameter or with `let`"
                ),
            );
        }
        None
    }

    /// A capitalized type-level name: its identity as a constructor and
    /// its kind, fresh for each use of a declaration that quantifies.
    pub(in crate::types::type_let) fn index_con(&mut self, node: &Node) -> Option<(Ctor, Kind)> {
        let path: Vec<String> = node
            .child_tokens()
            .filter(|t| matches!(t.kind, K::Con | K::Ident))
            .map(|t| t.text(self.text).to_owned())
            .collect();
        let (name, qualifier) = path.split_last()?;
        if qualifier.is_empty() && matches!(self.env.find(Namespace::Type, name), Found::Missing) {
            match name.as_str() {
                "Succ" => return Some((Ctor::Succ, Kind::arrow(Kind::Nat, Kind::Nat))),
                "Cons" => {
                    let element = self.kinds.fresh();
                    let list = Kind::List(Box::new(element.clone()));
                    return Some((
                        Ctor::Cons,
                        Kind::arrow(element, Kind::arrow(list.clone(), list)),
                    ));
                }
                _ => {}
            }
            if !matches!(self.env.find(Namespace::Constructor, name), Found::Missing) {
                self.error(
                    codes::T095,
                    self.span(node),
                    format!(
                        "`{name}` is a constructor of a term type: a type-level expression builds indices of a `kind` and types"
                    ),
                );
                return None;
            }
        }
        let (module, def) = self.find_type(node, &qualifier.join("."), name)?;
        self.typing.type_names.insert(
            (node.range().0, node.range().1),
            (module.clone(), name.clone()),
        );
        let member = Ctor::Member {
            module: module.clone(),
            name: name.clone(),
        };
        let (ctor, kind) = match def.form {
            Form::Kind {
                member: Some(kind), ..
            } => (member, kind),
            Form::Kind { .. } => {
                self.error(
                    codes::T002,
                    self.span(node),
                    format!("`{name}` is a kind, and a type-level expression uses its members"),
                );
                return None;
            }
            Form::KindMember if lang::is(Lang::RowNil, &module, name) => (Ctor::Nil, def.kind),
            Form::KindMember if lang::is(Lang::RowCons, &module, name) => (Ctor::Cons, def.kind),
            Form::KindMember => (member, def.kind),
            Form::TypeLet { .. } => (
                Ctor::Let {
                    module: module.clone(),
                    name: name.clone(),
                },
                def.kind,
            ),
            // an operation of the core library is a function
            _ if lang::table().row_operation(&module, name).is_some() => (
                Ctor::Type {
                    module: module.clone(),
                    name: name.clone(),
                },
                def.kind.as_functions(),
            ),
            _ => (
                Ctor::Type {
                    module: module.clone(),
                    name: name.clone(),
                },
                def.kind,
            ),
        };
        Some((ctor, self.kinds.instantiate(&kind)))
    }
}

/// The term a type-level constructor or name stands for.
fn con_term(ctor: Ctor) -> Term {
    match ctor {
        Ctor::Succ => Term::Builtin(Builtin::Succ),
        Ctor::Cons => Term::Builtin(Builtin::Cons),
        Ctor::Nil => Term::List(Vec::new()),
        Ctor::Let { module, name } => Term::Let { module, name },
        Ctor::Type { module, name }
            if let Some(op) = lang::table().row_operation(&module, &name) =>
        {
            Term::Builtin(Builtin::Row(op))
        }
        Ctor::Member { module, name } | Ctor::Type { module, name } => {
            Term::Ty(Type::con(&module, &name), Vec::new())
        }
        _ => reported(),
    }
}
