//! The checked bodies of `type let`s an interface carries are trusted only
//! once they could have come from the checker. Each name a body uses is
//! bound where it is used, and each constructor pattern has as many fields
//! as its constructor takes. A parameter's pattern fits the kind its
//! declaration gives it, and what a body names in a module the interface
//! describes travels with it. An operator carries the marker the checker
//! writes, and a recursive body still calls itself on a smaller argument.
//! A body that fails refuses the whole interface: it is never evaluated.

use std::collections::{BTreeMap, BTreeSet};

use super::Interface;
use crate::types::{Body, Ctor, Fun, Index, Lit, Op, Pat, Term, Type};
use crate::types::{Form, Kind, TypeDef, admits_recursion};

/// Checks every `type let` body of the interface and of its nested modules.
pub(crate) fn validate(interface: &Interface) -> Result<(), String> {
    let mut tree = Tree::default();
    let mut pending = vec![interface];
    while let Some(current) = pending.pop() {
        tree.modules.insert(&current.module);
        pending.extend(current.modules.values());
        for export in &current.exports {
            if let Some(definition) = &export.definition {
                tree.defs
                    .insert((&export.entity.module, &export.entity.name), definition);
            }
        }
        for support in &current.support_types {
            tree.defs.insert(
                (&support.entity.module, &support.entity.name),
                &support.definition,
            );
        }
    }
    for (&(module, name), def) in &tree.defs {
        if let Form::TypeLet {
            body: Some(body),
            recursive,
            ..
        } = &def.form
        {
            tree.body(module, name, &def.kind, body, *recursive)
                .map_err(|why| format!("the equation of `{module}.{name}` {why}"))?;
        }
    }
    Ok(())
}

/// The definitions the interface carries, and the modules it describes.
#[derive(Default)]
struct Tree<'i> {
    modules: BTreeSet<&'i str>,
    defs: BTreeMap<(&'i str, &'i str), &'i TypeDef>,
}

impl Tree<'_> {
    fn body(
        &self,
        module: &str,
        name: &str,
        kind: &Kind,
        body: &Body,
        recursive: bool,
    ) -> Result<(), String> {
        let kinds = arrows(kind);
        if body.params.len() > kinds.len() {
            return Err("takes more parameters than its kind has arrows".to_owned());
        }
        let mut depth = 0;
        for (pat, kind) in body.params.iter().zip(kinds) {
            self.pat(pat)?;
            if !self.fits(pat, kind) {
                return Err(format!(
                    "matches a parameter of kind {kind} with a pattern of another kind"
                ));
            }
            depth += pat.binds();
        }
        self.term(&body.term, depth)?;
        if recursive && admits_recursion(body, module, name).is_err() {
            return Err("calls itself without a smaller argument".to_owned());
        }
        Ok(())
    }

    /// The definition of `module.name` when the interface describes
    /// `module`: there it must be carried, and be of the form `want`.
    fn named(
        &self,
        module: &str,
        name: &str,
        want: fn(&Form) -> bool,
    ) -> Result<Option<&TypeDef>, String> {
        if !self.modules.contains(module) {
            return Ok(None);
        }
        match self.defs.get(&(module, name)) {
            Some(def) if want(&def.form) => Ok(Some(def)),
            _ => Err(format!(
                "names `{module}.{name}`, which the interface does not carry as such"
            )),
        }
    }

    fn pat(&self, pat: &Pat) -> Result<(), String> {
        let Pat::Con(ctor, fields) = pat else {
            if let Pat::Or(alternatives) = pat {
                for alternative in alternatives {
                    if alternative.binds() != 0 {
                        return Err("binds a name in an alternative".to_owned());
                    }
                    self.pat(alternative)?;
                }
            }
            return Ok(());
        };
        let takes = match ctor {
            Ctor::Zero | Ctor::Nil | Ctor::Lit(_) => Some(0),
            Ctor::Succ => Some(1),
            Ctor::Cons => Some(2),
            Ctor::Tuple(n) => Some(*n),
            Ctor::Member { module, name } => self
                .named(module, name, is_member)?
                .map(|def| arrows(member_kind(def)).len()),
            Ctor::Type { module, name } => {
                let rigid = |f: &Form| !matches!(f, Form::TypeLet { .. } | Form::KindMember);
                self.named(module, name, rigid)?;
                None
            }
            Ctor::Let { .. } => return Err("matches a type-level function".to_owned()),
        };
        if takes.is_some_and(|n| n != fields.len()) {
            return Err("matches a constructor with another number of fields".to_owned());
        }
        fields.iter().try_for_each(|field| self.pat(field))
    }

    /// Whether a parameter's pattern can match an index of `kind`.
    fn fits(&self, pat: &Pat, kind: &Kind) -> bool {
        let Pat::Con(ctor, _) = pat else {
            return true;
        };
        match (ctor, kind) {
            (_, Kind::Var(_) | Kind::Meta(_)) => true,
            (Ctor::Zero | Ctor::Succ, _) => *kind == Kind::Nat,
            (Ctor::Nil | Ctor::Cons, _) => matches!(kind, Kind::List(_)),
            (Ctor::Tuple(n), _) => matches!(kind, Kind::Tuple(items) if items.len() == *n),
            (Ctor::Lit(Lit::Int(_)), _) => matches!(kind, Kind::Nat | Kind::Int),
            (Ctor::Lit(Lit::Char(_)), _) => *kind == Kind::Char,
            (Ctor::Lit(Lit::Symbol(_)), _) => *kind == Kind::Symbol,
            (Ctor::Member { module, name }, _) => {
                let member = self.defs.get(&(module.as_str(), name.as_str()));
                member.is_none_or(|def| head(result(member_kind(def))) == head(kind))
            }
            _ => true,
        }
    }

    fn term(&self, term: &Term, depth: usize) -> Result<(), String> {
        match term {
            Term::Var(i) => bound(*i, depth),
            Term::Let { module, name } => self.named(module, name, is_let).map(drop),
            Term::Builtin(_) | Term::Lit(_) => Ok(()),
            Term::Ty(ty, names) => {
                names.iter().try_for_each(|(_, i)| bound(*i, depth))?;
                self.ty(ty)
            }
            Term::List(items) | Term::Tuple(items) => {
                items.iter().try_for_each(|t| self.term(t, depth))
            }
            Term::Lam(lam) => {
                self.pat(&lam.pat)?;
                self.term(&lam.body, depth + lam.pat.binds())
            }
            Term::App(f, a) => {
                self.term(f, depth)?;
                self.term(a, depth)
            }
            Term::If(c, yes, no) => [c, yes, no].iter().try_for_each(|t| self.term(t, depth)),
            Term::Match(subject, arms) => {
                self.term(subject, depth)?;
                for (pat, arm) in arms {
                    self.pat(pat)?;
                    self.term(arm, depth + pat.binds())?;
                }
                Ok(())
            }
            Term::Local(pat, value, rest) => {
                self.pat(pat)?;
                self.term(value, depth)?;
                self.term(rest, depth + pat.binds())
            }
            Term::Op(op, a, b, marker) => {
                // arithmetic says whether it is on `Nat`, a comparison the
                // module of its `Truth`; `?i` is the checker's own, never written
                let arithmetic = matches!(op, Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem);
                let written = if arithmetic {
                    marker.is_empty() || marker == "Nat"
                } else {
                    !marker.starts_with('?')
                };
                if !written {
                    return Err(format!("marks an operator with `{marker}`"));
                }
                self.term(a, depth)?;
                self.term(b, depth)
            }
        }
    }

    /// The calls and closures a type written in a body holds.
    fn ty(&self, ty: &Type) -> Result<(), String> {
        if let Type::Index(index) = ty
            && let Index::Apply { fun, .. } = &**index
        {
            match fun {
                Fun::Let { module, name } => self.named(module, name, is_let).map(drop)?,
                Fun::Closure { lam, env } => {
                    self.pat(&lam.pat)?;
                    self.term(&lam.body, env.len() + lam.pat.binds())?;
                }
                Fun::Thunk { term, env } => self.term(term, env.len())?,
                Fun::Builtin(_) => {}
            }
        }
        let mut found = Ok(());
        ty.for_each_child(&mut |child| {
            if found.is_ok() {
                found = self.ty(child);
            }
        });
        found
    }
}

fn is_let(form: &Form) -> bool {
    matches!(form, Form::TypeLet { .. })
}

fn bound(i: u32, depth: usize) -> Result<(), String> {
    if (i as usize) < depth {
        Ok(())
    } else {
        Err(format!("names the binder {i} where {depth} are bound"))
    }
}

/// The parameters of a kind: what each of its arrows takes.
fn arrows(mut kind: &Kind) -> Vec<&Kind> {
    let mut out = Vec::new();
    while let Kind::Arrow(from, to) | Kind::Fun(from, to) = kind {
        out.push(&**from);
        kind = to;
    }
    out
}

/// What a kind gives after all its arrows.
fn result(mut kind: &Kind) -> &Kind {
    while let Kind::Arrow(_, to) | Kind::Fun(_, to) = kind {
        kind = to;
    }
    kind
}

/// A kind without the arguments it is applied to.
fn head(mut kind: &Kind) -> &Kind {
    while let Kind::App(h, _) = kind {
        kind = h;
    }
    kind
}

#[cfg(test)]
#[path = "equations_tests.rs"]
mod tests;

/// Whether a definition is a member of a kind: of its own, or the one a
/// kind shares its name with, as `Glyph` of `kind Glyph = Glyph Symbol`.
fn is_member(form: &Form) -> bool {
    matches!(
        form,
        Form::KindMember
            | Form::Kind {
                member: Some(_),
                ..
            }
    )
}

/// The kind of a member, from its definition.
fn member_kind(def: &TypeDef) -> &Kind {
    match &def.form {
        Form::Kind {
            member: Some(kind), ..
        } => kind,
        _ => &def.kind,
    }
}
