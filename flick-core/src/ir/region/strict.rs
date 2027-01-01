//! Whether a new part is an expression as the compiler writes one.
//!
//! A checker reads a part as a term or as numbers, and both drop what only a
//! backend reads: how a local is named, how a constructor is represented, which
//! type an expression has. So a part is held to all of that first, whatever its
//! evidence is.

use std::collections::{BTreeSet, HashMap, HashSet};

use flick_ir::{
    Arm, Constructor, Expr, ExprKind, ItemKind, Lit, Module, Pat, Stmt, TypeRef, is_big_integer,
};

use super::{Source, Stale, Taken, part};

impl Source<'_> {
    /// Whether a backend may read the part of `new` at the place of `taken`.
    /// `new` is the module with all its new parts.
    ///
    /// # Errors
    ///
    /// What the compiler would not have written.
    pub(super) fn strict(&self, taken: &Taken, new: &Module) -> Result<(), Stale> {
        let old = self.modules.iter().find(|ir| ir.name == taken.module);
        let old = old.and_then(|ir| part(ir, taken.function, &[]));
        let whole = part(new, taken.function, &[]);
        let part = part(new, taken.function, &taken.place.path);
        let (Some(old), Some(whole), Some(part)) = (old, whole, part) else {
            return Err(Stale::Region);
        };
        let mut found = Ok(());
        part.walk_preorder(&mut |e| {
            if found.is_ok() {
                found = self.expression(taken.module, e);
            }
        });
        (found.and_then(|()| names(new, (old, whole), part))).map_err(Stale::Form)
    }

    /// Whether `e` of the module `own` says what it is, as its parts do for
    /// themselves.
    pub(super) fn expression(&self, own: &str, e: &Expr) -> Result<(), String> {
        // the type of these two is the one of the literal and of the binder
        if e.ty.is_none() && !matches!(e.kind, ExprKind::Lit(_) | ExprKind::Local(_)) {
            return Err("an expression has no type".into());
        }
        match &e.kind {
            ExprKind::Lit(literal) => number(literal),
            ExprKind::Con(constructor) => self.declared(constructor),
            ExprKind::Global { module, name, .. } if module != own => self.shown(own, module, name),
            ExprKind::Tuple(items) => tuple(items.len()),
            ExprKind::Lambda { params, .. } if params.is_empty() => {
                Err("a function takes no argument".into())
            }
            ExprKind::Lambda { params, .. } => (params.iter())
                .try_for_each(|p| self.binders(&p.pat, p.ty.as_ref(), &p.binder_types)),
            ExprKind::Block(stmts, _) => stmts.iter().try_for_each(|stmt| match stmt {
                Stmt::Let {
                    pat,
                    binder_types,
                    value,
                } => self.binders(pat, value.ty.as_ref(), binder_types),
                _ => Ok(()),
            }),
            ExprKind::Match(_, arms) => self.arms(arms),
            ExprKind::Handle(handler) => self.arms(&handler.errors),
            ExprKind::Each {
                pat, binder_types, ..
            } => self.binders(pat, None, binder_types),
            _ => Ok(()),
        }
    }

    /// Whether the module `own` may name `name` of `module`: it is exported, or
    /// the compiler named it in `own` before, as it does with a helper of
    /// derived code. A release build writes no export for the rest.
    fn shown(&self, own: &str, module: &str, name: &str) -> Result<(), String> {
        let modules = self.modules.iter();
        let mut exported =
            (modules.clone().filter(|ir| ir.name == module)).flat_map(|ir| &ir.exports.values);
        if exported.any(|value| value.name == name) {
            return Ok(());
        }
        let mut named = false;
        for item in (modules.filter(|ir| ir.name == own)).flat_map(|ir| &ir.items) {
            item.each_body(&mut |body| {
                body.walk_preorder(&mut |e| {
                    named |= matches!(&e.kind, ExprKind::Global { module: m, name: n, .. }
                        if m == module && n == name);
                });
            });
        }
        (named.then_some(())).ok_or_else(|| format!("`{module}` does not export `{name}`"))
    }

    fn arms(&self, arms: &[Arm]) -> Result<(), String> {
        (arms.iter()).try_for_each(|arm| self.binders(&arm.pat, None, &arm.binder_types))
    }

    /// Whether `pat` is of values that there are, and each name of it has a type:
    /// its own, or that of the value, `ty`.
    fn binders(
        &self,
        pat: &Pat,
        ty: Option<&TypeRef>,
        types: &[(String, TypeRef)],
    ) -> Result<(), String> {
        self.pattern(pat)?;
        let mut names = Vec::new();
        pat.binders(&mut names);
        let whole = ty.is_some() && matches!(pat, Pat::Bind(_));
        let known = |name: &&str| whole || types.iter().any(|(own, _)| own == name);
        match names.into_iter().find(|name| !known(name)) {
            Some(name) => Err(format!("`{name}` has no type")),
            None => Ok(()),
        }
    }

    fn pattern(&self, pat: &Pat) -> Result<(), String> {
        let all = |parts: &[Pat]| parts.iter().try_for_each(|part| self.pattern(part));
        match pat {
            Pat::Wild | Pat::Bind(_) => Ok(()),
            Pat::Lit(literal) => number(literal),
            Pat::Tuple(parts) => tuple(parts.len()).and_then(|()| all(parts)),
            Pat::Or(parts) => all(parts).and_then(|()| alternatives(parts)),
            Pat::List(parts, rest) => {
                all(parts)?;
                rest.as_deref().map_or(Ok(()), |rest| self.pattern(rest))
            }
            Pat::Record(fields) => fields.iter().try_for_each(|(_, part)| self.pattern(part)),
            Pat::Con(constructor, parts) => self.declared(constructor).and_then(|()| all(parts)),
            Pat::As(inner, _) => self.pattern(inner),
        }
    }

    /// Whether the program declares `constructor` as it is here. Its types are
    /// compared with the declaration where the whole program is validated.
    fn declared(&self, constructor: &Constructor) -> Result<(), String> {
        let Constructor {
            module,
            ty,
            name,
            arity,
            rep,
            dicts,
            ..
        } = constructor;
        let types = self.modules.iter().filter(|ir| ir.name == *module);
        let mut found = (types.flat_map(|ir| &ir.types))
            .filter(|decl| decl.name == *ty)
            .flat_map(|decl| &decl.constructors)
            .filter(|decl| decl.name == *name);
        let same = found.next().is_some_and(|decl| {
            (*arity, *dicts, rep) == (decl.fields.len(), decl.constraints.len(), &decl.rep)
        });
        same.then_some(())
            .ok_or_else(|| format!("`{module}.{name}` is not as the program declares it"))
    }
}

fn number(literal: &Lit) -> Result<(), String> {
    match literal {
        Lit::BigInt(digits) if !is_big_integer(digits) => Err(format!("`{digits}` is no integer")),
        _ => Ok(()),
    }
}

/// Whether all of `parts` bind the same names. Only those of the first are
/// counted elsewhere.
fn alternatives(parts: &[Pat]) -> Result<(), String> {
    let names = |part: &Pat| {
        let mut names = Vec::new();
        part.binders(&mut names);
        names
            .into_iter()
            .map(str::to_owned)
            .collect::<BTreeSet<_>>()
    };
    if parts.windows(2).any(|two| names(&two[0]) != names(&two[1])) {
        return Err("the alternatives of a pattern bind different names".into());
    }
    Ok(())
}

fn tuple(parts: usize) -> Result<(), String> {
    if parts < 2 {
        return Err("a tuple has fewer than two parts".into());
    }
    Ok(())
}

/// Whether the names that `part` binds are its own in `whole`, the function that
/// was `old`: the optimizer moves an expression over others and renames nothing.
fn names(module: &Module, (old, whole): (&Expr, &Expr), part: &Expr) -> Result<(), String> {
    let before: HashSet<&str> = bound(old).into_iter().collect();
    let mut times: HashMap<&str, usize> = HashMap::new();
    for name in bound(whole) {
        *times.entry(name).or_default() += 1;
    }
    let of_module: HashSet<&str> = (module.items.iter())
        .flat_map(|item| match &item.kind {
            ItemKind::Value { name, .. } => vec![name.as_str()],
            ItemKind::Foreign(foreign) => vec![foreign.name.as_str()],
            ItemKind::Destructure { pattern, .. } => {
                let mut names = Vec::new();
                pattern.binders(&mut names);
                names
            }
            _ => Vec::new(),
        })
        .collect();
    for name in bound(part) {
        if !before.contains(name) && !is_plain(name) {
            return Err(format!("`{name}` is no name for a new local"));
        }
        if of_module.contains(name) {
            return Err(format!("`{name}` is a name of the module"));
        }
        if times.get(name) != Some(&1) {
            return Err(format!("`{name}` is bound twice in the function"));
        }
    }
    Ok(())
}

/// The names that `e` binds, those of dictionaries too.
fn bound(e: &Expr) -> Vec<&str> {
    let mut names = Vec::new();
    e.each_binder(&mut |name| names.push(name));
    e.walk_preorder(&mut |e| match &e.kind {
        ExprKind::Abstract(dicts, _) => names.extend(dicts.iter().map(String::as_str)),
        ExprKind::Block(stmts, _) => {
            for stmt in stmts {
                if let Stmt::Fun { dicts, .. } = stmt {
                    names.extend(dicts.iter().map(String::as_str));
                }
            }
        }
        _ => {}
    });
    names
}

/// Whether a source program may give a local this name. The compiler writes `$`
/// into the names that it makes up, so a new local is none of them.
fn is_plain(name: &str) -> bool {
    let letter = |c: char| c.is_ascii_alphanumeric() || c == '_';
    name != "_"
        && name.starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
        && name.chars().all(letter)
}
