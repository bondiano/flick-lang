//! What the arrows of a type require, apart from how a signature prints it.

use serde::Serialize;

use crate::types::lang::Lang;
use crate::types::{Elem, Type, show_type};

/// The services and errors on the arrows of a declaration's type, and on the
/// task it returns. No arrow with a row, a row without entries and a row the
/// checker could not work out are three different answers.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "state", rename_all = "kebab-case")]
pub enum EffectRow {
    /// Every arrow is `->`.
    Pure,
    /// Names are qualified with their modules.
    Known {
        services: Vec<String>,
        errors: Vec<String>,
        /// Row variables: what a caller or a handler still decides.
        open: Vec<String>,
    },
    /// Errors in the program leave the row unknown. It is not a pure one.
    Unknown,
}

/// A service or a typed error.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct Effect {
    pub kind: EffectKind,
    /// As a row names it, qualified with its module.
    pub name: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum EffectKind {
    Service,
    Error,
}

impl Effect {
    pub(super) fn new(kind: EffectKind, name: &str) -> Self {
        Self {
            kind,
            name: name.to_owned(),
        }
    }
}

impl EffectRow {
    /// The services and errors it names.
    pub fn effects(&self) -> Vec<Effect> {
        let Self::Known {
            services, errors, ..
        } = self
        else {
            return Vec::new();
        };
        (services.iter().map(|s| Effect::new(EffectKind::Service, s)))
            .chain(errors.iter().map(|e| Effect::new(EffectKind::Error, e)))
            .collect()
    }

    pub fn names(&self, effect: &Effect) -> bool {
        self.effects().contains(effect)
    }

    /// The row of `ty`.
    pub(super) fn of(ty: &Type) -> Self {
        if ty.contains(&mut |t| matches!(t, Type::Error | Type::Meta(_))) {
            return Self::Unknown;
        }
        let mut found = Found::default();
        let mut ty = bare(ty);
        while let Type::Fun {
            effects, result, ..
        } = ty
        {
            if let Some(effects) = effects {
                found.rows(&effects.services, &effects.errors);
            }
            ty = bare(result);
        }
        if let Some((services, errors)) = task(ty) {
            found.rows(services, errors);
        }
        found.finish()
    }

    /// The row with `service` in it: what a call of its operation requires.
    pub(super) fn requiring(self, service: &str) -> Self {
        let (mut services, errors, open) = match self {
            Self::Unknown => return self,
            Self::Pure => (Vec::new(), Vec::new(), Vec::new()),
            Self::Known {
                services,
                errors,
                open,
            } => (services, errors, open),
        };
        insert(&mut services, service);
        Self::Known {
            services,
            errors,
            open,
        }
    }
}

#[derive(Default)]
struct Found {
    any: bool,
    services: Vec<String>,
    errors: Vec<String>,
    open: Vec<String>,
}

impl Found {
    fn rows(&mut self, services: &Type, errors: &Type) {
        self.any = true;
        labels(services, &mut self.services, &mut self.open);
        labels(errors, &mut self.errors, &mut self.open);
    }

    fn finish(self) -> EffectRow {
        if !self.any {
            return EffectRow::Pure;
        }
        EffectRow::Known {
            services: self.services,
            errors: self.errors,
            open: self.open,
        }
    }
}

/// The names of `row` into `names` and its variables into `open`.
pub(super) fn labels(row: &Type, names: &mut Vec<String>, open: &mut Vec<String>) {
    match bare(row) {
        Type::Row(row) => {
            for (label, _) in &row.entries {
                match label {
                    Elem::Named(name) => insert(names, name),
                    // what a stage keeps alive is no requirement of a caller
                    Elem::Live | Elem::Owner | Elem::Provided(_) | Elem::ProvidedAny => {}
                    Elem::Capture(_) | Elem::Error(_) | Elem::Service(_) => {
                        insert(open, &label.short());
                    }
                }
            }
            if let Some(tail) = &row.tail {
                labels(tail, names, open);
            }
        }
        Type::Union(a, b) => {
            labels(a, names, open);
            labels(b, names, open);
        }
        Type::Without { row, gone } => {
            let mut kept = Vec::new();
            labels(row, &mut kept, open);
            for name in kept {
                if !gone.iter().any(|g| g.name() == Some(&name)) {
                    insert(names, &name);
                }
            }
        }
        other => insert(open, &show_type(other)),
    }
}

/// `names` stays sorted, each name once.
fn insert(names: &mut Vec<String>, name: &str) {
    if let Err(at) = names.binary_search_by(|n| n.as_str().cmp(name)) {
        names.insert(at, name.to_owned());
    }
}

/// The type under its quantifiers and captures.
pub(super) fn bare(mut ty: &Type) -> &Type {
    while let Type::Forall { body: inner, .. }
    | Type::Captured { ty: inner, .. }
    | Type::Bounded { ty: inner, .. } = ty
    {
        ty = inner;
    }
    ty
}

/// The rows of `Eff services errors a`.
fn task(ty: &Type) -> Option<(&Type, &Type)> {
    let (head, args) = ty.spine();
    match args[..] {
        [services, errors, _] if head.is_lang(Lang::Eff) => Some((services, errors)),
        _ => None,
    }
}
