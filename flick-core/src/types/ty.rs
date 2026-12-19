//! Types as the checker and `.iface` see them. A type in an interface is
//! closed: it holds no unification variables, skolems or error markers.

use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use serde::{Deserialize, Serialize};

use super::elem::{Atom, Elem, Label};
use super::kinds::Kind;
use super::lang::{self, Lang};
use crate::source::Span;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Type {
    /// A named type constructor: `Float`, `Option`, a service or an error.
    Con {
        module: String,
        name: String,
    },
    /// A variable bound by an enclosing `forall`.
    Var(String),
    /// A label at the type level, of kind `Symbol`: `"name"`.
    Symbol(String),
    /// An index of a kind of data, or a type-level function: [`Index`].
    Index(Box<Index>),
    App {
        head: Box<Type>,
        arg: Box<Type>,
    },
    /// `a -> b` when `effects` is `None`, `a ->{r; e} b` otherwise; an empty
    /// row never makes a runtime arrow pure.
    Fun {
        #[serde(default, skip_serializing_if = "ParamName::is_none")]
        param_name: ParamName,
        param: Box<Type>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        effects: Option<Box<Effects>>,
        result: Box<Type>,
    },
    /// `erased W`: compile-time-only witness parameter erased from runtime ABI (#1665).
    Erased(Box<Type>),
    Tuple(Vec<Type>),
    /// An exact record; open when its row has a tail.
    Record(Row),
    /// A row on its own: services, errors, or the tail of a record.
    Row(Row),
    /// `r1 + r2`.
    Union(Box<Type>, Box<Type>),
    /// What `row` stands for without the elements named `gone`: the tail of
    /// `{-S | r}`. A row that is known is that row without them, so only a
    /// row variable keeps this form.
    Without {
        row: Box<Type>,
        gone: Vec<Elem>,
    },
    /// `T^c`: a qualifier on a value's captures or a stored type qualification.
    /// A bare type permits only captures exposed by its complete type.
    Captured {
        ty: Box<Type>,
        captures: Box<Type>,
        /// Interpreted at a value boundary after inference, rather than as
        /// an explicitly declared or stored type qualification.
        value: bool,
        #[serde(default, skip_serializing_if = "Elided::is_no")]
        elided: Elided,
    },
    /// A capture bound on a complete generic type, not an extra hidden
    /// qualifier. Substitution must keep the underlying type's qualifiers.
    Bounded {
        ty: Box<Type>,
        captures: Box<Type>,
    },
    Forall {
        vars: Vec<Binder>,
        /// Class constraints, kept for class resolution.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        constraints: Vec<Type>,
        body: Box<Type>,
    },
    /// `exists K : Sig. T`: a value and a hidden module witness packaged
    /// together. Abstract `K.Member` references in `body` use `$exists:K`.
    Exists {
        #[serde(skip)]
        scope: Scope,
        binder: String,
        contract: Box<Type>,
        body: Box<Type>,
    },
    /// A unification variable.
    #[serde(skip)]
    Meta(MetaOccurrence),
    /// A rigid variable: a quantified variable while its body is checked.
    #[serde(skip)]
    Skolem(u32),
    /// Stands for a type that already produced a diagnostic; unifies with anything.
    #[serde(skip)]
    Error,
}

/// Source-level usage class of a declared type or quantified type variable.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Ownership {
    /// May be duplicated and implicitly discarded (`Dup` and `Discard`).
    #[default]
    Unrestricted,
    /// Cannot be duplicated, may be implicitly discarded (`Discard`, no `Dup`).
    Affine,
    /// Must be transferred or consumed once (neither `Dup` nor `Discard`).
    Linear,
}

impl Ownership {
    pub fn is_unrestricted(&self) -> bool {
        *self == Self::Unrestricted
    }

    pub fn allows_dup(self) -> bool {
        matches!(self, Self::Unrestricted)
    }

    pub fn allows_discard(self) -> bool {
        matches!(self, Self::Unrestricted | Self::Affine)
    }

    /// Whether a binder/type with `self` satisfies a position expecting `expected`.
    /// More polymorphic binders (`Linear`) satisfy more restrictive ones (`Affine`, `Unrestricted`).
    pub fn satisfies_binder(self, expected: Self) -> bool {
        matches!(
            (self, expected),
            (Self::Linear, _)
                | (Self::Affine, Self::Affine | Self::Unrestricted)
                | (Self::Unrestricted, Self::Unrestricted)
        )
    }

    /// Whether a concrete type with `self` provides at least the permissions promised by `contract`.
    /// More permissive types (`Unrestricted`) satisfy more restrictive contracts (`Affine`, `Linear`).
    pub fn satisfies_contract(self, contract: Self) -> bool {
        matches!(
            (self, contract),
            (Self::Unrestricted, _)
                | (Self::Affine, Self::Affine | Self::Linear)
                | (Self::Linear, Self::Linear)
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Binder {
    pub name: String,
    pub kind: Kind,
    #[serde(default, skip_serializing_if = "Ownership::is_unrestricted")]
    pub ownership: Ownership,
}

impl Binder {
    pub fn new(name: String, kind: Kind) -> Self {
        Self {
            name,
            kind,
            ownership: Ownership::Unrestricted,
        }
    }

    pub fn with_ownership(name: String, kind: Kind, ownership: Ownership) -> Self {
        Self {
            name,
            kind,
            ownership,
        }
    }
}

/// `{services; errors}` of a runtime arrow.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Effects {
    pub services: Type,
    pub errors: Type,
    /// Whether the stage is [`Stage::Sync`]: decided where the arrow is
    /// written (see [`Effects::new`]), so a row variable solved later to
    /// `Atom.Read` keeps the runtime stage its function was compiled with.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub sync: bool,
    /// Calling-convention metadata for intrinsically synchronous rows on the
    /// native runtime. Ordinary closed rows remain preemptible; absence of an
    /// `Async` operation does not promise termination. No part of the type:
    /// `sync` still says what unifies, and runtime calls adapt either stage.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub direct: bool,
    /// Output service row of a `Layer.run` provider scope carried by this
    /// runtime arrow, so invoking it through an alias, pipe, or binding
    /// enforces `FLICK-G003` provider-lifetime soundness. No part of type
    /// equality; omitted from interfaces unless present.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub provides: Option<Type>,
    /// Where the row is written, for a fix that adds to it.
    #[serde(skip)]
    pub written: Written,
}

impl PartialEq for Effects {
    fn eq(&self, other: &Effects) -> bool {
        self.services == other.services && self.errors == other.errors && self.sync == other.sync
    }
}

impl Eq for Effects {}

impl Hash for Effects {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.services.hash(state);
        self.errors.hash(state);
        self.sync.hash(state);
    }
}

/// Where to edit an effect row and what is already there.
/// No part of the type: every two are equal.
#[derive(Debug, Clone, Default)]
pub struct Written(pub Option<Box<(Span, Shape)>>);

impl PartialEq for Written {
    fn eq(&self, _: &Written) -> bool {
        true
    }
}

impl Eq for Written {}

impl Hash for Written {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

/// What the services of a written effect row are.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    /// `->{}`.
    Empty,
    /// `->{; E}`.
    NoServices,
    /// `->{A | r; e}`, or a row `{A | r}`.
    Items,
    /// The name in `->Set`, replaced by a braced row when adding a service.
    NamedSet,
    /// `->{r; e}`.
    TailOnly,
    /// The row `{}`.
    EmptyRow,
    /// The row `none`, which the services replace in braces of their own.
    None,
    /// `none` in braces, as in `->{none; E}`, which the services replace.
    NoneInBraces,
}

impl Written {
    /// Constructs a written location.
    pub fn some(span: Span, shape: Shape) -> Self {
        Self(Some(Box::new((span, shape))))
    }

    /// Returns the written span and shape, if present.
    pub fn get(&self) -> Option<(Span, Shape)> {
        self.0.as_deref().copied()
    }

    /// The text that adds `services` to the row, with where it goes.
    pub fn adding(&self, services: &str, source: &str) -> Option<(Span, String)> {
        let (at, shape) = self.get()?;
        let text = match shape {
            Shape::Empty | Shape::NoServices | Shape::EmptyRow | Shape::NoneInBraces => {
                services.to_owned()
            }
            Shape::Items => format!("{services}, "),
            Shape::NamedSet => format!("{{{services}, ...{}}}", source.get(at.range())?),
            Shape::TailOnly => format!("{services} | "),
            Shape::None => format!("{{{services}}}"),
        };
        Some((at, text))
    }
}

pub use flick_ir::Stage;

impl Effects {
    /// The rows of an arrow as written: Sync when its services are a closed
    /// row of services marked `@sync` and its errors none.
    pub fn new(services: Type, errors: Type) -> Effects {
        let sync = sync_rows(&services, &errors);
        Effects {
            services,
            errors,
            sync,
            direct: false,
            provides: None,
            written: Written::default(),
        }
    }

    pub fn stage(&self) -> Stage {
        if self.sync || self.direct {
            Stage::Sync
        } else {
            Stage::Runtime
        }
    }
}

/// The stage of an arrow with `effects`.
pub fn stage_of(effects: Option<&Effects>) -> Stage {
    effects.map_or(Stage::Pure, Effects::stage)
}

/// The labels of a row without a variable or a meta in it.
fn closed_labels(row: &Type) -> Option<Vec<&Elem>> {
    let Type::Row(r) = row else { return None };
    let mut labels: Vec<&Elem> = r.entries.iter().map(|(l, _)| l).collect();
    if let Some(tail) = &r.tail {
        labels.extend(closed_labels(tail)?);
    }
    Some(labels)
}

/// Whether `services` and `errors` make a Sync stage. `Live` is no service:
/// what a stage needs live runs nothing.
pub fn sync_rows(services: &Type, errors: &Type) -> bool {
    closed_labels(services).is_some_and(|mut l| {
        l.retain(|l| **l != Elem::Live);
        !l.is_empty()
            && l.iter().all(|l| {
                let sync = &lang::table().sync;
                // local state never suspends either
                l.name() == Some(super::local_storage::STATE)
                    || sync.iter().any(|s| l.name() == Some(&s.label))
            })
    }) && closed_labels(errors).is_some_and(|l| l.is_empty())
}

/// Entries sorted by label, each label once. A field row labels entries with
/// field names; a service or error row with the element's qualified name.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Row {
    pub entries: Vec<(Elem, Type)>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tail: Option<Box<Type>>,
    /// Optional field labels (`field? : T`); `None` when empty, sorted/deduped when present.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub optional: Option<Box<Vec<Elem>>>,
    /// Where the row is written as a type, `none` or `{…}`, for a fix that
    /// adds to it.
    #[serde(skip)]
    pub written: Written,
}

impl Row {
    /// Field names in the order used by `Record.labels` on every target.
    pub(in crate::types) fn field_labels(&self) -> Vec<String> {
        let mut labels: Vec<_> = self
            .entries
            .iter()
            .map(|(label, _)| label.to_string())
            .collect();
        flick_ir::sort_strings_utf16(&mut labels);
        labels
    }

    /// Sorts the entries of a row by label. Every row is sorted here: a
    /// sort is compiled once for each comparison it is given, and one
    /// written in each place is some kilobytes of the same code each time.
    #[inline(never)]
    pub fn sort_entries(entries: &mut [(Elem, Type)]) {
        if entries.len() < 2 {
            return;
        }
        let order = flick_ir::sort_indices(entries.len(), &|i, j| entries[i].0.cmp(&entries[j].0));
        flick_ir::apply_order(entries, order);
    }

    /// Sorts the entries by label.
    pub fn sort(&mut self) {
        Row::sort_entries(&mut self.entries);
    }

    pub fn closed(mut entries: Vec<(Elem, Type)>) -> Row {
        Row::sort_entries(&mut entries);
        Row {
            entries,
            tail: None,
            ..Row::default()
        }
    }

    pub fn get(&self, label: &(impl Label + ?Sized)) -> Option<&Type> {
        self.entries
            .binary_search_by(|(l, _)| label.against(l))
            .ok()
            .map(|i| &self.entries[i].1)
    }
}

/// A row taken apart by [`Store::normalize`](super::unify::Store::normalize).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Norm {
    /// Sorted by label, each label once.
    pub entries: Vec<(Elem, Type)>,
    /// Row variables, unknown rows and error markers the row extends.
    pub tails: Vec<Type>,
}

impl Norm {
    /// Sorts the entries by label, as [`Row::sort_entries`] does.
    pub fn sort(&mut self) {
        Row::sort_entries(&mut self.entries);
    }

    pub fn get(&self, label: &(impl Label + ?Sized)) -> Option<&Type> {
        self.entries
            .binary_search_by(|(l, _)| label.against(l))
            .ok()
            .map(|i| &self.entries[i].1)
    }

    /// The row as one type: `{A, B | r + s}`, or just `r` without entries.
    pub fn into_type(self) -> Type {
        let tail = self
            .tails
            .into_iter()
            .reduce(|a, b| Type::Union(Box::new(a), Box::new(b)));
        match tail {
            Some(tail) if self.entries.is_empty() => tail,
            tail => Type::Row(Row {
                entries: self.entries,
                tail: tail.map(Box::new),
                ..Row::default()
            }),
        }
    }
}

/// `tail` of a row without the elements named `gone`: a tail already less
/// some names is less these too.
pub fn without(tail: Type, gone: &[Elem]) -> Type {
    let (row, mut all) = match tail {
        Type::Error => return Type::Error,
        Type::Without { row, gone } => (row, gone),
        other => (Box::new(other), Vec::new()),
    };
    all.extend(gone.iter().cloned());
    all.sort();
    all.dedup();
    Type::Without { row, gone: all }
}

/// The label of a region, or of a type variable whose captures are meant, in
/// a capture row. It follows the element, which unification may still
/// change, so rows relabel such entries whenever they are taken apart.
pub fn capture_label(t: &Type) -> Option<Elem> {
    Atom::of(t).map(Elem::Capture)
}

/// The label of a type variable as an element of an error row, `{t | e}`.
/// It follows the element until the variable stands for an error type,
/// which is then labelled by its name like any other.
pub fn error_label(t: &Type) -> Option<Elem> {
    match t.spine().0 {
        Type::Con { module, name } => Some(Elem::Named(format!("{module}.{name}"))),
        head => Atom::of(head).map(Elem::Error),
    }
}

/// A service atom supplied by a static module may still be a bound variable.
/// Its row key must follow that variable when the witness is instantiated.
pub fn service_label(t: &Type) -> Option<Elem> {
    match t.spine().0 {
        Type::Con { module, name } => Some(Elem::Named(format!("{module}.{name}"))),
        head => Atom::of(head).map(Elem::Service),
    }
}

impl Type {
    pub fn con(module: &str, name: &str) -> Type {
        Type::Con {
            module: module.to_owned(),
            name: name.to_owned(),
        }
    }

    /// The type constructor the lang item `item` names.
    pub fn lang(item: Lang) -> Type {
        let item = lang::item(item);
        Type::con(&item.module, &item.name)
    }

    /// Whether this is the type constructor the lang item `item` names.
    pub fn is_lang(&self, item: Lang) -> bool {
        matches!(self, Type::Con { module, name } if lang::is(item, module, name))
    }

    /// `head arg`; a type-level function takes the argument into its call.
    pub fn app(head: Type, arg: Type) -> Type {
        match head {
            Type::Index(index) if matches!(*index, Index::Apply { .. }) => {
                let Index::Apply { fun, mut args } = *index else {
                    unreachable!("a call")
                };
                args.push(arg);
                Type::Index(Box::new(Index::Apply { fun, args }))
            }
            head => Type::App {
                head: Box::new(head),
                arg: Box::new(arg),
            },
        }
    }

    pub fn apps(head: Type, args: impl IntoIterator<Item = Type>) -> Type {
        args.into_iter().fold(head, Type::app)
    }

    pub fn pure_fun(param: Type, result: Type) -> Type {
        Type::Fun {
            param_name: ParamName::none(),
            param: Box::new(param),
            effects: None,
            result: Box::new(result),
        }
    }

    pub fn fun(param: Type, effects: Option<Box<Effects>>, result: Type) -> Type {
        Type::Fun {
            param_name: ParamName::none(),
            param: Box::new(param),
            effects,
            result: Box::new(result),
        }
    }

    pub fn empty_row() -> Type {
        Type::Row(Row::default())
    }

    /// Where this row is written, when it is a row written as a type.
    pub fn written(&self) -> Written {
        match self {
            Type::Row(r) => r.written.clone(),
            _ => Written::default(),
        }
    }

    /// The function head without collecting the arguments.
    pub(in crate::types) fn application_head(&self) -> &Type {
        let mut ty = self;
        while let Type::App { head, .. } = ty {
            ty = head;
        }
        ty
    }

    /// The head constructor and arguments of an application.
    pub fn spine(&self) -> (&Type, Vec<&Type>) {
        let mut args = Vec::new();
        let mut head = self;
        while let Type::App { head: h, arg } = head {
            args.push(&**arg);
            head = h;
        }
        args.reverse();
        (head, args)
    }
}

include!("ty/traversal.rs");

impl Type {}

mod elided;
pub use elided::Elided;

mod param_name;
pub use param_name::ParamName;

mod index;
mod index_serde;
mod index_walk;
pub use index::{Body, Builtin, Ctor, Fun, Index, Lam, Lit, Op, Pat, Term};
pub(crate) use index_serde::body_option;

/// What the type level is built of, for the crates that read it.
pub mod level {
    pub use super::index::{Body, Builtin, Ctor, Fun, Index, Lit, Op, Pat, Term};
    pub use super::index_walk::{Rename, Visit};
}

#[cfg(test)]
mod tests;

pub(in crate::types) mod scope;
pub use scope::{Scope, ScopeId};

mod meta;
pub use meta::MetaOccurrence;
pub(in crate::types) use meta::lexical_reference_allowed;
pub(in crate::types) use meta::{LexicalCoordinate, LexicalRoot, LexicalScope};

pub(in crate::types) mod carrier;
