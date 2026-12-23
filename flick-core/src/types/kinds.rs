//! Kinds: `Type`, the three effect-row kinds,
//! `Row k` for record fields, labels, regions, constraints, the kinds a
//! `kind` declaration introduces, the kinds of index data (`Nat`, `Int`,
//! `Char`, lists and tuples) and arrows between them. Kinds of type
//! variables are inferred from their positions; what stays open becomes `Type`.

use std::convert::Infallible;
use std::fmt;

use serde::{Deserialize, Serialize};

use super::lang::{self, Lang};
use super::ty::MetaOccurrence;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Kind {
    Type,
    /// A `type module` contract, used by parameterized modules and `Module Sig`.
    Module,
    ServiceRow,
    ErrorRow,
    CaptureRow,
    Symbol,
    Region,
    Constraint,
    /// A service identity: what a `ServiceRow` holds.
    Service,
    /// `Row k`; `Row Type` is the kind of record fields.
    Row(Box<Kind>),
    /// A kind declared with `kind K = A | B`; applied to its arguments
    /// with `App` when the declaration has parameters.
    Named {
        module: String,
        name: String,
    },
    Arrow(Box<Kind>, Box<Kind>),
    /// The arrow of a type-level function: it can be applied, but unlike
    /// a type constructor's `Arrow` it cannot be matched or taken apart. A
    /// constructor goes where a function is expected, not the other way.
    Fun(Box<Kind>, Box<Kind>),
    /// Exact non-negative indices: `0`, `1`, … and `Succ n`.
    Nat,
    /// Exact signed indices.
    Int,
    /// One Unicode scalar.
    Char,
    /// `List k`: a list of indices, not the type `List a` of terms.
    List(Box<Kind>),
    /// `(k1, k2, …)`: a tuple of indices.
    Tuple(Vec<Kind>),
    /// `K k1`: a `kind` declaration with parameters, applied.
    App(Box<Kind>, Box<Kind>),
    /// A variable that a kind signature or a `kind` declaration quantifies;
    /// each use of the declaration takes it fresh.
    Var(String),
    /// An unknown kind while kinds are inferred.
    #[serde(skip)]
    Meta(MetaOccurrence),
}

impl Kind {
    pub fn meta(root: u32) -> Self {
        Self::Meta(MetaOccurrence::legacy(root))
    }

    #[cfg(test)]
    pub(in crate::types) fn legacy_meta_root(&self) -> Option<u32> {
        match self {
            Self::Meta(meta) => meta.legacy_root(),
            _ => None,
        }
    }

    pub(in crate::types) fn inference_meta_root(&self) -> Option<u32> {
        match self {
            Self::Meta(meta) => meta.inference_kind_root(),
            _ => None,
        }
    }

    pub fn has_meta_view(&self) -> bool {
        match self {
            Kind::Meta(meta) => meta.legacy_root().is_none(),
            other => other.parts().iter().any(|k| k.has_meta_view()),
        }
    }

    pub fn arrow(param: Kind, result: Kind) -> Kind {
        Kind::Arrow(Box::new(param), Box::new(result))
    }

    /// `k1 -> … -> kn -> result`.
    pub fn arrows(params: impl DoubleEndedIterator<Item = Kind>, result: Kind) -> Kind {
        params.rev().fold(result, |acc, p| Kind::arrow(p, acc))
    }

    pub fn is_row(&self) -> bool {
        matches!(
            self,
            Kind::ServiceRow | Kind::ErrorRow | Kind::CaptureRow | Kind::Row(_)
        )
    }

    /// The built-in kind a capitalized name in kind position denotes.
    pub fn builtin(name: &str) -> Option<Kind> {
        Some(match name {
            "Type" => Kind::Type,
            "Module" => Kind::Module,
            "ServiceRow" => Kind::ServiceRow,
            "ErrorRow" => Kind::ErrorRow,
            "CaptureRow" => Kind::CaptureRow,
            "FieldRow" => Kind::Row(Box::new(Kind::Type)),
            "Symbol" => Kind::Symbol,
            "Region" => Kind::Region,
            "Constraint" => Kind::Constraint,
            "Nat" => Kind::Nat,
            "Int" => Kind::Int,
            "Char" => Kind::Char,
            _ => return None,
        })
    }
}

impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Kind::Type => f.write_str("Type"),
            Kind::Module => f.write_str("Module"),
            Kind::ServiceRow => f.write_str("ServiceRow"),
            Kind::ErrorRow => f.write_str("ErrorRow"),
            Kind::CaptureRow => f.write_str("CaptureRow"),
            Kind::Symbol => f.write_str("Symbol"),
            Kind::Region => f.write_str("Region"),
            Kind::Constraint => f.write_str("Constraint"),
            Kind::Service => f.write_str("Service"),
            Kind::Row(k) if matches!(**k, Kind::Arrow(..)) => write!(f, "Row ({k})"),
            Kind::Row(k) => write!(f, "Row {k}"),
            // the kind an option of indices is, written as it is written
            Kind::Named { module, name } if lang::is(Lang::RowFieldType, module, name) => {
                f.write_str("Option")
            }
            Kind::Named { name, .. } | Kind::Var(name) => f.write_str(name),
            Kind::Arrow(a, b) | Kind::Fun(a, b)
                if matches!(**a, Kind::Arrow(..) | Kind::Fun(..)) =>
            {
                write!(f, "({a}) -> {b}")
            }
            Kind::Arrow(a, b) | Kind::Fun(a, b) => write!(f, "{a} -> {b}"),
            Kind::Nat => f.write_str("Nat"),
            Kind::Int => f.write_str("Int"),
            Kind::Char => f.write_str("Char"),
            Kind::List(k) => write!(f, "List {}", Atom(k)),
            Kind::Tuple(ks) => {
                let parts: Vec<String> = ks.iter().map(ToString::to_string).collect();
                write!(f, "({})", parts.join(", "))
            }
            Kind::App(head, arg) => write!(f, "{head} {}", Atom(arg)),
            Kind::Meta(_) => f.write_str("_"),
        }
    }
}

/// Unknown kinds of one inference: kinds of a module's declarations or of
/// one signature.
#[derive(Debug, Default)]
pub struct KindStore {
    metas: Vec<Option<Kind>>,
    contexts: Vec<KindContext>,
    active_context: Context,
    active_lexical: Vec<super::ty::LexicalScope>,
    lexical_scopes: Vec<super::ty::LexicalScope>,
    witness_authority: Option<ScopeId>,
    undo: Vec<KindUndo>,
    transactions: Vec<u64>,
    next_transaction: u64,
    /// How many unknowns were solved so far: what resolving a kind gives
    /// changes only with it.
    solved: u64,
}

/// LIFO inference checkpoint. Allocations are append-only even after rollback.
#[derive(Debug)]
pub(in crate::types) struct KindCheckpoint {
    undo: usize,
    allocated: usize,
    transaction: u64,
    context: Context,
    lexical: Vec<super::ty::LexicalScope>,
}

impl KindStore {
    pub fn checkpoint(&mut self) -> KindCheckpoint {
        let transaction = self.next_transaction;
        self.next_transaction = transaction.checked_add(1).expect("few kind transactions");
        self.transactions.push(transaction);
        KindCheckpoint {
            undo: self.undo.len(),
            allocated: self.metas.len(),
            transaction,
            context: self.active_context.clone(),
            lexical: self.active_lexical.clone(),
        }
    }

    pub fn commit(&mut self, checkpoint: KindCheckpoint) {
        assert_eq!(
            self.transactions.last(),
            Some(&checkpoint.transaction),
            "LIFO kind transaction"
        );
        self.transactions.pop();
        if self.transactions.is_empty() {
            self.undo.clear();
        }
        drop(checkpoint.context);
    }

    pub fn rollback(&mut self, checkpoint: KindCheckpoint) {
        assert_eq!(
            self.transactions.last(),
            Some(&checkpoint.transaction),
            "LIFO kind transaction"
        );
        for change in self.undo.drain(checkpoint.undo..).rev() {
            match change {
                KindUndo::Binding(root, previous) => self.metas[root as usize] = previous,
                KindUndo::Context(root, previous) => self.contexts[root as usize] = previous,
            }
        }
        // Diagnostic and Typing data can still refer to newly allocated IDs.
        // Keep the slots, but discard their aborted solutions.
        self.metas[checkpoint.allocated..].fill(None);
        for context in &mut self.contexts[checkpoint.allocated..] {
            context.permitted = Context::default();
            context.lexical.permitted.clear();
        }
        self.active_context = checkpoint.context;
        self.active_lexical = checkpoint.lexical;
        self.transactions.pop();
    }

    pub fn solved(&self) -> u64 {
        self.solved
    }

    fn assign(&mut self, m: u32, kind: Kind) {
        self.solved += 1;
        let slot = &mut self.metas[m as usize];
        if !self.transactions.is_empty() {
            self.undo.push(KindUndo::Binding(m, slot.clone()));
        }
        *slot = Some(kind);
    }

    pub fn fresh(&mut self) -> Kind {
        let root = u32::try_from(self.metas.len()).expect("few kind variables");
        self.metas.push(None);
        self.contexts.push(KindContext {
            canonical: self.active_context.clone(),
            permitted: self.active_context.clone(),
            lexical: super::ty::LexicalRoot::new(&self.active_lexical),
        });
        if !self.active_lexical.is_empty() {
            Kind::Meta(MetaOccurrence::lexical_kind(
                root,
                self.witness_authority.expect("checker kind authority"),
                &self.active_lexical,
            ))
        } else if self.active_context.len() == 0 {
            Kind::meta(root)
        } else {
            Kind::Meta(MetaOccurrence::kind(
                root,
                self.witness_authority.expect("checker-owned kind context"),
                Embedding::identity(&self.active_context),
            ))
        }
    }

    /// Follows solved unknowns, lazily projecting contextual solutions.
    pub fn resolve(&self, kind: &Kind) -> Kind {
        let mut kind = kind.clone();
        loop {
            match &kind {
                Kind::Meta(meta) => {
                    if meta.lexical().is_some() {
                        let Ok(mappings) = self.lexical_mappings(meta) else {
                            return kind;
                        };
                        let Some(solution) = &self.metas[meta.root() as usize] else {
                            return kind;
                        };
                        kind = lexical::transport_kind(solution, &mappings);
                    } else if let Some(root) = meta.legacy_root() {
                        let Some(context) = self.contexts.get(root as usize) else {
                            return kind;
                        };
                        if context.canonical.len() != 0 || !context.lexical.canonical.is_empty() {
                            return kind;
                        }
                        let Some(next) = &self.metas[root as usize] else {
                            return kind;
                        };
                        kind = next.clone();
                    } else {
                        let Ok((root, view)) = self.occurrence(&kind) else {
                            return kind;
                        };
                        let Some(solution) = &self.metas[root as usize] else {
                            return kind;
                        };
                        let Ok(projected) = view.transport_kind_checked(solution) else {
                            return kind;
                        };
                        kind = projected;
                    }
                }
                _ => return kind,
            }
        }
    }

    /// Recursively observe solved kinds without introducing defaults.
    pub fn resolve_deep(&self, kind: &Kind) -> Kind {
        self.resolve(kind).map(|k| self.resolve_deep(k))
    }

    /// Solves every unknown it can; with `default`, open unknowns become `Type`.
    pub fn zonk(&mut self, kind: &Kind, default: bool) -> Kind {
        if !default {
            return self.resolve_deep(kind);
        }
        match self.resolve(kind) {
            Kind::Meta(meta) if meta.inference_kind_root().is_some() => {
                self.assign(
                    meta.inference_kind_root().expect("inference kind default"),
                    Kind::Type,
                );
                Kind::Type
            }
            other => other.map(|k| self.zonk(k, default)),
        }
    }

    /// `Err` with both kinds as far as they are known.
    pub fn unify(&mut self, a: &Kind, b: &Kind) -> Result<(), (Kind, Kind)> {
        let checkpoint = self.checkpoint();
        let result = self.unify_inner(a, b);
        if result.is_ok() {
            self.commit(checkpoint);
        } else {
            self.rollback(checkpoint);
        }
        result
    }

    fn unify_inner(&mut self, a: &Kind, b: &Kind) -> Result<(), (Kind, Kind)> {
        let (a, b) = (self.resolve(a), self.resolve(b));
        let candidate = if let Kind::Meta(meta) = &a {
            meta.inference_kind_root().map(|_| (meta, &b))
        } else {
            None
        }
        .or_else(|| {
            if let Kind::Meta(meta) = &b {
                meta.inference_kind_root().map(|_| (meta, &a))
            } else {
                None
            }
        });
        if let Some((meta, other)) = candidate {
            let m = meta.root();
            let failure = || (a.clone(), b.clone());
            let mappings = self.lexical_mappings(meta).map_err(|()| failure())?;
            if other.inference_meta_root() == Some(m) {
                let Kind::Meta(other) = other else {
                    unreachable!("kind root")
                };
                let other_view = self.lexical_mappings(other).map_err(|()| failure())?;
                if meta == other {
                    return Ok(());
                }
                let mut context = self.contexts[m as usize].clone();
                context.lexical.permitted.retain(|id| {
                    let left = mappings
                        .iter()
                        .find(|(from, _)| from.id == *id)
                        .map(|(_, target)| target);
                    let right = other_view
                        .iter()
                        .find(|(from, _)| from.id == *id)
                        .map(|(_, target)| target);
                    left.is_some() && left == right
                });
                self.write_context(m, context);
                return Ok(());
            }
            if self.occurs(m, other) {
                return Err((self.zonk(&a, false), self.zonk(&b, false)));
            }
            let allowed = mappings
                .iter()
                .map(|(_, target)| target.clone())
                .collect::<Vec<_>>();
            let solution = self
                .restrict_lexical(other, &allowed, &[])
                .map_err(|()| failure())?;
            let inverse = mappings
                .iter()
                .map(|(from, to)| (to.clone(), from.clone()))
                .collect::<Vec<_>>();
            self.assign(m, lexical::transport_kind(&solution, &inverse));
            return Ok(());
        }
        match (&a, &b) {
            (Kind::Row(x), Kind::Row(y)) | (Kind::List(x), Kind::List(y)) => self.unify_inner(x, y),
            (Kind::Arrow(a1, b1), Kind::Arrow(a2, b2))
            | (Kind::Fun(a1, b1), Kind::Fun(a2, b2))
            | (Kind::App(a1, b1), Kind::App(a2, b2)) => {
                self.unify_inner(a1, a2)?;
                self.unify_inner(b1, b2)
            }
            (Kind::Tuple(xs), Kind::Tuple(ys)) if xs.len() == ys.len() => xs
                .iter()
                .zip(ys)
                .try_for_each(|(x, y)| self.unify_inner(x, y)),
            _ if a == b => Ok(()),
            _ => Err((self.zonk(&a, false), self.zonk(&b, false))),
        }
    }

    fn occurs(&self, m: u32, kind: &Kind) -> bool {
        match self.resolve(kind) {
            Kind::Meta(meta) => meta.inference_kind_root() == Some(m),
            other => other.parts().iter().any(|k| self.occurs(m, k)),
        }
    }
}

include!("kinds/context.rs");
include!("kinds/shape.rs");
include!("kinds/lexical.rs");

#[cfg(test)]
mod transaction_tests {
    use super::{Kind, KindStore};

    #[test]
    fn a_later_arrow_mismatch_restores_earlier_kind_bindings() {
        let mut kinds = KindStore::default();
        let variable = kinds.fresh();
        let left = Kind::arrow(variable.clone(), Kind::Type);
        let right = Kind::arrow(Kind::Symbol, Kind::Region);
        assert!(kinds.unify(&left, &right).is_err());
        assert_eq!(kinds.resolve(&variable), variable);
    }

    #[test]
    fn nested_commits_still_rollback_with_the_outer_attempt() {
        let mut kinds = KindStore::default();
        let original = kinds.fresh();
        let outer = kinds.checkpoint();
        assert!(kinds.unify(&original, &Kind::Region).is_ok());
        let inner = kinds.checkpoint();
        let allocated = kinds.fresh();
        assert!(kinds.unify(&allocated, &Kind::Symbol).is_ok());
        kinds.commit(inner);
        kinds.rollback(outer);
        assert_eq!(kinds.resolve(&original), original);
        assert_eq!(kinds.resolve(&allocated), allocated);
        assert_eq!(kinds.fresh(), Kind::meta(2));
        assert!(kinds.unify(&allocated, &Kind::Type).is_ok());
    }

    #[test]
    fn rollback_restores_defaulting_and_retains_preexisting_solutions() {
        let mut kinds = KindStore::default();
        let solved = kinds.fresh();
        let open = kinds.fresh();
        assert!(kinds.unify(&solved, &Kind::Region).is_ok());
        let checkpoint = kinds.checkpoint();
        assert_eq!(kinds.zonk(&open, true), Kind::Type);
        kinds.rollback(checkpoint);
        assert_eq!(kinds.resolve(&open), open);
        assert_eq!(kinds.resolve(&solved), Kind::Region);
    }
}
