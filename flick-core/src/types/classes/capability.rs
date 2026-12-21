//! Compiler-derived, sealed storage capabilities: `DeepImmutable a`,
//! `Share a` and `Send a`.
//!
//! Each is derived from everything a value of `a` can reach: its fields, the
//! payloads of its constructors and the arguments of the types it is made
//! of. `DeepImmutable` holds when nothing
//! reachable is mutable: no `mut` or `atomic` field, `Ref`, `Local` or
//! `Owned`. `Share` lets several execution owners hold one value at once:
//! the value is `Dup`, and its only mutable state is `atomic` fields whose
//! payload is `Share`. `Send` lets a value move to another owner: a `Share`
//! value, or an exclusive owner whose contents are `Send`. A `Ref` or a
//! `Local` handle is neither. An opaque type is derived from its
//! representation, and its importers read the contract its module
//! publishes. A type whose representation typing cannot see, one without a
//! body or a native one, has only the contracts its `@capability`
//! attributes declare.

mod contract;
mod declared;
mod nominal;
mod reach;

pub(in crate::types) use declared::unreviewed_claims;

use super::ownership::kind_supports_ownership;
use super::solve::{Givens, Outcome};
use super::{Dict, args_of};
use crate::diagnostics::{Code, codes};
use crate::syntax::fields::FieldMode;
use crate::types::Checker;
use crate::types::elem::Elem;
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};
use crate::types::local_storage::slot_parts;
use crate::types::ty::{Norm, Row, Type};
use crate::types::type_let::waits;

const MAX_DEPTH: usize = 128;

/// What code a value runs, as a diagnostic names it.
#[derive(Clone, Copy)]
enum Runs {
    Function,
    Computation,
    Module,
    Keeps,
}
const CLASSES: [Lang; 3] = [Lang::Send, Lang::Share, Lang::DeepImmutable];

pub(in crate::types) fn capability_class(module: &str, name: &str) -> Option<Lang> {
    CLASSES
        .into_iter()
        .find(|&class| lang::is(class, module, name))
}

pub(in crate::types) fn is_capability_constraint(c: &Type) -> bool {
    capability_of(c).is_some()
}

/// The class of a capability constraint and the type it is asked of.
pub(in crate::types) fn capability_of(c: &Type) -> Option<(Lang, &Type)> {
    CLASSES.into_iter().find_map(|class| {
        let arg = args_of(c, class)?.first().copied()?;
        Some((class, arg))
    })
}

/// The error for a value that lacks `class`: one code per class.
pub(in crate::types) const fn capability_code(class: Lang) -> Code {
    match class {
        Lang::Send => codes::T120,
        Lang::Share => codes::T121,
        _ => codes::T122,
    }
}

/// Why a program cannot declare an instance of the capability `class`.
pub(in crate::types) fn sealed_capability(class: &str) -> String {
    format!(
        "`{class}` is compiler-derived and sealed: the compiler derives it from what a value of the type can reach"
    )
}

/// The class as the program spells it.
pub(in crate::types) fn class_name(class: Lang) -> &'static str {
    lang::table()
        .find(class)
        .map_or_else(|| class.name(), |item| item.name.as_str())
}

/// How one part of a value fares.
enum Verdict {
    Holds,
    /// A type that is not known yet keeps it open.
    Stuck,
    /// Why it fails, with the path to the part that fails.
    Fails(String),
}

impl Verdict {
    /// Notes one more part: a failure ends the check.
    fn failed(self, stuck: &mut bool) -> Option<Self> {
        match self {
            Self::Holds => None,
            Self::Stuck => {
                *stuck = true;
                None
            }
            fails @ Self::Fails(_) => Some(fails),
        }
    }

    /// A derivation that gave up: the path would be as long as the type.
    fn too_large() -> Self {
        Self::Fails(
            "its parts unfold into ever larger types, as when an argument grows on each level, and the check gives up".to_owned(),
        )
    }

    const fn settled(stuck: bool) -> Self {
        if stuck { Self::Stuck } else { Self::Holds }
    }
}

/// A derivation in progress.
struct Walk {
    class: Lang,
    /// The nominal types being unfolded, with the class asked of each. Each
    /// is assumed to hold while it is unfolded: values are finite, so a
    /// recursive occurrence of the same type reaches only smaller values.
    seen: Vec<(Type, Lang)>,
    /// How many named types it has unfolded.
    unfolds: usize,
    /// How the checked type reaches the current part.
    path: Vec<String>,
    /// The native type whose covering body, not its claims, is checked.
    covering: Option<(String, String)>,
    /// When the walk asks what a value reaches rather than what it is: the
    /// variables of the walked type, whose values bring their own reach.
    reach: Option<Vec<Type>>,
    /// Inside a qualifier, which bounds what the functions and computations
    /// of the part capture.
    bounded: bool,
    /// Whether an unsolved type meta is treated as holding in a reach walk:
    /// `true` while waiting for inference, `false` before irreversibly closing
    /// a qualifier against a bare type.
    count_metas: bool,
}

impl Walk {
    const fn new(class: Lang) -> Self {
        Self {
            class,
            seen: Vec::new(),
            unfolds: 0,
            path: Vec::new(),
            covering: None,
            reach: None,
            bounded: false,
            count_metas: true,
        }
    }

    /// A walk asking whether a value of `ty` reaches storage that only its
    /// owner may use, apart from what the variables of `ty` stand for.
    fn reach(ty: &Type, bounded: bool) -> Self {
        let mut free = Vec::new();
        ty.visit(&mut |t| {
            if matches!(t, Type::Var(_) | Type::Skolem(_)) && !free.contains(t) {
                free.push(t.clone());
            }
        });
        Self {
            reach: Some(free),
            bounded,
            ..Self::new(Lang::Send)
        }
    }

    /// Like [`Self::reach`], but leaves unsolved type metas `Stuck` instead of
    /// assuming they reach no owner-local storage.
    fn reach_known(ty: &Type, bounded: bool) -> Self {
        Self {
            count_metas: false,
            ..Self::reach(ty, bounded)
        }
    }

    /// Whether `t`, a variable or a type not inferred yet, holds in a reach
    /// walk: what it stands for is counted where it occurs, as long as only
    /// `Send` is asked of it.
    fn counted(&self, t: &Type) -> bool {
        self.class == Lang::Send
            && self.reach.as_ref().is_some_and(|free| {
                (self.count_metas && matches!(t, Type::Meta(_))) || free.contains(t)
            })
    }

    /// A part that fails as a whole, `shown`: `what` says why, after its
    /// subject.
    fn part(&self, shown: &str, what: &str) -> Verdict {
        if self.path.is_empty() {
            Verdict::Fails(format!("it {what}"))
        } else {
            self.fails(format!("`{shown}` {what}"))
        }
    }

    fn fails(&self, what: String) -> Verdict {
        if self.path.is_empty() {
            Verdict::Fails(what)
        } else {
            Verdict::Fails(format!("{what}, reached through {}", self.path.join(", ")))
        }
    }
}

impl Checker<'_> {
    pub(super) fn solve_capability(
        &self,
        c: &Type,
        args: &[Type],
        givens: &Givens,
        class: Lang,
    ) -> Outcome {
        let [ty] = args else {
            return Outcome::Missing(c.clone(), None);
        };
        match self.capability(ty, givens, &mut Walk::new(class), 0) {
            Verdict::Holds => Outcome::Solved(Dict::Primitive {
                constraint: self.show_exact(c),
                labels: Vec::new(),
            }),
            Verdict::Stuck => Outcome::Stuck,
            // the report asks for the constraint on a bare variable
            Verdict::Fails(_)
                if matches!(self.resolve_no_alias(ty, 0), Type::Skolem(_) | Type::Var(_)) =>
            {
                Outcome::Missing(c.clone(), None)
            }
            Verdict::Fails(why) => Outcome::Missing(c.clone(), Some(why)),
        }
    }

    /// Whether `class` holds for `ty` under `givens`.
    pub(in crate::types) fn has_capability(&self, ty: &Type, givens: &Givens, class: Lang) -> bool {
        matches!(
            self.capability(ty, givens, &mut Walk::new(class), 0),
            Verdict::Holds
        )
    }

    fn capability(&self, ty: &Type, givens: &Givens, walk: &mut Walk, depth: usize) -> Verdict {
        if depth > MAX_DEPTH {
            return Verdict::too_large();
        }
        let resolved = self.resolve_qualified(ty, 0);
        if resolved.contains(&mut |t| matches!(t, Type::Error)) {
            return Verdict::Holds;
        }
        if self.givens_imply_capability(givens, walk.class, &resolved) {
            return Verdict::Holds;
        }
        if matches!(resolved, Type::Meta(_)) || waits(&resolved) {
            if walk.counted(&resolved) {
                return Verdict::Holds;
            }
            return Verdict::Stuck;
        }
        match &resolved {
            // compile-time only: there is no value to hold
            Type::Symbol(_)
            | Type::Index(_)
            | Type::Union(..)
            | Type::Without { .. }
            | Type::Erased(_) => Verdict::Holds,
            Type::Fun { .. } => Self::captured_code(&self.show(&resolved), Runs::Function, walk),
            Type::Exists { .. } => Self::captured_code(&self.show(&resolved), Runs::Module, walk),
            Type::Forall {
                vars,
                constraints,
                body,
            } => {
                let mut local = givens.to_vec();
                for c in constraints {
                    local.push((c.clone(), Dict::Given(self.show_exact(c))));
                }
                for v in vars.iter().filter(|v| kind_supports_ownership(&v.kind)) {
                    let c = Type::app(Type::lang(walk.class), Type::Var(v.name.clone()));
                    let shown = self.show_exact(&c);
                    local.push((c, Dict::Given(shown)));
                }
                self.capability(body, &local, walk, depth + 1)
            }
            Type::Record(row) | Type::Row(row) => {
                self.row_capability(row, givens, walk, depth, false)
            }
            Type::Tuple(items) => {
                let mut stuck = false;
                for (i, item) in items.iter().enumerate() {
                    walk.path.push(format!("item {}", i + 1));
                    let verdict = self.capability(item, givens, walk, depth + 1);
                    walk.path.pop();
                    if let Some(fails) = verdict.failed(&mut stuck) {
                        return fails;
                    }
                }
                Verdict::settled(stuck)
            }
            Type::Skolem(_) | Type::Var(_) if walk.counted(&resolved) => Verdict::Holds,
            Type::Skolem(_) | Type::Var(_) => self.unproven(&resolved, walk),
            Type::Con { .. } | Type::App { .. } => {
                self.nominal_capability(&resolved, givens, walk, depth)
            }
            Type::Captured { ty, captures, .. } | Type::Bounded { ty, captures } => {
                // a reach walk counts the qualifier where the reach is collected
                if walk.reach.is_none() {
                    let verdict = self.captures_capability(captures, givens, walk, depth);
                    if !matches!(verdict, Verdict::Holds) {
                        return verdict;
                    }
                }
                let outer = walk.bounded;
                // a qualifier that admits owner-local storage bounds no code
                walk.bounded = !(self.store.normalize(captures).entries.iter())
                    .any(|(elem, _)| *elem == Elem::Owner);
                let verdict = self.capability(ty, givens, walk, depth + 1);
                walk.bounded = outer;
                verdict
            }
            Type::Meta(_) | Type::Error => unreachable!(),
        }
    }

    /// The fields of a record or a row. In the payload of an `Owned`
    /// (`owned`), a mutable field moves with its owner.
    fn row_capability(
        &self,
        row: &Row,
        givens: &Givens,
        walk: &mut Walk,
        depth: usize,
        owned: bool,
    ) -> Verdict {
        let class = walk.class;
        let mut stuck = false;
        for (elem, slot) in &row.entries {
            let Elem::Named(label) = elem else {
                continue;
            };
            let (mode, field) = slot_parts(slot);
            let need = match (mode, class) {
                (FieldMode::Plain, _) => class,
                (FieldMode::Mutable | FieldMode::Atomic, Lang::Send) if owned => Lang::Send,
                (FieldMode::Atomic, Lang::Send | Lang::Share) => Lang::Share,
                (FieldMode::Mutable, _) => {
                    return walk.fails(format!("field `{label}` is mutable"));
                }
                (FieldMode::Atomic, _) => return walk.fails(format!("field `{label}` is atomic")),
            };
            walk.path.push(format!("field `{label}`"));
            walk.class = need;
            let verdict = self.capability(field, givens, walk, depth + 1);
            walk.class = class;
            walk.path.pop();
            if let Some(fails) = verdict.failed(&mut stuck) {
                return fails;
            }
        }
        if let Some(tail) = &row.tail
            && let Some(fails) = self
                .capability(tail, givens, walk, depth + 1)
                .failed(&mut stuck)
        {
            return fails;
        }
        Verdict::settled(stuck)
    }

    /// What a qualifier says its value uses: no storage that only its owner
    /// may use, and type variables of the class. A region is a lifetime,
    /// which the region checker keeps, and no obstacle.
    fn captures_capability(
        &self,
        captures: &Type,
        givens: &Givens,
        walk: &mut Walk,
        depth: usize,
    ) -> Verdict {
        let mut row = Norm::default();
        self.capture_row(captures, &mut row);
        let mut stuck = false;
        for (elem, atom) in &row.entries {
            let verdict = match elem {
                Elem::Capture(_) => match self.atom_kind(atom, &[]) {
                    Some(Kind::Region) => Verdict::Holds,
                    // a bare type hides its row: only `^{}` rules the storage out
                    Some(Kind::CaptureRow) if self.is_hidden_row(atom) => walk.fails(
                        "it may capture storage only its owner may use: only the qualifier `^{}` rules that out"
                            .to_owned(),
                    ),
                    Some(Kind::CaptureRow) => walk.fails(format!(
                        "it captures `{}`, a capture row that may hold storage only its owner may use",
                        self.show(atom)
                    )),
                    _ => self.capability(atom, givens, walk, depth + 1),
                },
                _ => Verdict::Holds,
            };
            if let Some(fails) = verdict.failed(&mut stuck) {
                return fails;
            }
        }
        if !row.tails.is_empty() {
            stuck = true;
        }
        Verdict::settled(stuck)
    }

    /// `ty` with its metas and equal skolems resolved, keeping the qualifiers
    /// that say what its functions capture.
    fn resolve_qualified(&self, ty: &Type, depth: usize) -> Type {
        match self.store.resolve(ty) {
            Type::Skolem(s) if depth <= MAX_DEPTH => match self.store.equal(s) {
                Some(eq) => self.resolve_qualified(eq, depth + 1),
                None => Type::Skolem(s),
            },
            other => other,
        }
    }

    /// Code a value runs, a function, the values of a packed module or a
    /// value that keeps functions: a qualifier around it says what it
    /// captures, and without one it may capture anything. It is never
    /// `DeepImmutable`.
    fn captured_code(shown: &str, code: Runs, walk: &Walk) -> Verdict {
        let (what, none) = match code {
            Runs::Function => ("is a function", "no function"),
            Runs::Computation => ("is a computation", "no computation"),
            Runs::Module => ("packs a module", "no packed module"),
            Runs::Keeps => ("keeps functions", "no value that keeps functions"),
        };
        if walk.class == Lang::DeepImmutable {
            return walk.part(shown, &format!("{what}, and {none} is `DeepImmutable`"));
        }
        if walk.bounded {
            return Verdict::Holds;
        }
        // without a qualifier, or under any but `^{}`, it may capture that
        walk.part(
            shown,
            &format!(
                "{what} that may capture storage only its owner may use: only the qualifier `^{{}}` rules that out"
            ),
        )
    }

    fn unproven(&self, ty: &Type, walk: &Walk) -> Verdict {
        let shown = self.show(ty);
        let class = class_name(walk.class);
        walk.fails(format!(
            "`{shown}` is a type variable without `{class} {shown}`"
        ))
    }

    /// A given of `class` itself, or of a capability that implies it: a
    /// `DeepImmutable` value is `Send`, and `Share` when it is `Dup`; a
    /// `Share` value is `Send`.
    fn givens_imply_capability(&self, givens: &Givens, class: Lang, target: &Type) -> bool {
        let given = |class| self.givens_imply_ownership(givens, class, target);
        match class {
            Lang::Send => given(Lang::Send) || given(Lang::Share) || given(Lang::DeepImmutable),
            Lang::Share => given(Lang::Share) || (given(Lang::DeepImmutable) && given(Lang::Dup)),
            _ => given(class),
        }
    }
}
