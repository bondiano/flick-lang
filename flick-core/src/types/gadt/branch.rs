//! A branch of a `match` on a constructor of a GADT: what it learns about
//! the matched value's type holds in its guard and body only. Rigid
//! variables it learns the type of become equalities of the store, and a
//! `TypeEq` assumption among the givens, so that constraints deferred from
//! the branch are solved under them too.

use std::mem;
use std::slice::from_ref;

use super::refine::{Refined, Unsupported};
use super::row_facts::Equation;
use super::scheme::{built, is_hidden_captures, is_indexed};
use crate::diagnostics::codes;
use crate::syntax::cst::Node;
use crate::types::Checker;
use crate::types::classes::args_of;
use crate::types::classes::ownership::binder_implicit_constraints;
use crate::types::kinds::Kind;
use crate::types::lang::Lang;
use crate::types::patterns::Pat;
use crate::types::ty::{Binder, Type};
use crate::types::typing::Range;
use crate::types::unify::Equality;
#[cfg(feature = "ide")]
use crate::types::{Typing, show_type};

/// What the checker knows about the code around the pattern being bound.
#[derive(Debug, Default)]
pub struct State {
    /// The pattern being bound is that of a `match` arm, outside an
    /// or-pattern: a constructor in it may refine types.
    pub refining: bool,
    /// The pattern of the arm being bound matches no value of its type.
    pub dead: bool,
    /// The code is checked against a complete signature.
    pub signed: bool,
    /// The rigid variables of constructor fields hidden from their type.
    pub existentials: Vec<u32>,
    /// The type of the local just looked up, as declared, in a GADT branch.
    pub declared: Option<Type>,
}

/// The state around an arm, restored when it is left.
#[derive(Clone, Copy)]
pub struct Arm {
    equalities: usize,
    row_equalities: usize,
    givens: usize,
    dead: bool,
}

impl Checker<'_> {
    /// Enters an arm: one level deeper, so that what it hides or learns
    /// stays inside.
    pub(in crate::types) fn enter_arm(&mut self) -> Arm {
        self.store.level += 1;
        Arm {
            equalities: self.store.equalities.len(),
            row_equalities: self.store.row_equalities.len(),
            givens: self.classes.givens.len(),
            dead: mem::take(&mut self.gadt.dead),
        }
    }

    /// Binds the pattern of an arm, which may refine types.
    pub(in crate::types) fn bind_arm_pattern(&mut self, node: &Node, ty: &Type) -> Pat {
        let refining = mem::replace(&mut self.gadt.refining, true);
        let pat = self.bind_pattern(node, ty);
        self.gadt.refining = refining;
        pat
    }

    /// Leaves an arm; whether its pattern matches no value.
    pub(in crate::types) fn leave_arm(&mut self, arm: Arm) -> bool {
        self.store.equalities.truncate(arm.equalities);
        self.store.row_equalities.truncate(arm.row_equalities);
        self.classes.givens.truncate(arm.givens);
        self.store.level -= 1;
        mem::replace(&mut self.gadt.dead, arm.dead)
    }

    /// Runs `f` under the equalities among `givens`, the assumptions a
    /// deferred constraint was made with, and no others: what an arm open
    /// now learned need not hold where the constraint arose.
    pub(in crate::types) fn under<T>(
        &mut self,
        givens: &[Type],
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let open = self.replace_facts(givens);
        let out = f(self);
        (self.store.equalities, self.store.row_equalities) = open;
        out
    }

    /// Puts the equalities among `givens` in force instead of the facts that
    /// are, which it returns.
    fn replace_facts(&mut self, givens: &[Type]) -> (Vec<Equality>, Vec<Equation>) {
        let equalities = mem::take(&mut self.store.equalities);
        let rows = mem::take(&mut self.store.row_equalities);
        // a fact of an arm still open keeps its level: a constraint of that
        // arm binds no variable from outside it
        for g in givens {
            if let Some(mut row) = Equation::from_given(g) {
                let open = (rows.iter())
                    .find(|e| e.kind == row.kind && e.left == row.left && e.right == row.right);
                row.level = open.and_then(|e| e.level);
                self.store.row_equalities.push(row);
            } else if let Some(args) = args_of(g, Lang::TypeEq)
                && let [Type::Skolem(s), ty] = args[..]
            {
                let open = (equalities.iter()).find(|e| e.skolem == *s && e.ty == *ty);
                self.store.equalities.push(Equality {
                    skolem: *s,
                    ty: ty.clone(),
                    level: open.and_then(|e| e.level),
                });
            }
        }
        (equalities, rows)
    }

    /// The facts in force, as the assumptions [`Checker::under`] takes: those
    /// of the open arms, or of the deferred constraint being solved.
    pub(in crate::types) fn facts_in_force(&self) -> Vec<Type> {
        let types = self.store.equalities.iter().map(Equality::given);
        let rows = self.store.row_equalities.iter().map(Equation::given);
        types.chain(rows).collect()
    }

    /// Records the type `ty` at `at` in a GADT branch as the branch knows
    /// it, and what `declared`, the same type as written, is without the
    /// branch's equalities when they change it.
    pub(in crate::types) fn note_refined(&mut self, at: Range, ty: &Type, declared: &Type) {
        let refined = self.zonk(ty);
        let equalities = mem::take(&mut self.store.equalities);
        let plain = self.zonk(declared);
        self.store.equalities = equalities;
        #[cfg(feature = "ide")]
        if plain != refined {
            self.typing.pending_refined.push((at, plain));
        }
        #[cfg(not(feature = "ide"))]
        let _ = plain;
        self.typing.pending_types.push((at, refined));
    }

    /// The declared type of the local a name refers to, in a GADT branch.
    pub(in crate::types) fn declared_local(&self, i: usize) -> Option<Type> {
        (!self.store.equalities.is_empty() || !self.store.row_equalities.is_empty())
            .then(|| self.cx.locals[i].ty.clone())
    }

    /// The equalities among the assumptions in scope, for a constraint that
    /// keeps no other assumptions.
    pub(in crate::types) fn equalities_in_scope(&self) -> Vec<Type> {
        type_eqs(&self.classes.givens)
    }

    /// The scheme of a constructor written with `: R` instantiated for a
    /// match against a value of type `scrutinee`: its fields and value over
    /// what the arm learns, which is recorded. `None` for an ordinary
    /// constructor.
    pub(in crate::types) fn indexed_pattern(
        &mut self,
        scheme: &Type,
        parent: Option<(String, String)>,
        scrutinee: &Type,
        node: &Node,
    ) -> Option<(Type, Vec<(Kind, Type)>)> {
        let (module, name) = parent?;
        if !is_indexed(scheme, &module, &name) {
            return None;
        }
        let (vars, body) = match scheme {
            Type::Forall { vars, body, .. } => (&vars[..], &**body),
            t => (&[][..], t),
        };
        let locals: Vec<Binder> = vars
            .iter()
            .filter(|v| !is_hidden_captures(v))
            .cloned()
            .collect();
        let refined = self.refine(&locals, built(body), scrutinee);
        let constraints = match scheme {
            Type::Forall { constraints, .. } => &constraints[..],
            _ => &[],
        };
        let (mut subst, learned) = self.learn(refined, &locals, !constraints.is_empty(), node);
        if learned {
            // the dictionaries the value holds, as the pattern binds them
            let start = node.range().0;
            for (i, c) in constraints.iter().enumerate() {
                let given = field_given(&dict_local(start, i), c.substitute(&subst));
                self.classes.givens.push(given);
            }
        }
        let type_args: Vec<(Kind, Type)> = locals
            .iter()
            .map(|v| {
                let ty = subst
                    .iter()
                    .find(|(n, _)| *n == v.name)
                    .map_or(Type::Error, |(_, t)| t.clone());
                (v.kind.clone(), ty)
            })
            .collect();
        if let Some(hidden) = vars.iter().find(|v| is_hidden_captures(v)) {
            // what the value holds, as the arm knows its type
            let captures = self.fresh();
            let held = self.captures_of(scrutinee).into_type();
            let _ = self.unify(&captures, &held);
            subst.push((hidden.name.clone(), captures));
        }
        Some((body.substitute(&subst), type_args))
    }

    /// The types of a constructor's variables in the arm, after recording
    /// what it learns, and whether it learned it; errors when it learns
    /// nothing it may. A constructor that `holds` dictionaries refines too.
    fn learn(
        &mut self,
        refined: Refined,
        locals: &[Binder],
        holds: bool,
        node: &Node,
    ) -> (Vec<(String, Type)>, bool) {
        let span = self.span(node);
        let errors = || {
            (
                locals
                    .iter()
                    .map(|v| (v.name.clone(), Type::Error))
                    .collect(),
                false,
            )
        };
        let (bound, equals, rows) = match refined {
            Refined::Unifier {
                bound,
                equals,
                rows,
            } => (bound, equals, rows),
            Refined::Impossible => {
                self.gadt.dead |= self.gadt.refining;
                return errors();
            }
            Refined::Unknown => {
                self.error(
                    codes::T057,
                    span,
                    "the type of the matched value is not known here, and this constructor refines it: annotate the value or the function",
                );
                return errors();
            }
            Refined::Unsupported(what) => {
                let what = match what {
                    Unsupported::Region => "two regions are the same",
                    Unsupported::Row => "two rows are the same",
                };
                self.error(
                    codes::T058,
                    span,
                    format!("matching this constructor would mean that {what}, which Flick does not learn from a pattern"),
                );
                return errors();
            }
        };
        let hidden: Vec<&Binder> = locals
            .iter()
            .filter(|v| !bound.iter().any(|(b, _)| *b == v.name))
            .collect();
        if (!hidden.is_empty() || !equals.is_empty() || !rows.is_empty() || holds)
            && !self.gadt.refining
        {
            self.error(
                codes::T058,
                span,
                "this constructor hides or refines a type, which only an arm of a `match` learns: match it in a `match`",
            );
            return errors();
        }
        if (!equals.is_empty() || !rows.is_empty()) && !self.gadt.signed {
            self.error(
                codes::T057,
                span,
                "this constructor refines the type of the matched value, which the checker learns only under a complete signature of the function",
            );
            return errors();
        }
        let mut subst = bound;
        for v in hidden {
            let skolem = self.store.skolem(&v.name);
            if let Type::Skolem(s) = skolem {
                self.gadt.existentials.push(s);
                self.cx.regions.rigid_kinds.push((s, v.kind.clone()));
            }
            self.classes
                .givens
                .extend(binder_implicit_constraints(from_ref(v), from_ref(&skolem)));
            subst.push((v.name.clone(), skolem));
        }
        // a bound variable may stand for one that the constructor hides
        let subst: Vec<(String, Type)> = subst
            .iter()
            .map(|(v, t)| (v.clone(), t.substitute(&subst)))
            .collect();
        let level = Some(self.store.level);
        for (s, ty) in equals {
            let equality = Equality {
                skolem: s,
                ty: ty.substitute(&subst),
                level,
            };
            self.classes.givens.push(equality.given());
            self.store.equalities.push(equality);
        }
        for row in rows {
            let mut row = row.substitute(&subst);
            row.level = level;
            self.classes.givens.push(row.given());
            self.store.row_equalities.push(row);
        }
        (subst, true)
    }
}

/// The module of the marker of a given held by a matched value.
const HELD: &str = "$held";

/// The given `constraint` whose dictionary the local `local` holds, bound by
/// the pattern of a constructor whose values hold dictionaries.
pub fn field_given(local: &str, constraint: Type) -> Type {
    let marker = Type::Con {
        module: HELD.into(),
        name: "Field".into(),
    };
    Type::apps(marker, [Type::Symbol(local.to_owned()), constraint])
}

/// The local and constraint of a given made by [`field_given`].
pub fn as_field_given(g: &Type) -> Option<(&str, &Type)> {
    match g.spine() {
        (Type::Con { module, .. }, args) if module == HELD => match args[..] {
            [Type::Symbol(local), c] => Some((local, c)),
            _ => None,
        },
        _ => None,
    }
}

/// The local the pattern at `start` binds the `i`-th dictionary of its
/// constructor to.
pub fn dict_local(start: u32, i: usize) -> String {
    format!("$dict{start}_{i}")
}

/// The equalities among `givens`; none outside a GADT branch.
pub fn type_eqs(givens: &[Type]) -> Vec<Type> {
    givens
        .iter()
        .filter(|g| args_of(g, Lang::TypeEq).is_some() || Equation::from_given(g).is_some())
        .cloned()
        .collect()
}

#[cfg(feature = "ide")]
impl Typing {
    /// The type at `at` as an editor shows it: `Int (= a)` in a GADT branch
    /// that learned `a` is `Int`.
    pub fn shown(&self, at: Range, ty: &Type) -> String {
        let shown = show_type(ty);
        match self.refined.get(&at) {
            Some(plain) => format!("{shown} (= {})", show_type(plain)),
            None => shown,
        }
    }
}
