//! Executable model of the sealed storage capabilities `Send`, `Share` and
//! `DeepImmutable`, matching `formal/Formal/Capabilities.lean` (proved sound
//! in `formal/Formal/CapabilitiesSound.lean`) and
//! `docs/formal/capabilities.md`.
//!
//! A type is a storage shape. A named type has parameters and constructors
//! whose fields are types over them; code that cannot see the constructors
//! of a named type reads the contract its module published instead.
//! [`Env::derive`] is the checker's derivation, and [`Class::holds`] reads a
//! class as a property of everything a value reaches.

/// How a record slot may change.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Slot {
    Plain,
    Mutable,
    Atomic,
}

/// The three sealed capabilities.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Class {
    Send,
    Share,
    Frozen,
}

/// What a signature may assume about a type variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Given {
    Class(Class),
    Dup,
}

/// Storage shapes. `Comp` is a function or computation whose qualifier
/// admits storage only its owner may use: one without a qualifier or under
/// any but `^{}`. `Closed(t)` is one under a qualifier that rules that
/// storage out, whose captured values have the shape `t`. `Cell` is a `Ref`
/// or `Local` cell; a record or tuple is a product of fields; `Owned` an
/// `Owned` record; `Restricted` a value of an `affine` or `linear` type;
/// `ErrRow(es)` an error row whose values carry one error payload of `es`;
/// `Adt(n, args)` a named type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    Scalar,
    Comp,
    Closed(Box<Self>),
    Cell,
    Unit,
    Field(Slot, Box<Self>),
    Prod(Box<Self>, Box<Self>),
    Owned(Box<Self>),
    Restricted(Box<Self>),
    ErrRow(Vec<Self>),
    Var(usize),
    Adt(usize, Vec<Self>),
}

impl Ty {
    #[must_use]
    pub fn field(slot: Slot, ty: Self) -> Self {
        Self::Field(slot, Box::new(ty))
    }

    #[must_use]
    pub fn prod(a: Self, b: Self) -> Self {
        Self::Prod(Box::new(a), Box::new(b))
    }

    #[must_use]
    pub fn owned(ty: Self) -> Self {
        Self::Owned(Box::new(ty))
    }

    #[must_use]
    pub fn restricted(ty: Self) -> Self {
        Self::Restricted(Box::new(ty))
    }

    /// Replaces each `Var(i)` with `args[i]`; a missing argument is `Unit`.
    #[must_use]
    pub fn subst(&self, args: &[Self]) -> Self {
        match self {
            Self::Scalar | Self::Comp | Self::Cell | Self::Unit => self.clone(),
            Self::Closed(t) => Self::Closed(Box::new(t.subst(args))),
            Self::Field(slot, t) => Self::field(*slot, t.subst(args)),
            Self::Prod(a, b) => Self::prod(a.subst(args), b.subst(args)),
            Self::Owned(t) => Self::owned(t.subst(args)),
            Self::Restricted(t) => Self::restricted(t.subst(args)),
            Self::ErrRow(es) => Self::ErrRow(es.iter().map(|e| e.subst(args)).collect()),
            Self::Var(i) => args.get(*i).cloned().unwrap_or(Self::Unit),
            Self::Adt(n, ts) => Self::Adt(*n, ts.iter().map(|t| t.subst(args)).collect()),
        }
    }
}

/// Values. A `Resource` is a value of an `affine` or `linear` type; a
/// `Closed` code value carries what it captured.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Val {
    Scalar,
    Comp,
    Closed(Box<Self>),
    Cell,
    Unit,
    Field(Slot, Box<Self>),
    Prod(Box<Self>, Box<Self>),
    Owned(Box<Self>),
    Resource(Box<Self>),
    Err(usize, Box<Self>),
    Ctor(usize, Vec<Self>),
}

/// What a contract asks of each argument for `class` to hold.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Contract {
    pub class: Class,
    pub needs: Vec<Class>,
}

/// Named types: the constructors of each, as field types over its
/// parameters, and the contracts its module published.
#[derive(Debug, Clone, Default)]
pub struct Env {
    pub ctors: Vec<Vec<Vec<Ty>>>,
    pub contracts: Vec<Vec<Contract>>,
}

/// Where a derivation runs: which named types it sees into and what each
/// type variable is given.
pub struct Scope<'a> {
    pub visible: &'a dyn Fn(usize) -> bool,
    pub givens: &'a [Vec<Given>],
}

/// The fuel a derivation starts with; it stands for the checker's budgets.
pub const FUEL: usize = 64;

impl Class {
    /// The class as a property of what `v` reaches.
    #[must_use]
    pub fn holds(self, v: &Val) -> bool {
        match self {
            Self::Send => sendable(v),
            Self::Share => shareable(v),
            Self::Frozen => frozen(v),
        }
    }

    /// What an argument may need for `self`, weakest first: a `Share` or
    /// `DeepImmutable` value is `Send`, and `Share` asks `Share` itself.
    #[must_use]
    pub const fn weakest_needs(self) -> &'static [Self] {
        match self {
            Self::Send => &[Self::Send, Self::Share, Self::Frozen],
            Self::Share => &[Self::Share],
            Self::Frozen => &[Self::Frozen],
        }
    }
}

impl Given {
    #[must_use]
    pub fn holds(self, v: &Val) -> bool {
        match self {
            Self::Class(c) => c.holds(v),
            Self::Dup => duplicable(v),
        }
    }
}

/// Nothing reachable is a cell, an owner, a computation or a `mut` or
/// `atomic` slot.
#[must_use]
pub fn frozen(v: &Val) -> bool {
    match v {
        Val::Scalar | Val::Unit => true,
        Val::Field(Slot::Plain, v) | Val::Resource(v) | Val::Err(_, v) => frozen(v),
        Val::Prod(a, b) => frozen(a) && frozen(b),
        Val::Ctor(_, ws) => ws.iter().all(frozen),
        _ => false,
    }
}

/// Nothing reachable is a cell, an owner, a computation that may keep such
/// storage, a resource or a `mut` slot, and each `atomic` slot holds a
/// shareable value.
#[must_use]
pub fn shareable(v: &Val) -> bool {
    match v {
        Val::Scalar | Val::Unit => true,
        Val::Field(Slot::Plain | Slot::Atomic, v) | Val::Closed(v) | Val::Err(_, v) => shareable(v),
        Val::Prod(a, b) => shareable(a) && shareable(b),
        Val::Ctor(_, ws) => ws.iter().all(shareable),
        _ => false,
    }
}

/// Nothing reachable is a cell or a computation that may keep storage only
/// its owner may use; a `mut` slot is reached only as a direct part of an
/// owner, and each `atomic` slot holds a shareable value.
#[must_use]
pub fn sendable(v: &Val) -> bool {
    match v {
        Val::Scalar | Val::Unit => true,
        Val::Field(Slot::Plain, v) | Val::Resource(v) | Val::Closed(v) | Val::Err(_, v) => {
            sendable(v)
        }
        Val::Field(Slot::Atomic, v) => shareable(v),
        Val::Prod(a, b) => sendable(a) && sendable(b),
        Val::Owned(v) => owned_sendable(v),
        Val::Ctor(_, ws) => ws.iter().all(sendable),
        _ => false,
    }
}

/// The direct parts of an owner move with it.
fn owned_sendable(v: &Val) -> bool {
    match v {
        Val::Field(Slot::Mutable, v) => sendable(v),
        Val::Prod(a, b) => owned_sendable(a) && owned_sendable(b),
        v => sendable(v),
    }
}

/// Nothing reachable is an owner or a resource.
#[must_use]
pub fn duplicable(v: &Val) -> bool {
    match v {
        Val::Scalar | Val::Comp | Val::Cell | Val::Unit => true,
        Val::Field(_, v) | Val::Closed(v) | Val::Err(_, v) => duplicable(v),
        Val::Prod(a, b) => duplicable(a) && duplicable(b),
        Val::Ctor(_, ws) => ws.iter().all(duplicable),
        Val::Owned(_) | Val::Resource(_) => false,
    }
}

/// What the givens of a type variable imply.
#[must_use]
pub fn implied(givens: &[Given], class: Class) -> bool {
    let has = |g: Given| givens.contains(&g);
    match class {
        Class::Send => [Class::Send, Class::Share, Class::Frozen]
            .into_iter()
            .any(|c| has(Given::Class(c))),
        Class::Share => {
            has(Given::Class(Class::Share)) || (has(Given::Class(Class::Frozen)) && has(Given::Dup))
        }
        Class::Frozen => has(Given::Class(Class::Frozen)),
    }
}

impl Env {
    /// Whether `v` is a value of the closed type `t`.
    #[must_use]
    pub fn has_ty(&self, v: &Val, t: &Ty) -> bool {
        match (v, t) {
            (Val::Scalar, Ty::Scalar)
            | (Val::Comp, Ty::Comp)
            | (Val::Cell, Ty::Cell)
            | (Val::Unit, Ty::Unit) => true,
            (Val::Field(s, v), Ty::Field(s2, t)) => s == s2 && self.has_ty(v, t),
            (Val::Prod(a, b), Ty::Prod(ta, tb)) => self.has_ty(a, ta) && self.has_ty(b, tb),
            (Val::Owned(v), Ty::Owned(t))
            | (Val::Resource(v), Ty::Restricted(t))
            | (Val::Closed(v), Ty::Closed(t)) => self.has_ty(v, t),
            (Val::Err(i, v), Ty::ErrRow(es)) => es.get(*i).is_some_and(|e| self.has_ty(v, e)),
            (Val::Ctor(j, ws), Ty::Adt(n, args)) => self
                .ctors
                .get(*n)
                .and_then(|cs| cs.get(*j))
                .is_some_and(|fs| {
                    ws.len() == fs.len()
                        && ws
                            .iter()
                            .zip(fs)
                            .all(|(w, f)| self.has_ty(w, &f.subst(args)))
                }),
            _ => false,
        }
    }

    /// Whether `class` holds of `ty`. `seen` holds the named types being
    /// unfolded with the class asked of each, assumed while they unfold;
    /// `owned` marks the direct parts of an owner.
    #[must_use]
    pub fn derive(
        &self,
        scope: &Scope<'_>,
        fuel: usize,
        seen: &mut Vec<(Ty, Class)>,
        class: Class,
        owned: bool,
        ty: &Ty,
    ) -> bool {
        let Some(fuel) = fuel.checked_sub(1) else {
            return false;
        };
        match ty {
            Ty::Scalar | Ty::Unit => true,
            Ty::Comp | Ty::Cell => false,
            // code is never `DeepImmutable`; what it captures decides the rest
            Ty::Closed(u) => {
                class != Class::Frozen && self.derive(scope, fuel, seen, class, false, u)
            }
            Ty::Field(Slot::Plain, u) => self.derive(scope, fuel, seen, class, false, u),
            Ty::Field(Slot::Mutable, u) => {
                owned && class == Class::Send && self.derive(scope, fuel, seen, class, false, u)
            }
            Ty::Field(Slot::Atomic, u) => {
                class != Class::Frozen && self.derive(scope, fuel, seen, Class::Share, false, u)
            }
            Ty::Prod(a, b) => {
                self.derive(scope, fuel, seen, class, owned, a)
                    && self.derive(scope, fuel, seen, class, owned, b)
            }
            Ty::Owned(u) => class == Class::Send && self.derive(scope, fuel, seen, class, true, u),
            Ty::Restricted(u) => {
                class != Class::Share && self.derive(scope, fuel, seen, class, false, u)
            }
            Ty::ErrRow(es) => es
                .iter()
                .all(|e| self.derive(scope, fuel, seen, class, false, e)),
            Ty::Var(i) => implied(scope.givens.get(*i).map_or(&[], Vec::as_slice), class),
            Ty::Adt(n, args) => {
                if seen.iter().any(|(t, c)| t == ty && *c == class) {
                    return true;
                }
                if (scope.visible)(*n) {
                    seen.push((ty.clone(), class));
                    let holds = self
                        .ctors
                        .get(*n)
                        .into_iter()
                        .flatten()
                        .flatten()
                        .all(|f| self.derive(scope, fuel, seen, class, false, &f.subst(args)));
                    seen.pop();
                    holds
                } else {
                    self.contract(*n, class).is_some_and(|needs| {
                        needs.len() == args.len()
                            && args
                                .iter()
                                .zip(needs)
                                .all(|(a, need)| self.derive(scope, fuel, seen, *need, false, a))
                    })
                }
            }
        }
    }

    /// Whether `class` holds of the closed type `ty`.
    #[must_use]
    pub fn derive_closed(&self, visible: &dyn Fn(usize) -> bool, class: Class, ty: &Ty) -> bool {
        let scope = Scope {
            visible,
            givens: &[],
        };
        self.derive(&scope, FUEL, &mut Vec::new(), class, false, ty)
    }

    fn contract(&self, n: usize, class: Class) -> Option<&[Class]> {
        let contracts = self.contracts.get(n)?;
        let found = contracts.iter().find(|c| c.class == class)?;
        Some(&found.needs)
    }

    /// Whether the representation of `n`, seen through `visible`, has
    /// `contract.class` while each parameter has what the contract needs:
    /// `ContractsValid` for one contract. A claimed contract over a covering
    /// body is accepted only when this holds of that body.
    #[must_use]
    pub fn contract_valid(
        &self,
        visible: &dyn Fn(usize) -> bool,
        n: usize,
        contract: &Contract,
    ) -> bool {
        let givens: Vec<Vec<Given>> = contract
            .needs
            .iter()
            .map(|&c| vec![Given::Class(c)])
            .collect();
        let scope = Scope {
            visible,
            givens: &givens,
        };
        let applied = Ty::Adt(n, (0..contract.needs.len()).map(Ty::Var).collect());
        (visible)(n)
            && self.derive(
                &scope,
                FUEL,
                &mut Vec::new(),
                contract.class,
                false,
                &applied,
            )
    }

    /// The contracts the module of `n`, which sees `visible`, publishes for
    /// it: each class its representation has when each of its `arity`
    /// parameters has the weakest class that suffices.
    #[must_use]
    pub fn derive_contracts(
        &self,
        visible: &dyn Fn(usize) -> bool,
        n: usize,
        arity: usize,
    ) -> Vec<Contract> {
        let applied = Ty::Adt(n, (0..arity).map(Ty::Var).collect());
        [Class::Send, Class::Share, Class::Frozen]
            .into_iter()
            .filter_map(|class| {
                let need = class.weakest_needs().iter().copied().find(|&need| {
                    let givens = vec![vec![Given::Class(need)]; arity];
                    let scope = Scope {
                        visible,
                        givens: &givens,
                    };
                    self.derive(&scope, FUEL, &mut Vec::new(), class, false, &applied)
                })?;
                Some(Contract {
                    class,
                    needs: vec![need; arity],
                })
            })
            .collect()
    }
}

#[cfg(test)]
#[path = "capabilities_tests.rs"]
mod tests;
