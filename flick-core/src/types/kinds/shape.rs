// The structure of kinds: their direct components, and the instances of a
// kind that quantifies variables.

/// A kind as the argument of `List` or of a declared kind: compound kinds
/// take parentheses.
struct Atom<'k>(&'k Kind);

impl fmt::Display for Atom<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Kind::Arrow(..) | Kind::Fun(..) | Kind::App(..) | Kind::List(_) | Kind::Row(_) => {
                write!(f, "({})", self.0)
            }
            other => write!(f, "{other}"),
        }
    }
}

impl Kind {
    /// Displays one constructor argument, grouping compound kinds.
    pub(crate) fn atom(&self) -> impl fmt::Display + '_ {
        Atom(self)
    }

    /// The kinds this one is built from.
    pub fn parts(&self) -> Vec<&Kind> {
        match self {
            Kind::Row(k) | Kind::List(k) => vec![k],
            Kind::Arrow(a, b) | Kind::Fun(a, b) | Kind::App(a, b) => vec![a, b],
            Kind::Tuple(ks) => ks.iter().collect(),
            _ => Vec::new(),
        }
    }

    /// The kind with each of its parts rebuilt by `f`.
    pub fn try_map<E>(&self, mut f: impl FnMut(&Kind) -> Result<Kind, E>) -> Result<Kind, E> {
        Ok(match self {
            Kind::Row(k) => Kind::Row(Box::new(f(k)?)),
            Kind::List(k) => Kind::List(Box::new(f(k)?)),
            Kind::Arrow(a, b) => Kind::arrow(f(a)?, f(b)?),
            Kind::Fun(a, b) => Kind::Fun(Box::new(f(a)?), Box::new(f(b)?)),
            Kind::App(a, b) => Kind::App(Box::new(f(a)?), Box::new(f(b)?)),
            Kind::Tuple(ks) => Kind::Tuple(ks.iter().map(f).collect::<Result<_, _>>()?),
            other => other.clone(),
        })
    }

    #[must_use]
    pub fn map(&self, mut f: impl FnMut(&Kind) -> Kind) -> Kind {
        self.try_map(|k| Ok::<_, Infallible>(f(k)))
            .unwrap_or_else(|never| match never {})
    }

    /// Whether the kind quantifies a variable, as a kind signature with
    /// `forall` or the member of a `kind` with parameters does.
    pub fn has_var(&self) -> bool {
        matches!(self, Kind::Var(_)) || self.parts().iter().any(|k| k.has_var())
    }

    /// Whether an unknown is left in the kind.
    pub fn has_meta(&self) -> bool {
        matches!(self, Kind::Meta(_)) || self.parts().iter().any(|k| k.has_meta())
    }

    /// The declared kind and the arguments it is applied to: `Tree k` is
    /// `Tree` with `[k]`.
    pub fn spine(&self) -> (&Kind, Vec<&Kind>) {
        match self {
            Kind::App(head, arg) => {
                let (head, mut args) = head.spine();
                args.push(arg);
                (head, args)
            }
            other => (other, Vec::new()),
        }
    }
}

impl Kind {
    /// The kind with every arrow the arrow of a type-level function: what
    /// a `type let`'s signature writes.
    #[must_use]
    pub fn as_functions(&self) -> Kind {
        match self {
            Kind::Arrow(a, b) | Kind::Fun(a, b) => {
                Kind::Fun(Box::new(a.as_functions()), Box::new(b.as_functions()))
            }
            other => other.map(Kind::as_functions),
        }
    }
}

impl KindStore {
    /// Whether a type of kind `found` may stand where `expected` is: as
    /// [`Self::unify`], but a constructor may go where a function is
    /// expected, and a function never where a constructor is; an arrow's
    /// parameter goes the other way.
    pub fn subkind(&mut self, found: &Kind, expected: &Kind) -> Result<(), (Kind, Kind)> {
        let checkpoint = self.checkpoint();
        let result = self.subkind_inner(found, expected);
        if result.is_ok() {
            self.commit(checkpoint);
        } else {
            self.rollback(checkpoint);
        }
        result
    }

    fn subkind_inner(&mut self, found: &Kind, expected: &Kind) -> Result<(), (Kind, Kind)> {
        match (self.resolve(found), self.resolve(expected)) {
            // a constraint is not the type of a value: nothing takes its
            // application apart, so an arrow into one takes a function too
            (Kind::Fun(..), Kind::Arrow(..)) if !into_constraint(&self.resolve_deep(expected)) => {
                Err((self.zonk(found, false), self.zonk(expected, false)))
            }
            (Kind::Arrow(a, b) | Kind::Fun(a, b), Kind::Arrow(c, d) | Kind::Fun(c, d)) => {
                self.subkind_inner(&c, &a)?;
                self.subkind_inner(&b, &d)
            }
            _ => self.unify_inner(found, expected),
        }
    }

    /// The kind with a fresh unknown for each variable it quantifies, the
    /// same for every occurrence of one name.
    pub fn instantiate(&mut self, kind: &Kind) -> Kind {
        let kind = self.resolve_deep(kind);
        if !kind.has_var() {
            return kind;
        }
        let mut fresh = Vec::new();
        self.instantiate_with(&kind, &mut fresh)
    }

    fn instantiate_with(&mut self, kind: &Kind, fresh: &mut Vec<(String, Kind)>) -> Kind {
        let Kind::Var(name) = kind else {
            return kind.map(|k| self.instantiate_with(k, fresh));
        };
        if let Some((_, k)) = fresh.iter().find(|(n, _)| n == name) {
            return k.clone();
        }
        let k = self.fresh();
        fresh.push((name.clone(), k.clone()));
        k
    }
}

/// Whether the arrows of `kind` end in `Constraint`.
fn into_constraint(kind: &Kind) -> bool {
    match kind {
        Kind::Arrow(_, result) | Kind::Fun(_, result) => into_constraint(result),
        other => *other == Kind::Constraint,
    }
}
