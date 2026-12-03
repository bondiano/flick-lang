// The structure of kinds: their direct components, and the instances of a
// kind that quantifies variables.

/// A kind as the argument of `List` or of a declared kind: compound kinds
/// take parentheses.
struct Atom<'k>(&'k Kind);

impl fmt::Display for Atom<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Kind::Arrow(..) | Kind::App(..) | Kind::List(_) | Kind::Row(_) => write!(f, "({})", self.0),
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
            Kind::Arrow(a, b) | Kind::App(a, b) => vec![a, b],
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

impl KindStore {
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
