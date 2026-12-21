//! Children and errors that leave a scope: a child may hold only regions
//! that outlive its owner, and an error carries no region at all.

use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::types::Checker;
use crate::types::elem::Elem;
use crate::types::ty::{Norm, Type};

/// `Outlives c s`: the captures `c` live at least as long as the region `s`.
#[derive(Debug, Clone)]
pub struct Outlives {
    pub captures: Type,
    pub owner: Type,
    pub givens: Vec<Type>,
    pub span: Span,
    /// Selected explicit `scope` span when originating from `defer`/`errdefer`.
    pub owner_related: Option<Span>,
}

impl Checker<'_> {
    /// Whether the scope `outer` is `inner` or around it.
    pub(super) fn encloses(&self, outer: usize, inner: usize) -> bool {
        let mut at = Some(inner);
        while let Some(i) = at {
            if i == outer {
                return true;
            }
            at = self.cx.regions.scopes[i].parent;
        }
        false
    }

    /// Whether the variable `atom` existed before the scope `owner` opened:
    /// scope regions and rigid variables share one counter.
    fn older_than(&self, atom: &Type, owner: usize) -> bool {
        match atom {
            Type::Skolem(s) => *s < self.cx.regions.scopes[owner].region,
            _ => true,
        }
    }

    pub(super) fn scope_index(&self, t: &Type) -> Option<usize> {
        match t {
            Type::Skolem(s) => self.cx.regions.scopes.iter().position(|x| x.region == *s),
            _ => None,
        }
    }

    /// A child registered with `owner` runs until the owner's scope closes,
    /// so it may hold only regions that end no earlier.
    pub(super) fn check_outlives(&mut self, o: &Outlives) {
        let owner = self.store.resolve(&o.owner);
        let owner_scope = self.scope_index(&owner);
        let mut held = Norm::default();
        self.capture_row(&o.captures, &mut held);
        for (label, atom) in held.entries {
            // storage only its owner may use is no lifetime: `Send` keeps it
            // on its fiber, not a scope
            if atom == owner || label == Elem::Owner {
                continue;
            }
            let fits = match self.scope_index(&atom) {
                Some(scope) => owner_scope.is_some_and(|owner| self.encloses(scope, owner)),
                // what a signature names outlives every scope opened inside
                // its body, after its variables; not one already open where
                // a local signature is written, as a call of it may pass a
                // region nested in that scope
                None => {
                    owner_scope.is_some_and(|owner| self.older_than(&atom, owner))
                        || o.givens.iter().any(|g| match g.spine().1[..] {
                            [c, s] if self.store.resolve(s) == owner => {
                                let mut allowed = Norm::default();
                                self.capture_row(c, &mut allowed);
                                allowed.get(&label).is_some()
                            }
                            _ => false,
                        })
                }
            };
            if !fits {
                let (region, scope) = self.describe(&atom);
                let (owner_name, _) = self.describe(&owner);
                let message = if o.owner_related.is_some() {
                    format!(
                        "this cleanup holds {region}, which may end before its owner {owner_name}: cleanup runs when its owner's scope closes"
                    )
                } else {
                    format!(
                        "the child holds {region}, which may end before its owner {owner_name}: a child runs until its owner's scope closes"
                    )
                };
                let mut diagnostic = Diagnostic::error(codes::G003, message, o.span);
                if let Some(span) = scope {
                    diagnostic = diagnostic.with_related(span, "the region's scope ends here");
                }
                if let Some(owner_span) = o.owner_related {
                    diagnostic = diagnostic
                        .with_related(owner_span, "cleanup is registered on this `scope`");
                }
                self.diagnostics.push(diagnostic);
                return;
            }
        }
    }

    /// An error carries data out of every scope, even when a handler inside
    /// the scope catches it: its payload holds no region.
    pub(super) fn check_raised(&mut self, errors: &Type, span: Span) {
        for (_, error) in self.store.normalize(errors).entries {
            let regions = self.captures_of(&error);
            if let Some((_, atom)) = regions
                .entries
                .iter()
                .find(|(_, t)| self.scope_index(t).is_some())
            {
                let (region, _) = self.describe(atom);
                let shown = self.show_exact(&error);
                self.error(
                    codes::E005,
                    span,
                    format!(
                        "the error `{shown}` would carry {region}; an error carries data such as a path, an id or a copy"
                    ),
                );
                return;
            }
        }
    }
}
