//! Instances flick-core writes without a declared head: a dictionary of a
//! class at `C σ` that a use wants at `C τ`, where `σ` matches `τ` by the
//! class's variance and a method crosses a pure/runtime stage. Their terms
//! forward the methods of a dictionary of their own class. The model checks
//! that term at each use, so what it forwards meets what the use wants by
//! the class's variance with the use's own region obligations, instead of
//! trusting a head flick-core does not record.

use super::{Check, Checker};
use crate::syntax::Path;
use crate::types::{Stage, Type};

impl Checker<'_> {
    /// `Dict C ζ₁ → … → Dict C τ` for a use of the headless instance `p`,
    /// each context dictionary of the instance's class `C`, with `τ` and
    /// each `ζ` what checking its term here makes them; `None` for any other
    /// path.
    pub(super) fn coercion(&mut self, p: &Path) -> Option<Check<Type>> {
        let (decls, globals) = (self.decls, self.globals?);
        let ((class, context), term) = (decls.coercions.get(p)?, globals.get(p)?);
        let arity = decls.classes.get(class).map_or(0, |k| k.params.len());
        let mut dict = || Type::Dict(class.clone(), (0..arity).map(|_| self.fresh()).collect());
        let mut t = dict();
        for _ in 0..*context {
            t = Type::fun(dict(), Stage::Pure, t);
        }
        Some(self.check(term, &t).map(|()| t))
    }
}
