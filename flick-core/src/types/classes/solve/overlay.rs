//! Functional-dependency improvement for pending record overlays.

use crate::types::classes::{Wanted, overlay_args};
use crate::types::{Checker, Type};

impl Checker<'_> {
    /// Two right-biased unions of the same input types have one result.
    #[inline(never)]
    pub(super) fn improve_pending_overlays(&mut self, pending: &[Wanted]) -> bool {
        let mut seen: Vec<(&[Type], Type, Type, Type)> = Vec::new();
        let mut changed = false;
        for wanted in pending {
            let constraint = self.canon(&wanted.constraint);
            let Some([left, right, out]) = overlay_args(&constraint) else {
                continue;
            };
            // Equal inputs determine equal outputs within the same assumptions.
            // Separate rank-2 callbacks may each bind an independent skolem
            // under their own local Overlay evidence.
            if let Some((_, _, _, previous)) = seen
                .iter()
                .find(|(scope, a, b, _)| *scope == wanted.givens && a == left && b == right)
            {
                if previous != out {
                    let before = self.canon(out);
                    if self
                        .inference_trial(|this| this.unify(previous, out))
                        .is_err()
                    {
                        self.expect(out, previous, wanted.span);
                    }
                    changed |= self.canon(out) != before;
                }
            } else {
                seen.push((&wanted.givens, left.clone(), right.clone(), out.clone()));
            }
        }
        changed
    }
}
