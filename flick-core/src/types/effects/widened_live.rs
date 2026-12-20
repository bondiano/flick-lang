//! The `Live` of a use of an arrow widened from pure.
//!
//! A pure arrow that fixes an open type variable is widened to fresh row
//! variables, and its services carry `Live C` for the regions it captures.
//! A call of such an arrow, or the arrow on the actual side of a
//! subsumption, uses its regions only if the arrow ends up a runtime stage.
//! While both of its rows are only unsolved row variables, that is not known
//! yet: the use holds `Live C` back on its row inclusion, and settlement
//! decides it. Rows that come to hold an element or a rigid row variable
//! require `Live C` at the use's own bound; rows that close empty drop it.
//! An arrow that is no open widened stage keeps the rule of every stage: a
//! runtime one needs `Live C`, a pure one nothing.

use crate::types::regions::add_live;
use crate::types::ty::{Effects, Norm, Type};
use crate::types::{Checker, Elem};

/// The `Live` a row inclusion holds back for the rows of a widened arrow.
#[derive(Debug, Clone)]
pub struct WaitingLive {
    services: Type,
    errors: Type,
    live: Type,
}

/// Where the rows of a widened arrow stand.
enum Widened {
    /// They hold an element or a rigid row variable: a runtime stage.
    Runtime,
    /// They closed empty: a pure stage.
    Pure,
    /// They are unsolved row variables only.
    Open,
}

impl Checker<'_> {
    /// `services`, the row a use of `effects` adds, with the arrow's `Live`
    /// held back while it is an open widened stage, or left out once it
    /// settled pure.
    pub(super) fn widened_use(
        &self,
        effects: &Effects,
        services: &Type,
    ) -> (Type, Option<WaitingLive>) {
        if effects.widened_from_pure.is_none() || effects.sync {
            return (services.clone(), None);
        }
        let mut norm = self.store.normalize(services);
        let Some(at) = (norm.entries.iter()).position(|(l, _)| matches!(l, Elem::Live)) else {
            return (services.clone(), None);
        };
        let state = self.widened(&effects.services, &effects.errors);
        if matches!(state, Widened::Runtime) {
            return (services.clone(), None);
        }
        let (_, live) = norm.entries.remove(at);
        let rest = norm.into_type();
        let waits = matches!(state, Widened::Open).then(|| WaitingLive {
            services: effects.services.clone(),
            errors: effects.errors.clone(),
            live,
        });
        (rest, waits)
    }

    /// Decides the held `Live` of each row inclusion whose widened arrow
    /// settled: it joins the inclusion's actual row for a runtime stage and
    /// is dropped for a pure one. Whether any joined.
    pub(super) fn settle_waiting_live(&mut self) -> bool {
        let mut joined = false;
        for i in 0..self.cx.subrows.len() {
            let Some(waits) = self.cx.subrows[i].waits.clone() else {
                continue;
            };
            match self.widened(&waits.services, &waits.errors) {
                Widened::Open => continue,
                Widened::Pure => {}
                Widened::Runtime => {
                    let atoms = self.live_atoms(&waits.live, &[]);
                    let actual = add_live(&self.cx.subrows[i].actual, atoms);
                    self.cx.subrows[i].actual = actual;
                    joined = true;
                }
            }
            self.cx.subrows[i].waits = None;
        }
        joined
    }

    /// Keeps the regions a held `Live` names out of a binding's
    /// generalization while the inclusion still waits for its arrow.
    pub(super) fn lower_waiting_live(&mut self) {
        for c in &self.cx.subrows {
            if let Some(waits) = &c.waits {
                self.store.lower(&waits.live);
            }
        }
    }

    fn widened(&self, services: &Type, errors: &Type) -> Widened {
        let mut services = self.store.normalize(services);
        services.entries.retain(|(l, _)| !matches!(l, Elem::Live));
        let errors = self.store.normalize(errors);
        let rows: [&Norm; 2] = [&services, &errors];
        if rows.iter().any(|row| !row.entries.is_empty())
            || rows
                .iter()
                .any(|row| row.tails.iter().any(|t| !matches!(t, Type::Meta(_))))
        {
            Widened::Runtime
        } else if rows.iter().all(|row| row.tails.is_empty()) {
            Widened::Pure
        } else {
            Widened::Open
        }
    }
}

#[cfg(test)]
mod tests;
