//! A callback's own capture rows: `(a^u -> b)^c` reads as
//! `(forall u. a^u -> b)^c` (`reference/regions.md`), so `u` bounds the
//! callback's parameter only while the callback is checked.

use std::rc::Rc;

use super::{Checker, Solved, map_type_children};
use crate::syntax::{Name, Path};
use crate::types::{Caps, Type, Var};

impl Checker<'_> {
    /// The metas unsolved so far: only these can take a type a callback
    /// checked from here on gives them.
    pub(super) fn open_metas(&self) -> Vec<u32> {
        (0..self.slots.len())
            .filter(|&m| self.slots[m].solved.is_none())
            .filter_map(|m| u32::try_from(m).ok())
            .collect()
    }

    /// After a callback with the rigid rows `rigid` is checked: each meta
    /// of `open` the callback solved keeps its type without those rows, and
    /// what the callback put there must fit that type, as it fits a
    /// signature. An inline callback then types as its named, signed form,
    /// whose signature already fixed these metas.
    pub(super) fn release_callback_rows(&mut self, open: &[u32], rigid: &[Name]) {
        let rigid: Vec<Var> = rigid.iter().cloned().map(Var::Named).collect();
        for &m in open {
            if !matches!(self.slots[m as usize].solved, Some(Solved::Type(_))) {
                continue;
            }
            let held = self.zonk(&Type::Var(Var::Meta(m)));
            let released = release(&held, &rigid);
            if released != held {
                self.slots[m as usize].solved = Some(Solved::Type(released.clone()));
                // the two differ only in those bounds: (≤-Cap) alone remains
                self.hold(&[held], &[released], &Caps::default(), "≤-Cap");
            }
        }
    }
}

/// `t` without the bounds `^<={u}` of the rows `rigid`.
fn release(t: &Type, rigid: &[Var]) -> Type {
    match t {
        Type::Bounded(x, c)
            if rigid
                .iter()
                .any(|v| c.atoms.contains(v) || c.vars.contains(v)) =>
        {
            let kept = Caps {
                atoms: c
                    .atoms
                    .iter()
                    .filter(|v| !rigid.contains(v))
                    .cloned()
                    .collect(),
                vars: c
                    .vars
                    .iter()
                    .filter(|v| !rigid.contains(v))
                    .cloned()
                    .collect(),
                owner: c.owner,
            };
            let x = release(x, rigid);
            if kept.is_empty() {
                x
            } else {
                Type::Bounded(Rc::new(x), kept)
            }
        }
        _ => map_type_children(t, &|x| release(x, rigid), &Path::clone),
    }
}
