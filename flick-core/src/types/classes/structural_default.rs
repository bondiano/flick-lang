//! Compiler-owned structural `Default` solving for tuples and closed
//! non-storage records.

use std::fmt::Write as _;

use super::Dict;
use super::solve::{ClosedGivens, Outcome};
use crate::types::Checker;
use crate::types::local_storage::{is_storage_slot, mode_name, slot_parts};
use crate::types::ty::Type;
use crate::types::typing::DefaultShape;

impl Checker<'_> {
    /// Dispatches a structural tuple/record instance (`Eq`/`Ord`/`Hash`/`Show`
    /// or `Default`) after checking for conflicting quantified givens.
    #[inline(never)]
    pub(super) fn solve_structural(
        &mut self,
        c: &Type,
        class: (&str, &str),
        args: &[Type],
        givens: &ClosedGivens,
        chain: &mut Vec<Type>,
        is_default: bool,
    ) -> Outcome {
        if let Some(conflict) = self.structural_quant_conflict(c, class, args, givens) {
            return conflict;
        }
        if is_default {
            self.structural_default(c, givens, chain)
        } else {
            self.structural_instance(c, givens, chain)
        }
    }

    /// Solves structural `Default` for tuples and closed non-storage records
    /// by registering a compiler-synthesized shape instance in this module.
    #[inline(never)]
    fn structural_default(
        &mut self,
        c: &Type,
        givens: &ClosedGivens,
        chain: &mut Vec<Type>,
    ) -> Outcome {
        let (head, args) = c.spine();
        let class = head.clone();
        match args.first() {
            Some(Type::Tuple(items)) => {
                let mut dicts = Vec::with_capacity(items.len());
                let mut stuck = false;
                for item in items {
                    let goal = self.settled(Type::app(class.clone(), item.clone()));
                    match self.entail(&goal, givens, chain) {
                        Outcome::Solved(dict) => dicts.push(dict),
                        Outcome::Stuck => stuck = true,
                        other => return other,
                    }
                }
                if stuck {
                    return Outcome::Stuck;
                }
                let arity = items.len();
                let name = format!("$defaultTuple_{arity}");
                self.typing
                    .default_instances
                    .entry(name.clone())
                    .or_insert(DefaultShape::Tuple(arity));
                Outcome::Solved(Dict::Instance {
                    module: self.env.module.clone(),
                    name,
                    args: dicts,
                })
            }
            Some(Type::Record(row)) => {
                if let Some((label, slot)) = row.entries.iter().find(|(_, t)| is_storage_slot(t)) {
                    let (mode, _) = slot_parts(slot);
                    return Outcome::Missing(
                        c.clone(),
                        Some(format!(
                            "field `{label}` is {}; mutable and atomic records do not have structural `Default`",
                            mode_name(mode)
                        )),
                    );
                }
                match row.tail.as_deref() {
                    None => {}
                    Some(Type::Meta(_)) => return Outcome::Stuck,
                    Some(_) => {
                        return Outcome::Missing(
                            c.clone(),
                            Some(
                                "the record is open, so its other fields are not known; require the constraint for the whole record"
                                    .to_owned(),
                            ),
                        );
                    }
                }
                let mut fields = Vec::with_capacity(row.entries.len());
                let mut stuck = false;
                for (label, ty) in &row.entries {
                    let goal = self.settled(Type::app(class.clone(), ty.clone()));
                    match self.entail(&goal, givens, chain) {
                        Outcome::Solved(dict) => fields.push((label.to_string(), dict)),
                        Outcome::Stuck => stuck = true,
                        Outcome::Missing(missing, reason) => {
                            let reason = reason.map_or_else(
                                || format!("field `{label}` requires this instance"),
                                |why| format!("field `{label}` requires this instance: {why}"),
                            );
                            return Outcome::Missing(missing, Some(reason));
                        }
                        other => return other,
                    }
                }
                if stuck {
                    return Outcome::Stuck;
                }
                flick_ir::sort_by_utf16(&mut fields, |(label, _)| label.as_str());
                let (labels, dicts): (Vec<_>, Vec<_>) = fields.into_iter().unzip();
                let mut name = "$defaultRecord".to_owned();
                for label in &labels {
                    name.push('_');
                    for byte in label.bytes() {
                        let _ = write!(name, "{byte:02x}");
                    }
                }
                self.typing
                    .default_instances
                    .entry(name.clone())
                    .or_insert(DefaultShape::Record(labels));
                Outcome::Solved(Dict::Instance {
                    module: self.env.module.clone(),
                    name,
                    args: dicts,
                })
            }
            _ => Outcome::Missing(c.clone(), None),
        }
    }
}
