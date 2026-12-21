//! Unification of rows: record fields and the
//! service and error rows of runtime arrows. Labels are unique and their order
//! does not matter; a row without a tail is closed, so a record with extra
//! fields never passes for a smaller one (no width subtyping). A row may
//! extend several row variables, `r1 + r2`; equal ones cancel out.

use std::cmp::Ordering;

use super::Checker;
use super::elem::Elem;
use super::ty::{Norm, Row, Type, Written, without};
use super::unify::{Mismatch, Unified};

impl Checker<'_> {
    pub fn unify_rows(&mut self, left: &Row, right: &Row) -> Unified {
        let (left, right) = (Type::Row(left.clone()), Type::Row(right.clone()));
        self.unify_row_types(&left, &right)
    }

    /// Unifies two types of a row kind: rows, unions and row variables.
    #[allow(clippy::too_many_lines)]
    pub fn unify_row_types(&mut self, left: &Type, right: &Type) -> Unified {
        use super::gadt::row_facts::RowKind;
        let (left_ty, right_ty) = (left, right);
        if !self.store.row_equalities.is_empty() {
            let kinds = self
                .inferred_row_kind(left)
                .or_else(|| self.inferred_row_kind(right))
                .map_or_else(
                    || vec![RowKind::Services, RowKind::Errors],
                    |kind| vec![kind],
                );
            if kinds.into_iter().any(|kind| {
                self.row_implied(left, right, kind) && self.row_implied(right, left, kind)
            }) {
                return Ok(());
            }
        }
        // what a variable is solved to keeps where the row it comes from is written
        let (left_written, right_written) = (
            self.store.resolve(left).written(),
            self.store.resolve(right).written(),
        );
        let mut left_norm = self.store.normalize(left);
        let mut right_norm = self.store.normalize(right);
        if left_norm
            .entries
            .iter()
            .chain(&right_norm.entries)
            .any(|(label, _)| matches!(label, Elem::Capture(_) | Elem::Owner))
        {
            left_norm = Norm::default();
            right_norm = Norm::default();
            self.capture_row(left, &mut left_norm);
            self.capture_row(right, &mut right_norm);
        }
        self.merge_same_names(&mut left_norm)?;
        self.merge_same_names(&mut right_norm)?;
        self.unify_live(&mut left_norm, &mut right_norm)?;
        let (left, right) = (left_norm, right_norm);
        let (mut only_left, mut only_right) = (Vec::new(), Vec::new());
        let mut shared_entries = false;
        let (mut i, mut j) = (0, 0);
        while i < left.entries.len() || j < right.entries.len() {
            let order = match (left.entries.get(i), right.entries.get(j)) {
                (Some(left_field), Some(right_field)) => left_field.0.cmp(&right_field.0),
                (Some(_), None) => Ordering::Less,
                (None, _) => Ordering::Greater,
            };
            match order {
                Ordering::Equal => {
                    shared_entries = true;
                    let (left_mode, _) = super::local_storage::slot_parts(&left.entries[i].1);
                    let (right_mode, _) = super::local_storage::slot_parts(&right.entries[j].1);
                    if left_mode != right_mode {
                        return Err(Mismatch::FieldMode {
                            label: left.entries[i].0.to_string(),
                            actual: left_mode,
                            expected: right_mode,
                        });
                    }
                    self.unify(&left.entries[i].1, &right.entries[j].1)?;
                    i += 1;
                    j += 1;
                }
                Ordering::Less => {
                    only_left.push(left.entries[i].clone());
                    i += 1;
                }
                Ordering::Greater => {
                    only_right.push(right.entries[j].clone());
                    j += 1;
                }
            }
        }
        let tails_left: Vec<Type> = left
            .tails
            .iter()
            .filter(|t| !right.tails.contains(t))
            .cloned()
            .collect();
        let tails_right: Vec<Type> = right
            .tails
            .iter()
            .filter(|t| !left.tails.contains(t))
            .cloned()
            .collect();
        if tails_left.contains(&Type::Error) || tails_right.contains(&Type::Error) {
            return Ok(());
        }
        self.pair_variable(&mut only_left, &mut only_right, &tails_left, &tails_right)?;
        let missing = |only: &[(Elem, Type)], left| {
            only.first().map_or(Ok(()), |(label, _)| {
                Err(Mismatch::Label {
                    label: label.clone(),
                    left,
                })
            })
        };
        match (&tails_left[..], &tails_right[..]) {
            ([], []) => {
                missing(&only_left, true)?;
                missing(&only_right, false)
            }
            ([a], [b])
                if a.inference_meta_root().is_some() && b.inference_meta_root().is_some() =>
            {
                let b_root = b.inference_meta_root().expect("inference row tail");
                let rest = self
                    .store
                    .fresh_shared_row(a, b_root)
                    .expect("validated inference row");
                self.bind_inference(a, &extended(only_right, vec![rest.clone()]))?;
                self.bind_inference(b, &extended(only_left, vec![rest]))
            }
            ([Type::Without { row, gone }], [b]) if row.as_ref() == b => {
                self.unify_self_omission(row, gone, only_left, &only_right, true)
            }
            ([a], [Type::Without { row, gone }]) if a == row.as_ref() => {
                self.unify_self_omission(row, gone, only_right, &only_left, false)
            }
            ([Type::Without { row, gone }], [b])
                if row.inference_meta_root().is_some()
                    && b.inference_meta_root().is_some()
                    && row.inference_meta_root() != b.inference_meta_root() =>
            {
                let b_root = b.inference_meta_root().expect("inference row tail");
                let rest = self
                    .store
                    .fresh_shared_row(row, b_root)
                    .expect("validated inference row");
                let rhs = left_out(only_right, vec![rest.clone()], gone, false)?;
                let lhs = extended(
                    only_left,
                    vec![Type::Without {
                        row: Box::new(rest),
                        gone: gone.clone(),
                    }],
                );
                self.bind_inference(row, &rhs)?;
                self.bind_inference(b, &lhs)
            }
            ([a], [Type::Without { row, gone }])
                if a.inference_meta_root().is_some()
                    && row.inference_meta_root().is_some()
                    && a.inference_meta_root() != row.inference_meta_root() =>
            {
                let a_root = a.inference_meta_root().expect("inference row tail");
                let rest = self
                    .store
                    .fresh_shared_row(row, a_root)
                    .expect("validated inference row");
                let lhs = left_out(only_left, vec![rest.clone()], gone, true)?;
                let rhs = extended(
                    only_right,
                    vec![Type::Without {
                        row: Box::new(rest),
                        gone: gone.clone(),
                    }],
                );
                self.bind_inference(row, &lhs)?;
                self.bind_inference(a, &rhs)
            }
            ([tail], _) if tail.inference_meta_root().is_some() => {
                missing(&only_left, true)?;
                if shared_entries && self.grow_row_meta(tail) {
                    return self.unify_row_types(left_ty, right_ty);
                }
                self.bind_inference(
                    tail,
                    &written(extended(only_right, tails_right), right_written),
                )
            }
            (_, [tail]) if tail.inference_meta_root().is_some() => {
                missing(&only_right, false)?;
                if shared_entries && self.grow_row_meta(tail) {
                    return self.unify_row_types(left_ty, right_ty);
                }
                self.bind_inference(
                    tail,
                    &written(extended(only_left, tails_left), left_written),
                )
            }
            // `?m` less some names against a row: the least `?m` is that row,
            // which then holds none of the names
            ([Type::Without { row, gone }], _) if matches!(**row, Type::Meta(_)) => {
                missing(&only_left, true)?;
                let Some(_) = row.inference_meta_root() else {
                    return Err(Mismatch::Types(left.into_type(), right.into_type()));
                };
                self.bind_inference(row, &left_out(only_right, tails_right, gone, false)?)
            }
            (_, [Type::Without { row, gone }]) if matches!(**row, Type::Meta(_)) => {
                missing(&only_right, false)?;
                let Some(_) = row.inference_meta_root() else {
                    return Err(Mismatch::Types(left.into_type(), right.into_type()));
                };
                self.bind_inference(row, &left_out(only_left, tails_left, gone, true)?)
            }
            // `r1 + r2` against what is left empty: each variable is empty
            (metas, []) | ([], metas)
                if only_left.is_empty()
                    && only_right.is_empty()
                    && metas.iter().all(|t| matches!(t, Type::Meta(_))) =>
            {
                metas
                    .iter()
                    .try_for_each(|t| self.unify(t, &Type::empty_row()))
            }
            ([a], [b]) => {
                missing(&only_left, true)?;
                missing(&only_right, false)?;
                // An irreducible omission is already normalized. Calling
                // `unify` on this pair would enter this same branch forever.
                if matches!(a, Type::Without { .. }) || matches!(b, Type::Without { .. }) {
                    return Err(Mismatch::Types(left.into_type(), right.into_type()));
                }
                let (a, b) = (a.clone(), b.clone());
                self.unify(&a, &b)
            }
            _ => {
                missing(&only_left, true)?;
                missing(&only_right, false)?;
                Err(Mismatch::Types(left.into_type(), right.into_type()))
            }
        }
    }
}

impl Checker<'_> {
    /// `fields + (r - gone) = r` refines `r`, rather than giving it a cycle.
    fn unify_self_omission(
        &mut self,
        row: &Type,
        gone: &[Elem],
        fields: Vec<(Elem, Type)>,
        opposite: &[(Elem, Type)],
        left: bool,
    ) -> Unified {
        if let Some((label, _)) = opposite.first() {
            return Err(Mismatch::Label {
                label: label.clone(),
                left: !left,
            });
        }
        if let Some((label, _)) = fields
            .iter()
            .find(|(label, _)| !super::elem::gone_excludes(gone, label))
        {
            return Err(Mismatch::Label {
                label: label.clone(),
                left,
            });
        }
        let Some(root) = row.inference_meta_root() else {
            return Err(Mismatch::Types(
                extended(fields, vec![without(row.clone(), gone)]),
                row.clone(),
            ));
        };
        let rest = self
            .store
            .fresh_shared_row(row, root)
            .expect("validated inference row");
        self.bind_inference(row, &extended(fields, vec![without(rest, gone)]))
    }

    /// A closed row whose one unmatched element is a type variable, `{t}`
    /// against `{NotFound}`: the variable is that element.
    fn pair_variable(
        &mut self,
        only_left: &mut Vec<(Elem, Type)>,
        only_right: &mut Vec<(Elem, Type)>,
        tails_left: &[Type],
        tails_right: &[Type],
    ) -> Unified {
        let variable = |only: &[(Elem, Type)]| matches!(only, [(Elem::Error(_), _)]);
        let pair = match (&only_left[..], &only_right[..]) {
            ([(_, l)], [(_, r)])
                if variable(only_left) && tails_left.is_empty()
                    || variable(only_right) && tails_right.is_empty() =>
            {
                Some((l.clone(), r.clone()))
            }
            _ => None,
        };
        if let Some((l, r)) = pair {
            self.unify(&l, &r)?;
            only_left.clear();
            only_right.clear();
        }
        Ok(())
    }

    /// Unifies the elements of a row that have one name: `ValidationError a`
    /// and `ValidationError b` once a variable became the first.
    fn merge_same_names(&mut self, norm: &mut Norm) -> Unified {
        let mut i = 1;
        while i < norm.entries.len() {
            if norm.entries[i].0 == norm.entries[i - 1].0 {
                let (kept, same) = (norm.entries[i - 1].1.clone(), norm.entries.remove(i).1);
                // what each `Live` needs alive, `regions/live.rs`, is needed together
                if norm.entries[i - 1].0 == Elem::Live {
                    norm.entries[i - 1].1 = Type::Union(Box::new(kept), Box::new(same));
                    continue;
                }
                self.unify(&kept, &same)?;
            } else {
                i += 1;
            }
        }
        Ok(())
    }
}

/// The row a variable less the names `gone` equals: it may hold none of them,
/// or no row less them is this one. `left` says which side holds the entries.
fn left_out(
    entries: Vec<(Elem, Type)>,
    tails: Vec<Type>,
    gone: &[Elem],
    left: bool,
) -> Result<Type, Mismatch> {
    match entries
        .iter()
        .find(|(label, _)| super::elem::gone_excludes(gone, label))
    {
        Some((label, _)) => Err(Mismatch::Label {
            label: label.clone(),
            left,
        }),
        None => Ok(extended(entries, tails)),
    }
}

fn extended(entries: Vec<(Elem, Type)>, tails: Vec<Type>) -> Type {
    Norm { entries, tails }.into_type()
}

/// `row` with where it is written, when that is known.
fn written(mut row: Type, place: Written) -> Type {
    if let Type::Row(r) = &mut row
        && place.0.is_some()
    {
        r.written = place;
    }
    row
}

impl super::unify::Store {
    /// Zonks children of any non-atomic row tail (such as higher-kinded
    /// `Type::App` tails) so normalized actual and declared rows agree on the
    /// same canonical form during subrow growth, then deduplicates tails.
    pub(super) fn normalize_compound_tails(&self, tails: &mut Vec<Type>) {
        let mut zonked = false;
        for tail in tails.iter_mut() {
            let inner = match tail {
                Type::Without { row, .. } => row.as_mut(),
                other => other,
            };
            if !matches!(
                inner,
                Type::Meta(_)
                    | Type::Skolem(_)
                    | Type::Var(_)
                    | Type::Con { .. }
                    | Type::Symbol(_)
                    | Type::Error
            ) {
                *inner = inner.map_children(&mut |c| self.zonk(c));
                zonked = true;
            }
        }
        if zonked {
            let mut i = 0;
            while i < tails.len() {
                if tails[..i].contains(&tails[i]) {
                    tails.remove(i);
                } else {
                    i += 1;
                }
            }
        }
    }
}

#[cfg(test)]
mod compound_tail_tests {
    use crate::source::SourceMap;

    #[test]
    fn higher_kinded_error_row_tail_terminates_without_stack_overflow() {
        let mut sources = SourceMap::default();
        let file = sources.add(
            "compound_row_tail.fl",
            "\
module CompoundRowTail exposing (main)
type error Oops = Oops String
reading : (String ->{; e} String) ->{; rary e + {Oops}} String
let reading finish = finish \"hi\"
main : Unit ->{; AppError} Unit
let main () =
  let _ = try reading (fun _ -> Fail.fail (Oops \"x\")) with | Oops _ -> \"\"
  ()
",
        );
        let checked = crate::check(&sources, file);
        assert!(
            checked.iter().any(|d| d.code.to_string() == "FLICK-E002"),
            "expected clean E002 diagnostic, got: {checked:?}"
        );
    }
}
