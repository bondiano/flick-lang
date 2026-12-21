//! Canonical encoding for [`Type`], [`Effects`], [`Row`], [`Elem`], and [`Atom`].

use std::cmp::Ordering;

use flick_ir::cmp_utf16;
use fln_literals::is_valid_module_name;

use crate::types::{Atom, Effects, Elem, Row, Type};

use super::NonCanonical;
use super::encoder::{Encoder, ResolvedTypeVar, list, node, ownership_tag};
use crate::ir::identity::cbor::{CborValue, encode_canonical};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum RowContext {
    /// Field row of a [`Type::Record`] (or its row/union/without tails).
    Field,
    /// Service, error, or provider row inside [`Effects`] or [`Elem::Provided`].
    Effect,
    /// Standalone [`Type::Row`], [`Type::Union`], or [`Type::Without`] outside a record or `Effects`.
    Generic,
}

#[derive(Clone, Debug, Eq)]
enum AtomSortKey {
    Bound(u64),
    TermHole(u32),
    Free(String),
}

impl AtomSortKey {
    const fn rank(&self) -> u8 {
        match self {
            Self::Bound(_) => 0,
            Self::TermHole(_) => 1,
            Self::Free(_) => 2,
        }
    }
}

impl Ord for AtomSortKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.rank()
            .cmp(&other.rank())
            .then_with(|| match (self, other) {
                (Self::Bound(a), Self::Bound(b)) => a.cmp(b),
                (Self::TermHole(a), Self::TermHole(b)) => a.cmp(b),
                (Self::Free(a), Self::Free(b)) => cmp_utf16(a, b),
                _ => Ordering::Equal,
            })
    }
}

impl PartialOrd for AtomSortKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for AtomSortKey {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

#[derive(Clone, Debug, Eq)]
enum ElemSortKey {
    FieldLabel(String),
    Qualified {
        module_cbor: Vec<u8>,
        member: String,
    },
    Capture(AtomSortKey),
    Error(AtomSortKey),
    Service(AtomSortKey),
    Live,
    Provided(Box<Self>),
    ProvidedAny,
    Owner,
}

impl ElemSortKey {
    const fn rank(&self) -> u8 {
        match self {
            Self::FieldLabel(_) => 0,
            Self::Qualified { .. } => 1,
            Self::Capture(_) => 2,
            Self::Error(_) => 3,
            Self::Service(_) => 4,
            Self::Live => 5,
            Self::Provided(_) => 6,
            Self::ProvidedAny => 7,
            Self::Owner => 8,
        }
    }
}

impl Ord for ElemSortKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.rank()
            .cmp(&other.rank())
            .then_with(|| match (self, other) {
                (Self::FieldLabel(a), Self::FieldLabel(b)) => cmp_utf16(a, b),
                (
                    Self::Qualified {
                        module_cbor: ma,
                        member: na,
                    },
                    Self::Qualified {
                        module_cbor: mb,
                        member: nb,
                    },
                ) => ma.cmp(mb).then_with(|| cmp_utf16(na, nb)),
                (Self::Capture(a), Self::Capture(b))
                | (Self::Error(a), Self::Error(b))
                | (Self::Service(a), Self::Service(b)) => a.cmp(b),
                (Self::Provided(a), Self::Provided(b)) => a.cmp(b),
                _ => Ordering::Equal,
            })
    }
}

impl PartialOrd for ElemSortKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for ElemSortKey {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

struct EncodedEntry {
    key: ElemSortKey,
    elem_cbor: CborValue,
    val_bytes: Vec<u8>,
    val_cbor: CborValue,
    optional: bool,
}

fn is_pure_effects(effects: &Effects) -> bool {
    !effects.sync
        && !effects.direct
        && effects.provides.is_none()
        && is_closed_empty_row(&effects.services)
        && is_closed_empty_row(&effects.errors)
}

fn is_closed_empty_row(ty: &Type) -> bool {
    match ty {
        Type::Row(row) => {
            row.entries.iter().all(|(l, _)| matches!(l, Elem::Live))
                && row.tail.as_deref().is_none_or(is_closed_empty_row)
        }
        Type::Union(a, b) => is_closed_empty_row(a) && is_closed_empty_row(b),
        Type::Without { row, .. } => is_closed_empty_row(row),
        _ => false,
    }
}

fn paired_matches_con(paired: Option<&Type>, module: &str, member: &str) -> bool {
    matches!(
        paired.map(|t| t.spine().0),
        Some(Type::Con { module: m, name: n }) if m == module && n == member
    )
}

impl Encoder<'_> {
    pub(super) fn encode_type(&mut self, ty: &Type) -> Result<CborValue, NonCanonical> {
        self.encode_type_in_row(ty, RowContext::Generic)
    }

    pub(super) fn encode_type_in_row(
        &mut self,
        ty: &Type,
        ctx: RowContext,
    ) -> Result<CborValue, NonCanonical> {
        Ok(match ty {
            Type::Con { module, name } => {
                node(0, [self.encode_module(module)?, name.as_str().into()])
            }
            Type::Var(name) => match self.resolve_type_var(name) {
                ResolvedTypeVar::Bound(idx) => node(1, [CborValue::Unsigned(idx)]),
                ResolvedTypeVar::BoundDict(idx) => node(2, [CborValue::Unsigned(idx)]),
                ResolvedTypeVar::TermHole(idx) => node(3, [CborValue::Unsigned(u64::from(idx))]),
                ResolvedTypeVar::TermHoleDict(idx) => {
                    node(4, [CborValue::Unsigned(u64::from(idx))])
                }
                ResolvedTypeVar::Free(free) => node(5, [free.into()]),
            },
            Type::Symbol(label) => node(6, [label.as_str().into()]),
            Type::Index(idx) => node(7, [self.encode_index(idx)?]),
            Type::App { head, arg } => node(8, [self.encode_type(head)?, self.encode_type(arg)?]),
            Type::Fun {
                param_name: _,
                param,
                effects,
                stage: _,
                result,
            } => {
                let param = self.encode_type(param)?;
                let eff = match effects {
                    None => CborValue::Null,
                    Some(effects) if is_pure_effects(effects) => CborValue::Null,
                    Some(effects) => self.encode_effects(effects)?,
                };
                let result = self.encode_type(result)?;
                node(9, [param, eff, result])
            }
            Type::Tuple(items) => node(10, [list(items, |t| self.encode_type(t))?]),
            Type::Record(row) => self.encode_record(row)?,
            Type::Row(_) | Type::Union(_, _) => self.encode_row_or_union(ty, ctx)?,
            Type::Without { row, gone } => self.encode_without(row, gone, ctx)?,
            Type::Captured {
                ty,
                captures,
                value,
                // Presentation-only mark for eliding hidden storage qualifiers in diagnostics.
                elided: _,
            } => node(
                15,
                [
                    self.encode_type(ty)?,
                    self.encode_type_in_row(captures, RowContext::Effect)?,
                    CborValue::Bool(*value),
                ],
            ),
            Type::Bounded { ty, captures } => node(
                16,
                [
                    self.encode_type(ty)?,
                    self.encode_type_in_row(captures, RowContext::Effect)?,
                ],
            ),
            Type::Forall {
                vars,
                constraints,
                body,
            } => {
                let binders = list(vars, |binder| {
                    Ok(CborValue::Array(vec![
                        self.encode_kind(&binder.kind)?,
                        ownership_tag(binder.ownership).into(),
                    ]))
                })?;
                self.with_type_binders(vars.iter().map(|b| b.name.clone()), |this| {
                    let encoded_constraints = list(constraints, |c| this.encode_type(c))?;
                    let encoded_body = this.encode_type(body)?;
                    Ok(node(17, [binders, encoded_constraints, encoded_body]))
                })?
            }
            Type::Exists {
                // Process-local lexical scope handle, never wire authority.
                scope: _,
                binder,
                contract,
                body,
            } => {
                let encoded_contract = self.encode_type(contract)?;
                let encoded_body = self.with_existential(binder, |this| this.encode_type(body))?;
                node(18, [encoded_contract, encoded_body])
            }
            Type::Erased(inner) => node(19, [self.encode_type(inner)?]),
            Type::Meta(_) => return Err(NonCanonical::UnresolvedMeta),
            Type::Skolem(_) => return Err(NonCanonical::Skolem),
            Type::Error => return Err(NonCanonical::Error),
        })
    }

    fn encode_effects(&mut self, effects: &Effects) -> Result<CborValue, NonCanonical> {
        let Effects {
            services,
            errors,
            sync,
            direct,
            provides,
            // Internal pure-widening marker and source-only span.
            widened_from_pure: _,
            written: _,
        } = effects;
        let encoded_services = self.encode_type_in_row(services, RowContext::Effect)?;
        let encoded_errors = self.encode_type_in_row(errors, RowContext::Effect)?;
        let encoded_provides = match provides {
            None => CborValue::Null,
            Some(row) => self.encode_type_in_row(row, RowContext::Effect)?,
        };
        Ok(CborValue::Array(vec![
            encoded_services,
            encoded_errors,
            CborValue::Bool(*sync),
            CborValue::Bool(*direct),
            encoded_provides,
        ]))
    }

    fn encode_record(&mut self, row: &Row) -> Result<CborValue, NonCanonical> {
        let mut entries = Vec::new();
        let mut tails = Vec::new();
        self.collect_row_struct(row, RowContext::Field, &mut entries, &mut tails)?;
        entries.sort_by(|a, b| {
            a.key
                .cmp(&b.key)
                .then_with(|| a.val_bytes.cmp(&b.val_bytes))
        });
        let encoded_entries = CborValue::Array(
            entries
                .into_iter()
                .map(|entry| {
                    if entry.optional {
                        CborValue::Array(vec![
                            entry.elem_cbor,
                            entry.val_cbor,
                            CborValue::Bool(true),
                        ])
                    } else {
                        CborValue::Array(vec![entry.elem_cbor, entry.val_cbor])
                    }
                })
                .collect(),
        );
        let tail = collapse_tails(tails);
        Ok(node(11, [encoded_entries, tail]))
    }

    fn encode_row_or_union(
        &mut self,
        ty: &Type,
        ctx: RowContext,
    ) -> Result<CborValue, NonCanonical> {
        let mut entries = Vec::new();
        let mut tails = Vec::new();
        self.collect_row_parts(ty, ctx, &mut entries, &mut tails)?;
        entries.sort_by(|a, b| {
            a.key
                .cmp(&b.key)
                .then_with(|| a.val_bytes.cmp(&b.val_bytes))
                .then_with(|| a.optional.cmp(&b.optional))
        });
        entries.dedup_by(|a, b| {
            a.key == b.key && a.val_bytes == b.val_bytes && a.optional == b.optional
        });
        tails.sort_by(|a, b| a.0.cmp(&b.0));
        tails.dedup_by(|a, b| a.0 == b.0);
        if entries.is_empty() {
            return Ok(match tails.len() {
                0 => node(12, [CborValue::Array(Vec::new()), CborValue::Null]),
                1 => tails.pop().expect("len is 1").1,
                _ => node(
                    13,
                    [CborValue::Array(
                        tails.into_iter().map(|(_, v)| v).collect(),
                    )],
                ),
            });
        }
        let encoded_entries = CborValue::Array(
            entries
                .into_iter()
                .map(|entry| {
                    if entry.optional {
                        CborValue::Array(vec![
                            entry.elem_cbor,
                            entry.val_cbor,
                            CborValue::Bool(true),
                        ])
                    } else {
                        CborValue::Array(vec![entry.elem_cbor, entry.val_cbor])
                    }
                })
                .collect(),
        );
        let tail = collapse_sorted_tails(tails);
        Ok(node(12, [encoded_entries, tail]))
    }

    fn collect_row_struct(
        &mut self,
        row: &Row,
        ctx: RowContext,
        entries: &mut Vec<EncodedEntry>,
        tails: &mut Vec<(Vec<u8>, CborValue)>,
    ) -> Result<(), NonCanonical> {
        let Row {
            entries: raw_entries,
            tail,
            optional,
            // Source-only span for diagnostic quick-fixes.
            written: _,
        } = row;
        let optional = optional.as_deref().map_or(&[][..], Vec::as_slice);
        for (elem, val_ty) in raw_entries {
            let (key, elem_cbor) = self.encode_elem(elem, ctx, Some(val_ty))?;
            let val_cbor = self.encode_type(val_ty)?;
            let val_bytes = encode_canonical(&val_cbor);
            let is_optional = optional.binary_search_by(|o| o.cmp(elem)).is_ok();
            entries.push(EncodedEntry {
                key,
                elem_cbor,
                val_bytes,
                val_cbor,
                optional: is_optional,
            });
        }
        if let Some(tail) = tail {
            self.collect_row_parts(tail, ctx, entries, tails)?;
        }
        Ok(())
    }

    fn collect_row_parts(
        &mut self,
        ty: &Type,
        ctx: RowContext,
        entries: &mut Vec<EncodedEntry>,
        tails: &mut Vec<(Vec<u8>, CborValue)>,
    ) -> Result<(), NonCanonical> {
        match ty {
            Type::Row(row) => self.collect_row_struct(row, ctx, entries, tails),
            Type::Union(left, right) => {
                self.collect_row_parts(left, ctx, entries, tails)?;
                self.collect_row_parts(right, ctx, entries, tails)
            }
            Type::Without { row, gone } if gone.is_empty() => {
                self.collect_row_parts(row, ctx, entries, tails)
            }
            other => {
                let cbor = self.encode_type_in_row(other, ctx)?;
                let bytes = encode_canonical(&cbor);
                tails.push((bytes, cbor));
                Ok(())
            }
        }
    }

    fn encode_without(
        &mut self,
        row: &Type,
        gone: &[Elem],
        ctx: RowContext,
    ) -> Result<CborValue, NonCanonical> {
        let mut inner = row;
        let mut all_gone: Vec<&Elem> = gone.iter().collect();
        while let Type::Without {
            row: next,
            gone: more,
        } = inner
        {
            all_gone.extend(more.iter());
            inner = next;
        }
        let mut encoded_gone = Vec::with_capacity(all_gone.len());
        for elem in all_gone {
            encoded_gone.push(self.encode_elem(elem, ctx, None)?);
        }
        encoded_gone.sort_by(|a, b| a.0.cmp(&b.0));
        encoded_gone.dedup_by(|a, b| a.0 == b.0);
        let encoded_inner = self.encode_type_in_row(inner, ctx)?;
        if encoded_gone.is_empty() {
            return Ok(encoded_inner);
        }
        Ok(node(
            14,
            [
                encoded_inner,
                CborValue::Array(encoded_gone.into_iter().map(|(_, v)| v).collect()),
            ],
        ))
    }

    fn encode_elem(
        &self,
        elem: &Elem,
        ctx: RowContext,
        paired_ty: Option<&Type>,
    ) -> Result<(ElemSortKey, CborValue), NonCanonical> {
        Ok(match elem {
            Elem::Named(label) => self.encode_named_elem(label, ctx, paired_ty)?,
            Elem::Capture(atom) => {
                let (key, cbor) = self.encode_atom(atom)?;
                (ElemSortKey::Capture(key), node(2, [cbor]))
            }
            Elem::Error(atom) => {
                let (key, cbor) = self.encode_atom(atom)?;
                (ElemSortKey::Error(key), node(3, [cbor]))
            }
            Elem::Service(atom) => {
                let (key, cbor) = self.encode_atom(atom)?;
                (ElemSortKey::Service(key), node(4, [cbor]))
            }
            Elem::Live => (ElemSortKey::Live, node(5, [])),
            Elem::Provided(inner) => {
                let (key, cbor) = self.encode_elem(inner, RowContext::Effect, None)?;
                (ElemSortKey::Provided(Box::new(key)), node(6, [cbor]))
            }
            Elem::ProvidedAny => (ElemSortKey::ProvidedAny, node(7, [])),
            Elem::Owner => (ElemSortKey::Owner, node(8, [])),
        })
    }

    fn encode_named_elem(
        &self,
        label: &str,
        ctx: RowContext,
        paired_ty: Option<&Type>,
    ) -> Result<(ElemSortKey, CborValue), NonCanonical> {
        let should_split = match ctx {
            RowContext::Field => false,
            RowContext::Effect => label.contains('.'),
            RowContext::Generic => label.rsplit_once('.').is_some_and(|(module, member)| {
                module.starts_with('$')
                    || is_valid_module_name(module)
                    || paired_matches_con(paired_ty, module, member)
            }),
        };
        if should_split && let Some((module, member)) = label.rsplit_once('.') {
            let module_cbor_val = self.encode_module(module)?;
            let module_cbor = encode_canonical(&module_cbor_val);
            let key = ElemSortKey::Qualified {
                module_cbor,
                member: member.to_owned(),
            };
            let val = node(1, [module_cbor_val, member.into()]);
            return Ok((key, val));
        }
        Ok((
            ElemSortKey::FieldLabel(label.to_owned()),
            node(0, [label.into()]),
        ))
    }

    fn encode_atom(&self, atom: &Atom) -> Result<(AtomSortKey, CborValue), NonCanonical> {
        match atom {
            Atom::Var(name) => Ok(match self.resolve_type_var(name) {
                ResolvedTypeVar::Bound(idx) | ResolvedTypeVar::BoundDict(idx) => {
                    (AtomSortKey::Bound(idx), node(0, [CborValue::Unsigned(idx)]))
                }
                ResolvedTypeVar::TermHole(idx) | ResolvedTypeVar::TermHoleDict(idx) => (
                    AtomSortKey::TermHole(idx),
                    node(1, [CborValue::Unsigned(u64::from(idx))]),
                ),
                ResolvedTypeVar::Free(free) => {
                    (AtomSortKey::Free(free.to_owned()), node(2, [free.into()]))
                }
            }),
            Atom::Meta(_) => Err(NonCanonical::UnresolvedMeta),
            Atom::Skolem(_) => Err(NonCanonical::Skolem),
        }
    }
}

fn collapse_tails(mut tails: Vec<(Vec<u8>, CborValue)>) -> CborValue {
    tails.sort_by(|a, b| a.0.cmp(&b.0));
    tails.dedup_by(|a, b| a.0 == b.0);
    collapse_sorted_tails(tails)
}

fn collapse_sorted_tails(mut tails: Vec<(Vec<u8>, CborValue)>) -> CborValue {
    match tails.len() {
        0 => CborValue::Null,
        1 => tails.pop().expect("len is 1").1,
        _ => node(
            13,
            [CborValue::Array(
                tails.into_iter().map(|(_, v)| v).collect(),
            )],
        ),
    }
}
