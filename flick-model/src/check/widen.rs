//! Widening service, error and capture rows in covariant
//! positions when a value fixes an open type variable under subsumption.

use std::mem;
use std::rc::Rc;

use super::regions::{add_live, live_stage};
use super::{Check, Checker};
use crate::types::{Caps, Fields, Row, Stage, Type, Var};
use crate::variance::Sign;

impl Checker<'_> {
    /// Open closed or rigid-tailed service and error rows, and empty code
    /// qualifiers, in covariant positions. `LeLive` allows no such growth
    /// in contravariant parameters or invariant `Ref`/data.
    pub(super) fn widen_for_meta(&mut self, ty: &Type) -> Type {
        let head = self.heads(ty);
        if self.alias(&head).is_some() {
            return head;
        }
        match head {
            Type::Captured(inner, c) => {
                // A capture-free first alternative need not be the only one.
                // Only the inferred common type grows, never a required `^{}`.
                let c = if c.is_empty() && matches!(&*inner, Type::Fun(..) | Type::Eff(..)) {
                    self.open_empty_qualifier()
                } else {
                    c
                };
                Type::Captured(Rc::new(self.widen_for_meta(&inner)), c)
            }
            Type::Bounded(inner, c) => Type::Bounded(Rc::new(self.widen_for_meta(&inner)), c),
            Type::Fun(p, Stage::Runtime(r, e), res) => Type::Fun(
                p,
                Stage::Runtime(self.widen_row(&r), self.widen_row(&e)),
                Rc::new(self.widen_for_meta(&res)),
            ),
            Type::Fun(p, Stage::Pure, res) => {
                let r_id = self.meta();
                let e_id = self.meta();
                let r = Row::var(Var::Meta(r_id));
                let e = Row::var(Var::Meta(e_id));
                self.widened_rows.push(r.clone());
                self.widened_rows.push(e.clone());
                self.widened_pure_stages.insert((r_id, e_id));
                Type::Fun(p, Stage::Runtime(r, e), Rc::new(self.widen_for_meta(&res)))
            }
            Type::Eff(r, e, res) => Type::Eff(
                self.widen_row(&r),
                self.widen_row(&e),
                Rc::new(self.widen_for_meta(&res)),
            ),
            Type::Layer(i, e, o) => Type::Layer(self.widen_row(&i), self.widen_row(&e), o),
            Type::Tuple(xs) => Type::Tuple(xs.iter().map(|x| self.widen_for_meta(x)).collect()),
            Type::Record(f) if f.tail.is_none() => Type::Record(Fields {
                excluded: f.excluded.clone(),
                fields: f
                    .fields
                    .iter()
                    .map(|(l, t)| (l.clone(), self.widen_for_meta(t)))
                    .collect(),
                tail: None,
            }),
            a @ Type::App(..) => {
                let Some((p, xs)) = self.data_args(&a) else {
                    return a;
                };
                let Some(signs) = self
                    .decls
                    .signs
                    .get(&p)
                    .filter(|s| s.len() == xs.len())
                    .cloned()
                else {
                    return a;
                };
                let args: Vec<Type> = xs
                    .into_iter()
                    .zip(signs)
                    .map(|(x, s)| match s {
                        Sign::Pos => self.widen_for_meta(&x),
                        Sign::Neg | Sign::Inv | Sign::Bi => x,
                    })
                    .collect();
                args.into_iter().fold(Type::Con(p), Type::app)
            }
            Type::Dict(c, xs) => {
                let Some(signs) = self
                    .decls
                    .class_signs
                    .get(&c)
                    .filter(|s| s.len() == xs.len())
                    .cloned()
                else {
                    return Type::Dict(c, xs);
                };
                let args: Rc<[Type]> = xs
                    .iter()
                    .zip(signs)
                    .map(|(x, s)| match s {
                        Sign::Pos => self.widen_for_meta(x),
                        Sign::Neg | Sign::Inv | Sign::Bi => x.clone(),
                    })
                    .collect();
                Type::Dict(c, args)
            }
            other => other,
        }
    }

    /// Adds a fresh row meta to a row that has no row meta yet (preserving
    /// already-open rows such as `-Log | ?s`).
    fn widen_row(&mut self, r: &Row) -> Row {
        let mut r = self.zonk_row(r);
        if r.vars.iter().any(|v| matches!(v, Var::Meta(_))) {
            return r;
        }
        let tail = Var::Meta(self.meta());
        r.vars.insert(tail.clone());
        self.widened_rows.push(Row::var(tail));
        r
    }

    /// The stage a call takes, `Live C` of the callee's qualifier `C` added
    /// to a runtime stage. A widened pure stage still open, `R⟨?r; ?e⟩`, is
    /// pure unless something puts a service or an error in its rows, so its
    /// `Live C` waits in a placeholder `?l` until settlement decides it.
    pub(super) fn call_stage(&mut self, s: &Stage, c: Caps) -> Stage {
        if let Stage::Runtime(r, e) = s
            && !c.is_empty()
            && let Some((r_id, e_id)) = self.open_widened_stage(r, e)
        {
            let l = self.meta();
            self.deferred_live.push((r_id, e_id, l, c));
            let mut r = r.clone();
            r.vars.insert(Var::Meta(l));
            return Stage::Runtime(r, e.clone());
        }
        live_stage(s, &c)
    }

    fn open_widened_stage(&self, r: &Row, e: &Row) -> Option<(u32, u32)> {
        let ([Var::Meta(r_id)], [Var::Meta(e_id)]) = (
            &r.vars.iter().cloned().collect::<Vec<_>>()[..],
            &e.vars.iter().cloned().collect::<Vec<_>>()[..],
        ) else {
            return None;
        };
        let pair = (*r_id, *e_id);
        let open = r.elems.is_empty()
            && e.elems.is_empty()
            && self.widened_pure_stages.contains(&pair)
            && [r, e]
                .into_iter()
                .all(|row| Self::still_open(&self.zonk_row(row)));
        open.then_some(pair)
    }

    /// No element and no rigid variable: nothing made the row runtime yet.
    fn still_open(row: &Row) -> bool {
        row.elems.is_empty() && row.vars.iter().all(|v| matches!(v, Var::Meta(_)))
    }

    /// Decides each deferred `Live`: `Live C` once its stage holds a service,
    /// an error or a rigid row variable, `none` once both its rows are
    /// `none`; a stage still open keeps waiting.
    pub(super) fn settle_deferred_live(&mut self) -> Check<()> {
        for (r, e, l, c) in mem::take(&mut self.deferred_live) {
            if self.slots[l as usize].solved.is_some() {
                continue;
            }
            let (zr, ze) = (
                self.zonk_row(&Row::var(Var::Meta(r))),
                self.zonk_row(&Row::var(Var::Meta(e))),
            );
            if !Self::still_open(&zr) || !Self::still_open(&ze) {
                self.bind_row(l, add_live(&Row::none(), &c))?;
            } else if zr.is_none() && ze.is_none() {
                self.bind_row(l, Row::none())?;
            } else {
                self.deferred_live.push((r, e, l, c));
            }
        }
        Ok(())
    }

    /// Closes any remaining unsolved metas added by subsumption widening to
    /// `Row::none()`. Called only during final settlement (`finish`), never
    /// mid-checking during GADT row-upper inference (`infer_row_upper`).
    pub(super) fn close_widened_rows(&mut self) -> Check<()> {
        let widened = mem::take(&mut self.widened_rows);
        for row in widened {
            for v in &self.zonk_row(&row).vars {
                if let Var::Meta(m) = v {
                    self.bind_row(*m, Row::none())?;
                }
            }
        }
        Ok(())
    }
}
