//! Zonking types and rows while preserving `Arc<[Type]>` sharing in type-level
//! closure and thunk environments.

use std::collections::HashMap;
use std::sync::Arc;

use super::{Store, relabel};
use crate::types::elem::{Atom, Elem};
use crate::types::ty::{Effects, Fun, Index, Row, Type, canonicalize_fun_effects};

type EnvCache = Option<HashMap<usize, (Arc<[Type]>, Arc<[Type]>)>>;

impl Store {
    /// `t` with every bound variable replaced by its solution.
    pub fn zonk(&self, t: &Type) -> Type {
        self.zonk_with(t, &mut None)
    }

    fn zonk_with(&self, t: &Type, seen: &mut EnvCache) -> Type {
        let head = self.head(t);
        let t = head.as_ref();
        match t {
            Type::Meta(_)
            | Type::Skolem(_)
            | Type::Con { .. }
            | Type::Var(_)
            | Type::Symbol(_)
            | Type::Error => t.clone(),
            Type::Union(a, b) => self
                .normalize(&Type::Union(
                    Box::new(self.zonk_with(a, seen)),
                    Box::new(self.zonk_with(b, seen)),
                ))
                .into_type(),
            Type::Without { row, gone } => {
                let row = Box::new(self.zonk_with(row, seen));
                let gone = gone.iter().map(|label| self.zonk_label(label)).collect();
                self.normalize(&Type::Without { row, gone }).into_type()
            }
            Type::Record(row) | Type::Row(row) => {
                let row = self.zonk_row_with(row, seen);
                if matches!(t, Type::Record(_)) {
                    Type::Record(row)
                } else if row.entries.is_empty() && row.tail.is_some() {
                    *row.tail.expect("checked")
                } else {
                    Type::Row(row)
                }
            }
            Type::Fun {
                param_name,
                param,
                effects,
                stage,
                result,
            } => {
                let param = Box::new(self.zonk_with(param, seen));
                let result = Box::new(self.zonk_with(result, seen));
                let effects = effects.as_ref().map(|e| {
                    Box::new(Effects {
                        services: self.zonk_with(&e.services, seen),
                        errors: self.zonk_with(&e.errors, seen),
                        sync: e.sync,
                        direct: e.direct,
                        provides: e.provides.as_ref().map(|p| self.zonk_with(p, seen)),
                        widened_from_pure: e.widened_from_pure,
                        written: e.written.clone(),
                    })
                });
                let (effects, stage) = canonicalize_fun_effects(effects, *stage);
                Type::Fun {
                    param_name: param_name.clone(),
                    param,
                    effects,
                    stage,
                    result,
                }
            }
            Type::Captured {
                ty,
                captures,
                value,
                elided,
            } => Type::Captured {
                ty: Box::new(self.zonk_with(ty, seen)),
                captures: Box::new(self.zonk_with(captures, seen)),
                value: *value,
                elided: *elided,
            },
            Type::Index(index) => Type::Index(Box::new(self.zonk_index(index, seen))),
            _ => t.map_children(&mut |c| self.zonk_with(c, seen)),
        }
    }

    fn zonk_index(&self, index: &Index, seen: &mut EnvCache) -> Index {
        match index {
            Index::Apply { fun, args } => {
                let fun = match fun {
                    Fun::Closure { lam, env } => Fun::Closure {
                        lam: lam.clone(),
                        env: self.zonk_env(env, seen),
                    },
                    Fun::Thunk { term, env } => Fun::Thunk {
                        term: term.clone(),
                        env: self.zonk_env(env, seen),
                    },
                    other => other.clone(),
                };
                Index::Apply {
                    fun,
                    args: args.iter().map(|a| self.zonk_with(a, seen)).collect(),
                }
            }
            other => other.map_types(&mut |c| self.zonk_with(c, seen)),
        }
    }

    fn zonk_env(&self, env: &Arc<[Type]>, seen: &mut EnvCache) -> Arc<[Type]> {
        if env.is_empty() {
            return Arc::clone(env);
        }
        let key = Arc::as_ptr(env).cast::<()>() as usize;
        if let Some((_, cached)) = seen.as_ref().and_then(|map| map.get(&key)) {
            return Arc::clone(cached);
        }
        let zonked: Arc<[Type]> = env
            .iter()
            .map(|t| self.zonk_with(t, seen))
            .collect::<Vec<_>>()
            .into();
        // Retain `env` until this zonk finishes so a temporary `Cow::Owned`
        // projection from `self.head` cannot free and reuse `key`.
        seen.get_or_insert_with(HashMap::new)
            .insert(key, (Arc::clone(env), Arc::clone(&zonked)));
        zonked
    }

    /// A row with nested row tails merged into one entry list.
    pub fn zonk_row(&self, row: &Row) -> Row {
        self.zonk_row_with(row, &mut None)
    }

    #[inline(never)]
    fn zonk_row_with(&self, row: &Row, seen: &mut EnvCache) -> Row {
        let mut entries: Vec<(Elem, Type)> = row
            .entries
            .iter()
            .map(|(l, t)| {
                let t = self.zonk_with(t, seen);
                (relabel(&self.zonk_label(l), &t), t)
            })
            .collect();
        let mut tail = row.tail.as_ref().map(|t| self.zonk_with(t, seen));
        let optional = if matches!(tail, Some(Type::Row(_))) {
            let mut optional: Vec<Elem> = row.optional_slice().to_vec();
            while let Some(Type::Row(inner)) = tail {
                entries.extend(inner.entries);
                if let Some(inner_opt) = inner.optional {
                    optional.extend(*inner_opt);
                }
                tail = inner.tail.map(|t| *t);
            }
            Row::box_optional(optional)
        } else {
            row.optional.clone()
        };
        Row::sort_entries(&mut entries);
        entries.dedup();
        super::super::effects::sealed::absorb_sealed(&mut entries);
        Row {
            entries,
            tail: tail.map(Box::new),
            optional,
            written: row.written.clone(),
        }
    }

    /// Semantic atoms in omission/provided labels follow their root as well.
    /// Named field keys and frozen literals are never interpreted as variables.
    pub(in crate::types) fn zonk_label(&self, label: &Elem) -> Elem {
        let atom = match label {
            Elem::Provided(inner) => return Elem::Provided(Box::new(self.zonk_label(inner))),
            Elem::Capture(atom) | Elem::Error(atom) | Elem::Service(atom) => atom,
            Elem::Named(_) | Elem::Live | Elem::Owner | Elem::ProvidedAny => return label.clone(),
        };
        let ty = match atom {
            Atom::Meta(meta) => Type::Meta(meta.clone()),
            Atom::Var(_) | Atom::Skolem(_) => return label.clone(),
        };
        relabel(label, &self.resolve(&ty))
    }
}
