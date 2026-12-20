//! Lexical `GoType` environment and pattern binder typing for [`super::GoInlineCost`].

use std::collections::HashMap;
use std::mem;

use flick_backend_support::names as js_names;
use flick_backend_support::opt::LocalBinding;
use flick_ir::{Constructor, Pat, Rep};

use super::GoInlineCost;
use crate::codegen::go_type::{GoType, OptCon};
use crate::codegen::own::{self, Held};

/// Lazily memoized `GoType` environment over outer [`LocalBinding`]s plus inner
/// local bindings introduced inside a candidate expression.
pub(super) struct TypeEnv<'c, 's> {
    cost: &'c GoInlineCost<'c>,
    outer: &'s [(&'s str, LocalBinding<'s>)],
    outer_limit: usize,
    memo: HashMap<usize, Option<GoType>>,
    inner: Vec<(String, Option<GoType>)>,
}

impl<'c, 's> TypeEnv<'c, 's> {
    pub(super) fn new(
        cost: &'c GoInlineCost<'c>,
        outer: &'s [(&'s str, LocalBinding<'s>)],
    ) -> Self {
        Self {
            cost,
            outer,
            outer_limit: outer.len(),
            memo: HashMap::new(),
            inner: Vec::new(),
        }
    }

    pub(super) fn mark(&self) -> usize {
        self.inner.len()
    }

    pub(super) fn restore(&mut self, mark: usize) {
        self.inner.truncate(mark);
    }

    pub(super) fn push(&mut self, name: impl Into<String>, ty: Option<GoType>) {
        self.inner.push((name.into(), ty));
    }

    pub(super) fn push_pat(&mut self, pat: &Pat, subj: Option<&GoType>) {
        let typed = self.cost.pat_go_types(pat, subj);
        let mut binders = Vec::new();
        pat.binders(&mut binders);
        for b in binders {
            let found = typed
                .iter()
                .rev()
                .find_map(|(k, v)| (*k == b).then(|| v.clone()));
            self.inner.push((b.to_owned(), found));
        }
    }

    pub(super) fn lookup(&mut self, name: &str) -> Option<GoType> {
        if let Some((_, gt)) = self.inner.iter().rev().find(|(k, _)| k == name) {
            return gt.clone();
        }
        self.lookup_outer_in(name, self.outer_limit)
    }

    fn eval_at_outer(&mut self, idx: usize, expr: &flick_ir::Expr) -> Option<GoType> {
        let prev_limit = mem::replace(&mut self.outer_limit, idx);
        let saved_inner = mem::take(&mut self.inner);
        let resolved = self.cost.eval_any(expr, self).0;
        self.outer_limit = prev_limit;
        self.inner = saved_inner;
        resolved
    }

    fn lookup_outer_in(&mut self, name: &str, limit: usize) -> Option<GoType> {
        let idx = self.outer[..limit].iter().rposition(|(n, _)| *n == name)?;
        if let Some(cached) = self.memo.get(&idx) {
            return cached.clone();
        }
        // Guard against any pathological self-referential local before recursion.
        self.memo.insert(idx, None);
        let (binder_name, binding) = self.outer[idx];
        let resolved = match binding {
            LocalBinding::TopParam(ty) => {
                GoType::of(self.cost.lang, &self.cost.decls, ty.map(|t| &**t))
            }
            LocalBinding::ErasedParam(_) => None,
            LocalBinding::Let { value, .. } => self.eval_at_outer(idx, value),
            LocalBinding::Var { ty, value } => GoType::of(
                self.cost.lang,
                &self.cost.decls,
                ty.map(|t| &**t).or(value.ty.as_deref()),
            )
            .or_else(|| self.eval_at_outer(idx, value)),
            LocalBinding::Pattern { scrutinee, pat, .. } => {
                let subj = self.eval_at_outer(idx, scrutinee);
                self.cost
                    .pat_go_types(pat, subj.as_ref())
                    .into_iter()
                    .rev()
                    .find_map(|(k, gt)| (k == binder_name).then_some(gt))
            }
        };
        self.memo.insert(idx, resolved.clone());
        resolved
    }
}

impl GoInlineCost<'_> {
    pub(super) fn opt_con(&self, c: &Constructor) -> Option<OptCon> {
        match js_names::native(self.lang, c) {
            Some(js_names::Native::Some) => Some(OptCon::Some),
            Some(js_names::Native::None) => Some(OptCon::None),
            _ => None,
        }
    }

    pub(super) fn own_held(&self, c: &Constructor) -> Option<Held> {
        let own = own::is_owned_adt_type(self.own_modules.contains(&c.module), &c.module, &c.ty);
        if c.rep != Rep::Tagged || c.dicts > 0 || !own {
            return None;
        }
        if c.arity == 0 {
            return Some(Held::Zero);
        }
        if c.arity == 1
            && let Some(shape) = self.own_records.get(&(c.module.clone(), c.name.clone()))
        {
            return Some(Held::Record(shape.clone()));
        }
        let slots = self
            .own_fields
            .get(&(c.module.clone(), c.ty.clone(), c.name.clone()))
            .filter(|slots| slots.len() == c.arity)
            .cloned()
            .unwrap_or_else(|| vec![None; c.arity]);
        Some(Held::Fields(slots))
    }

    /// Pattern bindings guaranteed to receive a typed `GoType`, matching `predict.rs`.
    pub(super) fn pat_go_types<'p>(
        &self,
        pat: &'p Pat,
        subj: Option<&GoType>,
    ) -> Vec<(&'p str, GoType)> {
        let mut out = Vec::new();
        self.collect_pat_types(pat, subj, &mut out);
        out
    }

    fn collect_pat_types<'p>(
        &self,
        pat: &'p Pat,
        subj: Option<&GoType>,
        out: &mut Vec<(&'p str, GoType)>,
    ) {
        match pat {
            Pat::Wild | Pat::Lit(_) => {}
            Pat::Bind(name) => {
                if let Some(gt) = subj {
                    out.push((name.as_str(), gt.clone()));
                }
            }
            Pat::Tuple(items) => {
                for (i, item) in items.iter().enumerate() {
                    let slot = match subj {
                        Some(GoType::Tuple(shape)) => shape.field_go_type(i),
                        _ => None,
                    };
                    self.collect_pat_types(item, slot.as_ref(), out);
                }
            }
            Pat::List(items, rest) => {
                let (elem_ty, rest_ty) = match subj {
                    Some(GoType::List(elem)) => (Some(elem.as_ref()), subj),
                    _ => (None, None),
                };
                for item in items {
                    self.collect_pat_types(item, elem_ty, out);
                }
                if let Some(rest) = rest {
                    self.collect_pat_types(rest, rest_ty, out);
                }
            }
            Pat::Record(fields) => {
                for (label, p) in fields {
                    let slot = match subj {
                        Some(GoType::Record(shape)) => {
                            shape.index_of(label).and_then(|i| shape.field_go_type(i))
                        }
                        _ => None,
                    };
                    self.collect_pat_types(p, slot.as_ref(), out);
                }
            }
            Pat::Con(c, args) => self.collect_con_pat_types(c, args, subj, out),
            Pat::Or(alts) => {
                let mut iter = alts.iter();
                let Some(first) = iter.next() else {
                    return;
                };
                let mut common = Vec::new();
                self.collect_pat_types(first, subj, &mut common);
                for alt in iter {
                    let mut other = Vec::new();
                    self.collect_pat_types(alt, subj, &mut other);
                    common.retain(|pair| other.contains(pair));
                }
                out.extend(common);
            }
            Pat::As(inner, name) => {
                self.collect_pat_types(inner, subj, out);
                if let Some(gt) = subj {
                    out.push((name.as_str(), gt.clone()));
                }
            }
        }
    }

    fn collect_con_pat_types<'p>(
        &self,
        c: &Constructor,
        args: &'p [Pat],
        subj: Option<&GoType>,
        out: &mut Vec<(&'p str, GoType)>,
    ) {
        if let Some(GoType::Opt(repr)) = subj {
            if self.opt_con(c) == Some(OptCon::Some)
                && let Some(arg) = args.first()
            {
                let inner = repr.payload_go_type();
                self.collect_pat_types(arg, inner.as_ref(), out);
            }
            return;
        }
        if let Some(GoType::Adt(shape)) = subj {
            if let Some(vi) = shape.variant_index(c) {
                for (i, arg) in args.iter().enumerate() {
                    let slot = shape.field_go_type(vi, i);
                    self.collect_pat_types(arg, slot.as_ref(), out);
                }
            }
            return;
        }
        if c.rep == Rep::Tagged
            && let Some(Held::Record(shape)) = self.own_held(c)
        {
            if let Some(arg) = args.first() {
                let rec_ty = GoType::Record(shape);
                self.collect_pat_types(arg, Some(&rec_ty), out);
            }
            return;
        }
        let held = (c.rep == Rep::Tagged)
            .then(|| self.own_held(c))
            .flatten()
            .filter(Held::has_scalars);
        for (i, arg) in args.iter().enumerate() {
            let slot: Option<GoType> = held
                .as_ref()
                .and_then(|h| h.field_native(i))
                .map(GoType::Scalar);
            self.collect_pat_types(arg, slot.as_ref(), out);
        }
    }
}
