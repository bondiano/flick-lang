//! What a check typed each subterm at, for the Lean certificate of a
//! program (`crate::cert`, `docs/formal/certificates.md`): a node by the
//! address of its term, its types once the metas are solved.

mod import;

use std::collections::{BTreeSet, HashMap};
use std::ptr;
use std::rc::Rc;

use super::Checker;
use super::generalize::Inst;
use crate::syntax::{Name, Term};
use crate::types::{Row, Scheme, Stage, Type, Var};

#[derive(Clone, Debug, Default)]
pub struct Node {
    /// Original region-kind registration of unresolved inference variables.
    pub(crate) region_metas: Rc<BTreeSet<u32>>,
    /// The type its rule gave it.
    pub(crate) inferred: Option<Type>,
    /// What it was checked against.
    pub(crate) expected: Option<Type>,
    /// The scheme of a variable or a global, and the instance it took.
    pub(crate) instance: Option<(Scheme, Vec<Inst>)>,
    /// The scheme a `let` binds, on its right side.
    pub(crate) scheme: Option<Scheme>,
    /// The rigid variables a signed right side is checked at, those of its
    /// scheme in order.
    pub(crate) rigid: Option<Vec<Name>>,
    /// The stage of the body of a `try` on its own, and the errors of it
    /// that pass the arms.
    pub(crate) own: Option<(Stage, Row)>,
    /// The region the body of a `scope` runs in, as the check named it.
    pub(crate) region: Option<Name>,
    /// The error type of a term (Errors-In) gave the errors of a row.
    pub(crate) errors_in: Option<Type>,
    /// On the body of a `try`, the rows its arms `x` and `_` take the errors
    /// at: above what the body raises, as (Try) with (Sub) types it.
    pub(crate) caught: Vec<Row>,
}

/// The nodes of a check, by [`key`].
pub type Trace = HashMap<usize, Node>;

/// The node of `e`: the address of the term the check visited.
pub fn key(e: &Term) -> usize {
    ptr::from_ref(e) as usize
}

impl Checker<'_> {
    pub(super) fn note(&mut self, e: &Term, f: impl FnOnce(&mut Node)) {
        if let Some(t) = &mut self.trace {
            f(t.entry(key(e)).or_default());
        }
    }

    /// The trace with every solved meta substituted.
    pub(super) fn zonk_trace(&self, trace: &Trace) -> Trace {
        let region_metas: Rc<BTreeSet<u32>> = Rc::new(
            self.regions
                .kinds
                .iter()
                .filter_map(|var| match var {
                    Var::Meta(id) => Some(*id),
                    Var::Named(_) => None,
                })
                .collect(),
        );
        let inst = |i: &Inst| match i {
            Inst::Type(t) => Inst::Type(self.zonk(t)),
            Inst::Row(r) => Inst::Row(self.zonk_row(r)),
            Inst::Caps(c) => Inst::Caps(self.zonk_caps(c)),
            Inst::Tail(v) => Inst::Tail(v.clone()),
        };
        let scheme = |s: &Scheme| Scheme {
            overlays: s.map_overlays(|t| self.zonk(t)),
            body: self.zonk(&s.body),
            ..s.clone()
        };
        trace
            .iter()
            .map(|(k, n)| {
                let node = Node {
                    region_metas: region_metas.clone(),
                    inferred: n.inferred.as_ref().map(|t| self.zonk(t)),
                    expected: n.expected.as_ref().map(|t| self.zonk(t)),
                    instance: n
                        .instance
                        .as_ref()
                        .map(|(s, is)| (scheme(s), is.iter().map(inst).collect())),
                    scheme: n.scheme.as_ref().map(scheme),
                    rigid: n.rigid.clone(),
                    own: n
                        .own
                        .as_ref()
                        .map(|(s, r)| (self.zonk_stage(s), self.zonk_row(r))),
                    region: n.region.clone(),
                    errors_in: n.errors_in.as_ref().map(|t| self.zonk(t)),
                    caught: n.caught.iter().map(|r| self.zonk_row(r)).collect(),
                };
                (*k, node)
            })
            .collect()
    }
}
