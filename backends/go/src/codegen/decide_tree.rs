//! Exhaustive, guard-free, loop-free decision-tree lowering (`if`/`else` and
//! inline-`default:` Go `switch`) for expression/discard/linear matches.

use flick_backend_support::decision::{Node, NodeId, Place, Test};
use flick_pretty::docvec;

use super::Gen;
use super::decide::{ArmOut, Walk};
use super::go_type::{GoType, OptCon};
use super::layout::{StmtItem, block};
use super::tuple::OrdCon;

impl<'a> Gen<'a> {
    pub(super) fn is_exhaustive_if_tree(&self, w: &Walk<'_, 'a>, id: NodeId) -> bool {
        match &w.graph.nodes[id] {
            Node::Leaf { .. } => true,
            Node::Guard { .. } | Node::Fail => false,
            Node::Switch {
                place,
                cases,
                default,
            } => {
                if cases.is_empty() {
                    return self.is_exhaustive_if_tree(w, *default);
                }
                let cases_ok = cases.iter().all(|(_, next)| {
                    w.graph.chain(*next, *default).0.is_empty()
                        && self.is_exhaustive_if_tree(w, *next)
                });
                if !cases_ok {
                    return false;
                }
                if matches!(w.graph.nodes[*default], Node::Fail) {
                    self.covers_all_variants(w, *place, cases)
                } else {
                    self.is_exhaustive_if_tree(w, *default)
                }
            }
        }
    }

    fn covers_all_variants(
        &self,
        w: &Walk<'_, 'a>,
        place: Place,
        cases: &[(Vec<Test<'_>>, NodeId)],
    ) -> bool {
        match self.place_type(w, place) {
            Some(GoType::Ordering) => {
                let (mut lt, mut eq, mut gt) = (false, false, false);
                for (tests, _) in cases {
                    for t in tests {
                        if let Test::Tag(c) = t {
                            match self.ord_con(c) {
                                Some(OrdCon::Lt) => lt = true,
                                Some(OrdCon::Eq) => eq = true,
                                Some(OrdCon::Gt) => gt = true,
                                None => {}
                            }
                        }
                    }
                }
                lt && eq && gt
            }
            Some(GoType::Opt(_)) => {
                let mut saw_none = false;
                let mut saw_some = false;
                for (tests, _) in cases {
                    for t in tests {
                        if let Test::Tag(c) = t {
                            match self.opt_con(c) {
                                Some(OptCon::None) => saw_none = true,
                                Some(OptCon::Some) => saw_some = true,
                                None => {}
                            }
                        }
                    }
                }
                saw_none && saw_some
            }
            Some(GoType::Adt(shape)) if !shape.variants.is_empty() => {
                let mut covered = vec![false; shape.variants.len()];
                for (tests, _) in cases {
                    for t in tests {
                        if let Test::Tag(c) = t
                            && let Some(vi) = shape.variant_index(c)
                        {
                            covered[vi] = true;
                        }
                    }
                }
                covered.into_iter().all(|b| b)
            }
            Some(GoType::List(_)) => {
                let (mut empty, mut non_empty) = (false, false);
                for (tests, _) in cases {
                    for t in tests {
                        match t {
                            Test::Len { n: 0, rest: false } => empty = true,
                            Test::Len { n: 0, rest: true } => {
                                empty = true;
                                non_empty = true;
                            }
                            Test::Len { n: 1, rest: true } => non_empty = true,
                            _ => {}
                        }
                    }
                }
                empty && non_empty
            }
            _ => false,
        }
    }

    pub(super) fn emit_if_tree(&mut self, w: &mut Walk<'_, 'a>, id: NodeId) {
        let a = self.a;
        let graph = w.graph;
        match &graph.nodes[id] {
            Node::Leaf { arm, binds } => {
                let saved = self.bind_arm(w, *arm, binds);
                match &w.out_mode {
                    ArmOut::Assign(r, want) => {
                        let v = self.expr_into(&w.arms[*arm].body, want.as_ref());
                        self.emit(docvec![a, *r, " = ", v]);
                    }
                    ArmOut::Discard => self.discard(&w.arms[*arm].body),
                    ArmOut::Linear(s, n, iv) => {
                        self.emit_linear_step(s, &w.arms[*arm].body, n, *iv);
                    }
                    ArmOut::Return => {
                        unreachable!("emit_if_tree is only used for loop-backed modes")
                    }
                }
                self.restore_go_types(saved);
            }
            Node::Switch {
                place,
                cases,
                default,
            } => {
                let (tested, fallback) = if matches!(graph.nodes[*default], Node::Fail) {
                    let ((_, last), rest) = cases.split_last().expect("exhaustive non-empty cases");
                    (rest, *last)
                } else {
                    (&cases[..], *default)
                };
                if tested.is_empty() {
                    self.emit_if_tree(w, fallback);
                    return;
                }
                if let Some(plan) = self.plan_switch(w, *place, tested) {
                    let switch_doc =
                        self.emit_switch_plan(w, *place, plan, Some(fallback), |g, w, next| {
                            g.emit_if_tree(w, next);
                        });
                    self.emit(switch_doc);
                    return;
                }
                let mut branches = Vec::with_capacity(tested.len());
                for (tests, next) in tested {
                    let cond = self.any(w, *place, tests);
                    let (stmts, ()) = self.block(|g| g.emit_if_tree(w, *next));
                    branches.push((cond, block(a, stmts)));
                }
                let (else_stmts, ()) = self.block(|g| g.emit_if_tree(w, fallback));
                let mut tail = else_stmts
                    .iter()
                    .any(|s| matches!(s, StmtItem::Doc(_)))
                    .then(|| block(a, else_stmts));
                for (cond, then_block) in branches.into_iter().rev() {
                    tail = Some(match tail {
                        Some(else_doc) => {
                            docvec![a, "if ", cond, " ", then_block, " else ", else_doc]
                        }
                        None => docvec![a, "if ", cond, " ", then_block],
                    });
                }
                if let Some(doc) = tail {
                    self.emit(doc);
                }
            }
            Node::Guard { .. } | Node::Fail => {
                unreachable!("guarded or failing nodes excluded by is_exhaustive_if_tree")
            }
        }
    }
}
