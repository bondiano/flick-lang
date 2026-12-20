//! Go `switch` and type-switch lowering for [`flick_backend_support::decision`]
//! graphs (`#2248`).

use std::collections::HashSet;

use flick_backend_support::decision::{Graph, NodeId, Place, Test};
use flick_ir::Lit;
use flick_pretty::{Document, Documentable, docvec};

use super::adt::AdtShape;
use super::arith::Native;
use super::decide::{TypeSwitchBind, Walk};
use super::go_type::GoType;
use super::layout::{INDENT, StmtItem, block, finish_stmts, statement};
use super::{Gen, names, own};

#[derive(Hash, PartialEq, Eq)]
enum SwitchLitKey {
    Int(i32),
    Int8(i8),
    Int16(i16),
    Int64(i64),
    UInt8(u8),
    UInt16(u16),
    UInt32(u32),
    UInt64(u64),
    Bool(bool),
    String(String),
}

fn is_switchable_native(native: Native) -> bool {
    matches!(
        native,
        Native::Int
            | Native::Int8
            | Native::Int16
            | Native::Int64
            | Native::UInt8
            | Native::UInt16
            | Native::UInt32
            | Native::UInt64
            | Native::Bool
            | Native::String
    )
}

fn switch_lit_key(lit: &Lit, subject_native: Option<Native>) -> Option<SwitchLitKey> {
    match (lit, subject_native) {
        (Lit::Int(n), None | Some(Native::Int)) => Some(SwitchLitKey::Int(*n)),
        (Lit::Int8(n), None | Some(Native::Int8)) => Some(SwitchLitKey::Int8(*n)),
        (Lit::Int16(n), None | Some(Native::Int16)) => Some(SwitchLitKey::Int16(*n)),
        (Lit::Int64(n), None | Some(Native::Int64)) => Some(SwitchLitKey::Int64(*n)),
        (Lit::UInt8(n), None | Some(Native::UInt8)) => Some(SwitchLitKey::UInt8(*n)),
        (Lit::UInt16(n), None | Some(Native::UInt16)) => Some(SwitchLitKey::UInt16(*n)),
        (Lit::UInt32(n), None | Some(Native::UInt32)) => Some(SwitchLitKey::UInt32(*n)),
        (Lit::UInt64(n), None | Some(Native::UInt64)) => Some(SwitchLitKey::UInt64(*n)),
        (Lit::Bool(b), None | Some(Native::Bool)) => Some(SwitchLitKey::Bool(*b)),
        (Lit::String(s), None | Some(Native::String)) => Some(SwitchLitKey::String(s.clone())),
        _ => None,
    }
}

pub(super) enum SwitchPlan<'a> {
    TypeSwitch {
        cases: Vec<(Vec<Document<'a>>, Option<String>, NodeId)>,
    },
    ExprSwitch {
        expr: Document<'a>,
        cases: Vec<(Vec<Document<'a>>, NodeId)>,
    },
}

impl<'a> Gen<'a> {
    pub(super) fn plan_switch(
        &mut self,
        w: &mut Walk<'_, 'a>,
        place: Place,
        cases: &[(Vec<Test<'_>>, NodeId)],
    ) -> Option<SwitchPlan<'a>> {
        if cases.len() < 2 || cases.iter().any(|(tests, _)| tests.is_empty()) {
            return None;
        }
        let place_ty = self.place_type(w, place);
        match place_ty {
            None => self
                .plan_type_switch(cases)
                .or_else(|| self.plan_lit_switch(w, place, None, cases)),
            Some(GoType::Adt(shape)) if shape.has_discriminant() => {
                self.plan_adt_tag_switch(w, place, &shape, cases)
            }
            Some(GoType::Ordering) => self.plan_ordering_switch(w, place, cases),
            Some(GoType::Scalar(native)) if is_switchable_native(native) => {
                self.plan_lit_switch(w, place, Some(native), cases)
            }
            _ => None,
        }
    }

    fn plan_type_switch(&mut self, cases: &[(Vec<Test<'_>>, NodeId)]) -> Option<SwitchPlan<'a>> {
        let mut seen = HashSet::new();
        for (tests, _) in cases {
            for test in tests {
                let Test::Tag(c) = test else {
                    return None;
                };
                if self.opt_con(c).is_some() {
                    return None;
                }
                let held = self.own_held(c)?;
                let ty = names::own_type(&c.module, &c.name);
                let case_ty = if matches!(held, own::Held::Zero) {
                    ty
                } else {
                    format!("*{ty}")
                };
                if !seen.insert(case_ty) {
                    return None;
                }
            }
        }
        let a = self.a;
        let mut planned = Vec::with_capacity(cases.len());
        for (tests, next) in cases {
            let mut labels = Vec::with_capacity(tests.len());
            let mut single_ctor = None;
            for test in tests {
                let Test::Tag(c) = test else {
                    unreachable!("validated above");
                };
                let (ty, held) = self.own_type(c).expect("validated own_held above");
                if matches!(held, own::Held::Zero) {
                    labels.push(a.text(a.alloc_str(&ty)));
                } else {
                    if tests.len() == 1 {
                        single_ctor = Some(ty.clone());
                    }
                    labels.push(docvec![a, "*", a.alloc_str(&ty)]);
                }
            }
            planned.push((labels, single_ctor, *next));
        }
        Some(SwitchPlan::TypeSwitch { cases: planned })
    }

    fn plan_adt_tag_switch(
        &mut self,
        w: &mut Walk<'_, 'a>,
        place: Place,
        shape: &AdtShape,
        cases: &[(Vec<Test<'_>>, NodeId)],
    ) -> Option<SwitchPlan<'a>> {
        let mut seen = HashSet::new();
        let mut planned = Vec::with_capacity(cases.len());
        let a = self.a;
        for (tests, next) in cases {
            let mut labels = Vec::with_capacity(tests.len());
            for test in tests {
                let Test::Tag(c) = test else {
                    return None;
                };
                let vi = shape.variant_index(c)?;
                if !seen.insert(vi) {
                    return None;
                }
                labels.push(vi.to_doc(a));
            }
            planned.push((labels, *next));
        }
        self.register_adt(shape);
        let subject = self.place(w, place);
        Some(SwitchPlan::ExprSwitch {
            expr: docvec![a, subject, ".tag"],
            cases: planned,
        })
    }

    fn plan_ordering_switch(
        &mut self,
        w: &mut Walk<'_, 'a>,
        place: Place,
        cases: &[(Vec<Test<'_>>, NodeId)],
    ) -> Option<SwitchPlan<'a>> {
        let mut seen = HashSet::new();
        let mut planned = Vec::with_capacity(cases.len());
        let a = self.a;
        for (tests, next) in cases {
            let mut labels = Vec::with_capacity(tests.len());
            for test in tests {
                let Test::Tag(c) = test else {
                    return None;
                };
                let oc = self.ord_con(c)?;
                if !seen.insert(oc.go_lit()) {
                    return None;
                }
                labels.push(a.text(oc.go_lit()));
            }
            planned.push((labels, *next));
        }
        let subject = self.place(w, place);
        Some(SwitchPlan::ExprSwitch {
            expr: subject,
            cases: planned,
        })
    }

    fn plan_lit_switch(
        &mut self,
        w: &mut Walk<'_, 'a>,
        place: Place,
        subject_native: Option<Native>,
        cases: &[(Vec<Test<'_>>, NodeId)],
    ) -> Option<SwitchPlan<'a>> {
        let mut seen = HashSet::new();
        for (tests, _) in cases {
            for test in tests {
                let Test::Lit(lit) = test else {
                    return None;
                };
                let key = switch_lit_key(lit, subject_native)?;
                if !seen.insert(key) {
                    return None;
                }
            }
        }
        let mut planned = Vec::with_capacity(cases.len());
        for (tests, next) in cases {
            let mut labels = Vec::with_capacity(tests.len());
            for test in tests {
                let Test::Lit(lit) = test else {
                    unreachable!("validated above");
                };
                labels.push(self.pattern_lit(lit, subject_native));
            }
            planned.push((labels, *next));
        }
        let subject = self.place(w, place);
        Some(SwitchPlan::ExprSwitch {
            expr: subject,
            cases: planned,
        })
    }

    /// Emits `plan` as a Go `switch` or type-switch, calling `emit_case` for
    /// each case target and optionally emitting an inline `default:` branch.
    pub(super) fn emit_switch_plan(
        &mut self,
        w: &mut Walk<'_, 'a>,
        place: Place,
        plan: SwitchPlan<'a>,
        default_in_switch: Option<NodeId>,
        mut emit_case: impl FnMut(&mut Self, &mut Walk<'_, 'a>, NodeId),
    ) -> Document<'a> {
        let a = self.a;
        self.break_barrier_depth += 1;
        let doc = match plan {
            SwitchPlan::TypeSwitch { cases } => {
                let subject = self.place(w, place);
                let var = self.temp();
                let mut any_used = false;
                let mut case_docs =
                    Vec::with_capacity(cases.len() + usize::from(default_in_switch.is_some()));
                for (labels, single_ctor, next) in cases {
                    let saved_places = w.places.clone();
                    let pushed = single_ctor.is_some();
                    if let Some(ctor_ty) = single_ctor {
                        w.type_switch_binds.push(TypeSwitchBind {
                            place,
                            var,
                            ctor_ty,
                            used: false,
                        });
                    }
                    let (stmts, ()) = self.block(|g| emit_case(g, w, next));
                    if pushed {
                        let popped = w.type_switch_binds.pop().expect("matched type-switch bind");
                        any_used |= popped.used;
                    }
                    w.places = saved_places;
                    let body = a.concat(finish_stmts(a, stmts)).nest(a, INDENT);
                    case_docs.push(statement(
                        a,
                        docvec![a, "case ", a.join(labels, a.text(", ")), ":", body],
                    ));
                }
                if let Some(def) = default_in_switch {
                    let saved_places = w.places.clone();
                    let (def_stmts, ()) = self.block(|g| emit_case(g, w, def));
                    w.places = saved_places;
                    if def_stmts.iter().any(|s| matches!(s, StmtItem::Doc(_))) {
                        let body = a.concat(finish_stmts(a, def_stmts)).nest(a, INDENT);
                        case_docs.push(statement(a, docvec![a, "default:", body]));
                    }
                }
                let header = if any_used {
                    docvec![a, "switch ", var, " := ", subject, ".(type) {"]
                } else {
                    docvec![a, "switch ", subject, ".(type) {"]
                };
                docvec![a, header, a.concat(case_docs), a.line(), "}"]
            }
            SwitchPlan::ExprSwitch { expr, cases } => {
                let mut case_docs =
                    Vec::with_capacity(cases.len() + usize::from(default_in_switch.is_some()));
                for (labels, next) in cases {
                    let saved_places = w.places.clone();
                    let (stmts, ()) = self.block(|g| emit_case(g, w, next));
                    w.places = saved_places;
                    let body = a.concat(finish_stmts(a, stmts)).nest(a, INDENT);
                    case_docs.push(statement(
                        a,
                        docvec![a, "case ", a.join(labels, a.text(", ")), ":", body],
                    ));
                }
                if let Some(def) = default_in_switch {
                    let saved_places = w.places.clone();
                    let (def_stmts, ()) = self.block(|g| emit_case(g, w, def));
                    w.places = saved_places;
                    if def_stmts.iter().any(|s| matches!(s, StmtItem::Doc(_))) {
                        let body = a.concat(finish_stmts(a, def_stmts)).nest(a, INDENT);
                        case_docs.push(statement(a, docvec![a, "default:", body]));
                    }
                }
                docvec![a, "switch ", expr, " {", a.concat(case_docs), a.line(), "}"]
            }
        };
        self.break_barrier_depth -= 1;
        doc
    }

    /// Emits `Node::Switch` as a Go `switch` (or `switch x := s.(type)`) when
    /// eligible, leaving `default` right after the `switch` so failing guards
    /// or nested pattern tests fall straight through to `default`.
    pub(super) fn try_emit_node_switch(
        &mut self,
        w: &mut Walk<'_, 'a>,
        place: Place,
        cases: &[(Vec<Test<'_>>, NodeId)],
        default: NodeId,
        fall: Option<NodeId>,
    ) -> bool {
        let Some(plan) = self.plan_switch(w, place, cases) else {
            return false;
        };
        let graph = w.graph;
        w.switch_depth += 1;
        let switch_doc = self.emit_switch_plan(w, place, plan, None, |g, w, next| {
            g.emit_node_case_body(w, graph, next, default);
        });
        w.switch_depth -= 1;
        self.emit(switch_doc);
        self.node(w, default, fall);
        true
    }

    fn emit_node_case_body(
        &mut self,
        w: &mut Walk<'_, 'a>,
        graph: &Graph<'_>,
        next: NodeId,
        default: NodeId,
    ) {
        let a = self.a;
        let (more, target) = graph.chain(next, default);
        if more.is_empty() {
            self.node(w, target, Some(default));
        } else {
            let mut conds = Vec::with_capacity(more.len());
            for (more_place, more_tests) in more {
                conds.push(self.any(w, more_place, more_tests));
            }
            let cond = a.join(conds, a.text(" && "));
            let (inner, ()) = self.block(|g| g.node(w, target, Some(default)));
            self.emit(docvec![a, "if ", cond, " ", block(a, inner)]);
        }
    }
}
