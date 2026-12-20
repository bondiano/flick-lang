//! Match arm lowering via [`flick_backend_support::decision`]: each scrutinee
//! test runs once; shared arm bodies emit once behind a `goto` label, and
//! loop-backed modes (`Assign`, `Discard`, `Linear`) terminate arms with `break`.

use std::collections::HashMap;

use flick_pretty::{Document, docvec};

use super::go_type::{GoType, Typed};
use super::layout::{StmtItem, block, statement};
use super::transient_emit::ActiveSession;
use super::{Gen, names};
use flick_backend_support::decision::{self, Graph, Node, NodeId, Place, Test};
use flick_ir::{Arm, Expr};

/// How each matched arm delivers its body.
#[derive(Clone)]
pub(super) enum ArmOut<'a> {
    /// Tail position: each arm returns from the enclosing Go function.
    Return,
    /// Expression position: each arm assigns into `var` of `ty` and `break`s.
    Assign(&'a str, Option<GoType>),
    /// Statement/discard position: each arm discards its body and `break`s.
    Discard,
    /// Transient linear step: updates `sess` in place and `break`s.
    Linear(Box<ActiveSession<'a>>, &'a str, bool),
}

impl ArmOut<'_> {
    pub(super) fn uses_loop(&self) -> bool {
        matches!(
            self,
            ArmOut::Assign(..) | ArmOut::Discard | ArmOut::Linear(..)
        )
    }
}

/// Active Go type-switch binding (`switch var := place.(type)`) for a single
/// boxed owned constructor case, letting field reads access `var` directly
/// without repeating `place.(*T_...)`.
pub(super) struct TypeSwitchBind<'a> {
    pub(super) place: Place,
    pub(super) var: &'a str,
    pub(super) ctor_ty: String,
    pub(super) used: bool,
}

/// What the emitter knows of the graph it writes.
pub(super) struct Walk<'g, 'a> {
    pub(super) graph: &'g Graph<'g>,
    pub(super) arms: &'g [Arm],
    /// The Go of each place, once written.
    pub(super) places: Vec<Option<Document<'a>>>,
    /// The typed Go representation of place 0 (the scrutinee), if any.
    pub(super) scrutinee_ty: Option<GoType>,
    /// The label of the body of each arm reached from several branches.
    pub(super) labels: Vec<Option<&'a str>>,
    /// Agreed Go types of variables bound by shared arms (`goto`).
    pub(super) shared_types: HashMap<&'g str, Option<GoType>>,
    /// How arm bodies deliver their values.
    pub(super) out_mode: ArmOut<'a>,
    /// Nesting depth inside emitted Go `switch` statements in `Gen::node`.
    pub(super) switch_depth: usize,
    /// Lazy label for the enclosing match `for` loop when an arm breaks from
    /// inside a Go `switch`.
    pub(super) loop_label: Option<&'a str>,
    /// Whether `loop_label` was referenced by at least one `break <label>`.
    pub(super) used_loop_label: bool,
    /// Stack of active single-constructor Go type-switch bindings.
    pub(super) type_switch_binds: Vec<TypeSwitchBind<'a>>,
}

impl<'a> Gen<'a> {
    /// The arms of a `match` on `subject` as their decision graph; `false`
    /// when it has none, and the arms are tried one by one.
    pub(super) fn decide(
        &mut self,
        subject: Document<'a>,
        subject_ty: Option<&GoType>,
        arms: &[Arm],
        out_mode: &ArmOut<'a>,
    ) -> bool {
        let Some(graph) = decision::build(arms) else {
            return false;
        };
        let a = self.a;
        let reached = graph.reached(arms.len());
        let labels: Vec<Option<&'a str>> = (reached.iter())
            .map(|&n| (n > 1).then(|| a.alloc_str(&format!("arm_{}", self.temp()))))
            .collect();
        let mut w = Walk {
            graph: &graph,
            arms,
            places: vec![None; graph.places.len()],
            scrutinee_ty: subject_ty.cloned(),
            labels,
            shared_types: HashMap::new(),
            out_mode: out_mode.clone(),
            switch_depth: 0,
            loop_label: None,
            used_loop_label: false,
            type_switch_binds: Vec::new(),
        };
        w.places[0] = Some(subject);
        let shared = w.labels.iter().any(Option::is_some);
        let saved_env = self.save_local_env();
        if !shared && out_mode.uses_loop() && self.is_exhaustive_if_tree(&w, graph.root) {
            self.emit_if_tree(&mut w, graph.root);
            self.restore_local_env(saved_env);
            return true;
        }
        let mut out: Vec<StmtItem<'a>> = Vec::new();
        if out_mode.uses_loop() {
            self.break_barrier_depth += 1;
        }
        if shared {
            self.emit_shared_arm_locals(&mut w, &mut out);
            let (tests, ()) = self.block(|g| g.node(&mut w, graph.root, None));
            out.push(statement(a, block(a, tests)).into());
            for (arm, label) in arms.iter().zip(&w.labels) {
                if let Some(label) = label {
                    let (body, ()) = self.block(|g| g.arm_body(&arm.body, out_mode));
                    out.push(statement(a, docvec![a, *label, ": ", block(a, body)]).into());
                }
            }
        } else {
            let (tests, ()) = self.block(|g| g.node(&mut w, graph.root, None));
            out.extend(tests);
        }
        if out_mode.uses_loop() {
            self.break_barrier_depth -= 1;
        }
        self.restore_local_env(saved_env);
        if out_mode.uses_loop() {
            if let Some(label) = w.loop_label.filter(|_| w.used_loop_label) {
                self.emit(docvec![a, label, ": for ", block(a, out)]);
            } else {
                self.emit(docvec![a, "for ", block(a, out)]);
            }
        } else {
            self.buf.extend(out);
            if shared || !ends_in_failure(&graph) {
                self.fail(&ArmOut::Return);
            }
        }
        true
    }

    fn emit_shared_arm_locals(&mut self, w: &mut Walk<'_, 'a>, out: &mut Vec<StmtItem<'a>>) {
        let a = self.a;
        // the names of an arm gone to, assigned by each branch that goes there;
        // keep a typed Go type when every branch reaching the arm agrees on it
        let mut order: Vec<&str> = Vec::new();
        for node in &w.graph.nodes {
            if let Node::Guard { arm, binds, .. } | Node::Leaf { arm, binds } = node
                && w.labels[*arm].is_some()
            {
                for &(name, place) in binds {
                    let place_ty = self.place_type(w, place);
                    w.shared_types
                        .entry(name)
                        .and_modify(|slot| {
                            if *slot != place_ty {
                                *slot = None;
                            }
                        })
                        .or_insert_with(|| {
                            order.push(name);
                            place_ty
                        });
                }
            }
        }
        for name in order {
            let local = a.alloc_str(&names::local(name));
            let ty = w.shared_types[name].clone();
            if let Some(gt) = &ty {
                self.register_go_type(gt);
            }
            let go_ty = self.go_type_name(ty.as_ref());
            out.push(statement(a, docvec![a, "var ", local, " ", go_ty]).into());
            out.push(StmtItem::Guard(local));
            self.forget_schema_local(name);
            self.local_funcs.remove(name);
            match ty {
                Some(gt) => {
                    self.go_types.insert(name.to_owned(), gt);
                }
                None => {
                    self.go_types.remove(name);
                }
            }
        }
    }

    /// The body of an arm: its value in `result`, discarded, or returned.
    pub(super) fn arm_body(&mut self, body: &Expr, out_mode: &ArmOut<'a>) {
        self.arm_body_with_break(body, out_mode, self.a.text("break"));
    }

    fn arm_body_in(&mut self, w: &mut Walk<'_, 'a>, body: &Expr) {
        let out_mode = w.out_mode.clone();
        let brk = if out_mode.uses_loop() && w.switch_depth > 0 {
            let label = *w
                .loop_label
                .get_or_insert_with(|| self.a.alloc_str(&format!("match_{}", self.temp())));
            w.used_loop_label = true;
            docvec![self.a, "break ", label]
        } else {
            self.a.text("break")
        };
        self.arm_body_with_break(body, &out_mode, brk);
    }

    fn arm_body_with_break(&mut self, body: &Expr, out_mode: &ArmOut<'a>, brk: Document<'a>) {
        match out_mode {
            ArmOut::Assign(r, want) => {
                let v = self.expr_into(body, want.as_ref());
                self.emit(docvec![self.a, *r, " = ", v]);
                self.emit(brk);
            }
            ArmOut::Discard => {
                self.discard(body);
                self.emit(brk);
            }
            ArmOut::Linear(s, n, iv) => {
                self.emit_linear_step(s, body, n, *iv);
                self.emit(brk);
            }
            ArmOut::Return => self.tail_expr(body),
        }
    }

    /// The statement of a value no arm matches.
    fn fail(&mut self, out_mode: &ArmOut<'a>) {
        self.emit(match (out_mode.uses_loop(), &self.returns) {
            (true, _) => "flickrt.NoMatch()",
            (false, Some(_)) => "panic(flickrt.NoMatch())",
            (false, None) => "return flickrt.NoMatch()",
        });
    }

    /// The code of node `id`; nothing where it is the node `fall`, which
    /// the code reaches when it leaves the block (see [`Graph::elided`]).
    pub(super) fn node(&mut self, w: &mut Walk<'_, 'a>, id: NodeId, fall: Option<NodeId>) {
        if w.graph.elided(id, fall) {
            return;
        }
        let a = self.a;
        let graph = w.graph;
        match &graph.nodes[id] {
            Node::Switch {
                place,
                cases,
                default,
            } => {
                if self.try_emit_node_switch(w, *place, cases, *default, fall) {
                    return;
                }
                for (tests, next) in cases {
                    let (more, next) = graph.chain(*next, *default);
                    let mut conds = vec![self.any(w, *place, tests)];
                    for (place, tests) in more {
                        conds.push(self.any(w, place, tests));
                    }
                    let cond = a.join(conds, a.text(" && "));
                    let (stmts, ()) = self.block(|g| g.node(w, next, Some(*default)));
                    self.emit(docvec![a, "if ", cond, " ", block(a, stmts)]);
                }
                self.node(w, *default, fall);
            }
            Node::Guard {
                arm,
                binds,
                otherwise,
            } => {
                let saved = self.bind_arm(w, *arm, binds);
                let guard = w.arms[*arm].guard.as_ref().expect("a guarded arm");
                let test = self.expr_bool(guard).doc;
                let (then, ()) = self.block(|g| g.enter(w, *arm));
                self.emit(docvec![a, "if ", test, " ", block(a, then)]);
                self.restore_go_types(saved);
                self.node(w, *otherwise, fall);
            }
            Node::Leaf { arm, binds } => {
                let saved = self.bind_arm(w, *arm, binds);
                self.enter(w, *arm);
                self.restore_go_types(saved);
            }
            Node::Fail => self.fail(&w.out_mode),
        }
    }

    pub(super) fn restore_go_types(
        &mut self,
        saved: Vec<(
            String,
            Option<GoType>,
            Option<super::local_fun::LocalFunc<'a>>,
        )>,
    ) {
        for (name, prev, prev_fn) in saved.into_iter().rev() {
            match prev {
                Some(gt) => {
                    self.go_types.insert(name.clone(), gt);
                }
                None => {
                    self.go_types.remove(&name);
                }
            }
            match prev_fn {
                Some(lf) => {
                    self.local_funcs.insert(name, lf);
                }
                None => {
                    self.local_funcs.remove(&name);
                }
            }
        }
    }

    /// The condition that one of `tests` holds of the value at `place`.
    pub(super) fn any(
        &mut self,
        w: &mut Walk<'_, 'a>,
        place: Place,
        tests: &[Test],
    ) -> Document<'a> {
        let a = self.a;
        let mut any = Vec::with_capacity(tests.len());
        for t in tests {
            any.push(self.condition(w, place, t));
        }
        if any.len() == 1 {
            any[0]
        } else {
            docvec![a, "(", a.join(any, a.text(" || ")), ")"]
        }
    }

    /// The body of `arm`, or a jump to it.
    fn enter(&mut self, w: &mut Walk<'_, 'a>, arm: usize) {
        match w.labels[arm] {
            Some(label) => self.emit(docvec![self.a, "goto ", label]),
            None => self.arm_body_in(w, &w.arms[arm].body),
        }
    }

    /// Binds the names of `arm` to their places: declared where its body
    /// is, assigned when it is gone to. Returns previous `go_types` entries
    /// for non-shared bindings so the caller can restore them on exit.
    pub(super) fn bind_arm(
        &mut self,
        w: &mut Walk<'_, 'a>,
        arm: usize,
        binds: &[(&str, Place)],
    ) -> Vec<(
        String,
        Option<GoType>,
        Option<super::local_fun::LocalFunc<'a>>,
    )> {
        let a = self.a;
        let mut saved = Vec::new();
        for (name, place) in binds {
            let path = self.place(w, *place);
            let place_ty = self.place_type(w, *place);
            let local = a.alloc_str(&names::local(name));
            if w.labels[arm].is_some() {
                let target_ty = w.shared_types.get(*name).and_then(Option::as_ref);
                let value = self.coerce(
                    Typed {
                        code: path.into(),
                        ty: place_ty,
                    },
                    target_ty,
                );
                self.emit(docvec![a, local, " = ", value]);
                continue;
            }
            let prev = self.go_types.get(*name).cloned();
            let prev_fn = self.local_funcs.get(*name).cloned();
            let (bound_doc, bound_ty) = if place_ty.is_none() {
                let arm_ref = &w.arms[arm];
                let in_tail = matches!(w.out_mode, ArmOut::Return);
                self.unbox_pattern_binder(name, path, &arm_ref.binder_types, |g| {
                    g.expr_uses_as_typed_list_in(
                        name,
                        &arm_ref.body,
                        arm_ref.guard.as_ref(),
                        in_tail,
                    )
                })
            } else {
                (path, place_ty)
            };
            self.bind_typed(name, bound_doc.into(), bound_ty);
            saved.push(((*name).to_owned(), prev, prev_fn));
        }
        saved
    }
}

/// Whether the tests end, when nothing matches, in the failure itself.
fn ends_in_failure(graph: &Graph) -> bool {
    let mut id = graph.root;
    loop {
        match &graph.nodes[id] {
            Node::Switch { default, .. } => id = *default,
            Node::Guard { otherwise, .. } => id = *otherwise,
            Node::Leaf { .. } => return false,
            Node::Fail => return true,
        }
    }
}
