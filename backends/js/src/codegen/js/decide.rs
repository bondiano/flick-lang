//! The arms of a `match` through its decision graph
//! ([`flick_backend_support::decision`]): each test of the scrutinee is made
//! once for all the arms that need it, an `if` that ends in an arm's body
//! or falls to the default after it (see `Graph::elided`), so the next
//! test is what runs when it does not hold. A match where the graph would
//! write an arm more than once is tried arm by arm instead: the go target
//! goes to such a body, which here would need a labeled block around the
//! tests, code the browser compiler's size does not have room for. In
//! release the match is exhaustive: the last test before a failure is not
//! made.

#[cfg(feature = "release-opt")]
use flick_pretty::docvec;
#[cfg(feature = "release-opt")]
use std::borrow::Cow;

use super::doc::Js;
#[cfg(feature = "release-opt")]
use super::doc::{After, Before, MULTILINE, Stmt, block, stmt_flags, text_flags};
use super::pattern::{MatchOut, Test as Tested};
use super::{Gen, names};
#[cfg(feature = "release-opt")]
use crate::ir::Lit;
use crate::ir::{Arm, Expr, Pat};
use flick_backend_support::decision::{self, Graph, Node, NodeId, Place, Step, Test};
#[cfg(feature = "release-opt")]
use flick_ir::Rep;

/// The most arms of a match written through its graph.
const ARMS: usize = 16;

/// What the emitter knows of the graph it writes.
struct Walk<'g> {
    graph: &'g Graph<'g>,
    arms: &'g [Arm],
    /// The JS of each place, once written.
    places: Vec<Option<String>>,
    /// How each matched arm delivers its body.
    result: MatchOut<'g>,
}

impl<'d> Gen<'_, 'd> {
    /// The arms of a `match` on `subject` as their decision graph; `false`
    /// when there is none, or it writes an arm more than once, and the
    /// arms are tried one by one.
    pub(super) fn decide(&mut self, subject: &str, arms: &[Arm], result: MatchOut<'_>) -> bool {
        // A match of many arms tries them in turn: the backend runs as a
        // component with a fixed fuel budget, which a graph of the derived
        // methods of a large enum spends for no gain. So does one of a walked
        // list, whose items and rest are read past its offset (see `view`).
        if arms.len() > ARMS || self.views.contains_key(subject) {
            return false;
        }
        let Some(graph) = decision::build(arms) else {
            return false;
        };
        if graph.reached(arms.len()).iter().any(|&n| n > 1) {
            return false;
        }
        let mut w = Walk {
            graph: &graph,
            arms,
            places: vec![None; graph.places.len()],
            result,
        };
        w.places[0] = Some(subject.to_owned());
        self.node(&mut w, graph.root, None, true);
        true
    }

    /// The body of an arm: its value in the variable of the `match`,
    /// discarded, or in tail position.
    pub(super) fn arm_body(&mut self, body: &Expr, result: MatchOut<'_>, end: bool) {
        match result {
            MatchOut::Assign(r, label) => {
                let v = self.expr(body);
                self.buf.push(self.assign(r, v));
                if !end {
                    self.buf.push(self.line(&format!("break {label};")));
                }
            }
            MatchOut::Discard(label) => {
                self.discard(body);
                if !end {
                    self.buf.push(self.line(&format!("break {label};")));
                }
            }
            MatchOut::Return => self.tail_expr(body),
        }
    }

    /// The code of node `id`; nothing where it is the node `fall`, which
    /// the code reaches when it leaves the block (see `Graph::elided`).
    /// `end`, nothing of the `match` block follows the code.
    fn node(&mut self, w: &mut Walk<'_>, id: NodeId, fall: Option<NodeId>, end: bool) {
        if w.graph.elided(id, fall) {
            return;
        }
        let graph = w.graph;
        match &graph.nodes[id] {
            Node::Switch {
                place,
                cases,
                default,
            } => {
                // exhaustive: what reaches a failure passes the last test
                let (cases, default) = match cases.split_last() {
                    Some(((_, last), rest))
                        if self.optimize_body() && matches!(graph.nodes[*default], Node::Fail) =>
                    {
                        (rest, *last)
                    }
                    _ => (&cases[..], *default),
                };
                #[cfg(feature = "release-opt")]
                if self.try_literal_switch(w, *place, cases, default, fall, end)
                    || self.try_tag_switch(w, *place, cases, default, fall, end)
                {
                    return;
                }
                // the last case is at the end when no default follows it
                let last = cases.len().wrapping_sub(1);
                let failing = matches!(graph.nodes[default], Node::Fail);
                for (i, (tests, next)) in cases.iter().enumerate() {
                    let (more, next) = graph.chain(*next, default);
                    let mut all = vec![(*place, &tests[..])];
                    all.extend(more);
                    let among = all.len() > 1;
                    let mut conds = Vec::with_capacity(all.len());
                    for (place, tests) in all {
                        let subject = self.place(w, place);
                        conds.push(self.any(&subject, tests, among));
                    }
                    let cond = self.chain(&conds, " && ");
                    let at_end = end && failing && i == last;
                    let (stmts, ()) = self.block(|g| g.node(w, next, Some(default), at_end));
                    let stmt = self.if_then(cond, &stmts);
                    self.buf.push(stmt);
                }
                self.node(w, default, fall, end);
            }
            Node::Guard {
                arm,
                binds,
                otherwise,
            } => {
                self.bind_arm(w, binds);
                let guard = w.arms[*arm].guard.as_ref().expect("a guarded arm");
                let c = self.expr(guard);
                let at_end = end && matches!(graph.nodes[*otherwise], Node::Fail);
                let body = &w.arms[*arm].body;
                let (then, ()) = self.block(|g| g.arm_body(body, w.result, at_end));
                let stmt = self.if_then(c, &then);
                self.buf.push(stmt);
                self.node(w, *otherwise, fall, end);
            }
            Node::Leaf { arm, binds } => {
                let body = &w.arms[*arm].body;
                #[cfg(feature = "release-opt")]
                if self.optimize_body() {
                    let body = self.inline_arm_fields(w, binds, body);
                    self.arm_body(&body, w.result, end);
                    return;
                }
                self.bind_arm(w, binds);
                self.arm_body(body, w.result, end);
            }
            Node::Fail => {}
        }
    }

    /// Release: emits a JS `switch (subject)` when a decision switch dispatches
    /// at least four string or integer literal tests whose targets are leaves.
    #[cfg(feature = "release-opt")]
    fn try_literal_switch(
        &mut self,
        w: &mut Walk<'_>,
        place: Place,
        cases: &[(Vec<Test>, NodeId)],
        default: NodeId,
        fall: Option<NodeId>,
        end: bool,
    ) -> bool {
        if !self.optimize_body() {
            return false;
        }
        let total: usize = cases.iter().map(|(ts, _)| ts.len()).sum();
        if total < 4 {
            return false;
        }
        let is_switch_lit = |t: &Test| {
            matches!(
                t,
                Test::Lit(
                    Lit::String(_)
                        | Lit::Int(_)
                        | Lit::Int8(_)
                        | Lit::Int16(_)
                        | Lit::UInt8(_)
                        | Lit::UInt16(_)
                        | Lit::UInt32(_)
                )
            )
        };
        if !cases.iter().all(|(ts, next)| {
            !ts.is_empty()
                && ts.iter().all(is_switch_lit)
                && matches!(w.graph.nodes[*next], Node::Leaf { .. })
        }) {
            return false;
        }
        let subject = self.place(w, place);
        let a = self.a;
        let mut body_docs = Vec::new();
        let mut flags = text_flags(&subject) | MULTILINE;
        self.switch_depth += 1;
        for (tests, next) in cases {
            for test in tests {
                let Test::Lit(lit) = test else {
                    unreachable!("checked above");
                };
                let lit_js = self.literal(lit);
                body_docs.push(docvec![
                    a,
                    "case ",
                    lit_js.at(a, Before::Delimiter, After::Delimiter),
                    ":"
                ]);
            }
            let (stmts, ()) = self.block(|g| g.node(w, *next, Some(default), false));
            flags |= stmt_flags(&stmts);
            let last_case = body_docs.pop().expect("non-empty tests");
            body_docs.push(docvec![a, last_case, " ", block(a, &stmts)]);
        }
        self.switch_depth -= 1;
        let inner = a.concat(body_docs.into_iter().map(|d| docvec![a, a.line(), d]));
        let doc = docvec![
            a,
            "switch (",
            a.alloc_str(&subject),
            ") {",
            inner.nest(a, 2),
            a.line(),
            "}"
        ];
        self.buf.push(Stmt::new(doc, flags));
        self.node(w, default, fall, end);
        true
    }

    /// Release: emits a JS `switch (subject._tag)` when a decision switch
    /// dispatches at least four tagged ADT constructors.
    #[cfg(feature = "release-opt")]
    fn try_tag_switch(
        &mut self,
        w: &mut Walk<'_>,
        place: Place,
        cases: &[(Vec<Test>, NodeId)],
        default: NodeId,
        fall: Option<NodeId>,
        end: bool,
    ) -> bool {
        if !self.optimize_body() {
            return false;
        }
        let total: usize = cases.iter().map(|(ts, _)| ts.len()).sum();
        if total < 4 {
            return false;
        }
        if !cases.iter().all(|(ts, _)| {
            !ts.is_empty()
                && ts
                    .iter()
                    .all(|t| matches!(t, Test::Tag(c) if c.rep == Rep::Tagged))
        }) {
            return false;
        }
        let subject = self.place(w, place);
        if self.is_unboxed_option(&subject) {
            return false;
        }
        let a = self.a;
        let mut body_docs = Vec::new();
        let mut flags = text_flags(&subject) | MULTILINE;
        self.switch_depth += 1;
        for (tests, next) in cases {
            for test in tests {
                let Test::Tag(c) = test else {
                    unreachable!("checked above");
                };
                let (tag, _) = self.shape(c, 0);
                let tag_lit = names::string(&tag);
                body_docs.push(docvec![a, "case ", a.alloc_str(&tag_lit), ":"]);
            }
            let (mut stmts, ()) = self.block(|g| g.node(w, *next, Some(default), false));
            if !matches!(w.graph.nodes[*next], Node::Leaf { .. }) {
                stmts.push(self.line("break;"));
            }
            flags |= stmt_flags(&stmts);
            let last_case = body_docs.pop().expect("non-empty tests");
            body_docs.push(docvec![a, last_case, " ", block(a, &stmts)]);
        }
        self.switch_depth -= 1;
        let inner = a.concat(body_docs.into_iter().map(|d| docvec![a, a.line(), d]));
        let doc = docvec![
            a,
            "switch (",
            a.alloc_str(&subject),
            "._tag) {",
            inner.nest(a, 2),
            a.line(),
            "}"
        ];
        self.buf.push(Stmt::new(doc, flags));
        self.node(w, default, fall, end);
        true
    }

    /// The condition that one of `tests` holds of `subject`, as the test
    /// of a pattern makes it: in parentheses when `among` others.
    fn any(&mut self, subject: &str, tests: &[Test], among: bool) -> Js<'d> {
        let mut t = Tested::new();
        for test in tests {
            let pat = match *test {
                Test::Tag(c) | Test::Class(c) | Test::Enum(c) => Pat::Con(c.clone(), Vec::new()),
                Test::Lit(lit) => Pat::Lit(lit.clone()),
                Test::Len { n, rest } => {
                    Pat::List(vec![Pat::Wild; n], rest.then(|| Box::new(Pat::Wild)))
                }
            };
            let mut one = Tested::new();
            self.test(&pat, subject, &mut one);
            t.conds.push(self.chain(&one.conds, " && "));
        }
        if t.conds.len() == 1 || !among {
            return self.chain(&t.conds, " || ");
        }
        self.chain_in_parens(&t.conds, " || ")
    }

    /// Inline a single eager read from an immutable constructor payload. Other
    /// places can read mutable records or allocate a list slice at match time.
    #[cfg(feature = "release-opt")]
    fn inline_arm_fields<'e>(
        &mut self,
        w: &mut Walk<'_>,
        binds: &[(&str, Place)],
        body: &'e Expr,
    ) -> Cow<'e, Expr> {
        let mut result = Cow::Borrowed(body);
        for &(name, place) in binds {
            let path = self.place(w, place);
            if let Some((0, Step::Field(_, _))) = w.graph.places[place]
                && let Some((root, field)) = path.split_once('.')
                && Some(root) == w.places[0].as_deref()
                && names::is_property(root)
                && names::is_property(field)
                && !self.vars.contains(root)
                && body.uses(name) == 1
                && replace_field_read(result.to_mut(), name, root, field)
            {
                continue;
            }
            let stmt = self.constant(&names::ident(name), self.leaf(&path));
            self.buf.push(stmt);
        }
        result
    }

    /// Binds the names of an arm to their places.
    fn bind_arm(&mut self, w: &mut Walk<'_>, binds: &[(&str, Place)]) {
        for (name, place) in binds {
            let path = self.place(w, *place);
            let stmt = self.constant(&names::ident(name), self.leaf(&path));
            self.buf.push(stmt);
        }
    }

    /// The JS of the value at `place`.
    fn place(&mut self, w: &mut Walk<'_>, place: Place) -> String {
        if let Some(js) = &w.places[place] {
            return js.clone();
        }
        let (from, step) = w.graph.places[place].expect("a part of the scrutinee");
        let mut js = self.place(w, from);
        let (open, part, close) = match step {
            Step::Field(c, 0)
                if self.is_unboxed_option(&js)
                    && names::native(self.options.lang, c) == Some(names::Native::Some) =>
            {
                w.places[place] = Some(js.clone());
                return js;
            }
            Step::Field(c, i) => (".", self.shape(c, i + 1).1.swap_remove(i), ""),
            Step::Item(i) => ("[", i.to_string(), "]"),
            Step::Rest(n) => (".slice(", n.to_string(), ")"),
            Step::Label(label) if names::is_property(label) => (".", label.to_owned(), ""),
            Step::Label(label) => ("[", names::string(label), "]"),
        };
        js.push_str(open);
        js.push_str(&part);
        js.push_str(close);
        w.places[place] = Some(js.clone());
        js
    }
}

/// Only substitute ordinary eager operands. In particular, keep the local
/// for a callee (a JS member call would acquire a receiver), a capture, or
/// a name carried in dictionary or ownership metadata.
#[cfg(feature = "release-opt")]
fn replace_field_read(e: &mut Expr, name: &str, root: &str, field: &str) -> bool {
    use flick_ir::ExprKind;
    match &mut e.kind {
        ExprKind::Local(n) if n == name => {
            let base = Expr::new(ExprKind::Local(root.to_owned()), e.span);
            e.kind = ExprKind::Field(Box::new(base), field.into());
            true
        }
        ExprKind::App { func, arg, .. } => {
            // Search earlier arguments of a curried call as well.
            (matches!(func.kind, ExprKind::App { .. })
                && replace_field_read(func, name, root, field))
                || replace_field_read(arg, name, root, field)
        }
        ExprKind::Binary(..)
        | ExprKind::List(_)
        | ExprKind::Tuple(_)
        | ExprKind::Record(_)
        | ExprKind::Field(..)
        | ExprKind::Neg(..)
        | ExprKind::Not(_)
        | ExprKind::If(..) => {
            let mut found = false;
            e.each_child_mut(&mut |child| {
                found = found || replace_field_read(child, name, root, field);
            });
            found
        }
        _ => false,
    }
}
