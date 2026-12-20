//! Pattern matching: each pattern becomes a test of the subject and the
//! bindings it makes. Arms are tried top to bottom; a guard that fails goes
//! on to the next arm.

use flick_pretty::docvec;

use super::doc::{
    After, Before, Head, Js, MULTILINE, Stmt, YIELD_TEXT, YIELDS, block, block_js, call,
    stmt_flags, text_flags,
};
use super::{Gen, names};
use crate::ir::{Arm, Expr, Lit, Pat};
use flick_ir::{Constructor, JsClass, Rep};

pub(super) struct Test<'d> {
    pub(super) conds: Vec<Js<'d>>,
    binds: Vec<(String, String)>,
    /// Names an or-pattern assigns inside its test, declared before it.
    lets: Vec<String>,
}

impl Test<'_> {
    pub(super) fn new() -> Self {
        Test {
            conds: Vec::new(),
            binds: Vec::new(),
            lets: Vec::new(),
        }
    }
}

/// How a JS `match` arm delivers its body.
#[derive(Clone, Copy)]
pub(super) enum MatchOut<'m> {
    Return,
    Assign(&'m str, &'m str),
    Discard(&'m str),
}

impl<'d> Gen<'_, 'd> {
    /// A condition written out in full.
    pub(super) fn cond(&self, text: &str) -> Js<'d> {
        let flags = text_flags(text);
        Js::code(self.a.text(self.a.alloc_str(text)), Head::Other, &[]).with(flags)
    }

    /// `items` joined by the operator `op`; a lone item as it is, for its
    /// place to decide on its parentheses.
    pub(super) fn chain(&self, items: &[Js<'d>], op: &'d str) -> Js<'d> {
        if let [only] = items {
            return *only;
        }
        let a = self.a;
        let doc = a.join(
            items.iter().map(|j| j.at(a, Before::Other, After::Other)),
            a.text(op),
        );
        Js::code(doc, Head::Other, items)
    }

    pub(super) fn test(&mut self, pat: &Pat, subject: &str, t: &mut Test<'d>) {
        let a = self.a;
        match pat {
            Pat::Wild | Pat::Lit(Lit::Unit) => {}
            Pat::Bind(name) => t.binds.push((names::ident(name), subject.to_owned())),
            Pat::Lit(lit) => {
                let lit = self.literal(lit);
                let doc = docvec![
                    a,
                    a.alloc_str(subject),
                    " === ",
                    lit.at(a, Before::Other, After::Other)
                ];
                let flags = text_flags(subject);
                t.conds.push(Js::code(doc, Head::Other, &[lit]).with(flags));
            }
            Pat::Tuple(items) => {
                for (i, item) in items.iter().enumerate() {
                    self.test(item, &format!("{subject}[{i}]"), t);
                }
            }
            Pat::List(items, rest) => self.test_list(items, rest.as_deref(), subject, t),
            Pat::Record(fields) => {
                for (label, p) in fields {
                    let path = if names::is_property(label) {
                        format!("{subject}.{label}")
                    } else {
                        format!("{subject}[{}]", names::string(label))
                    };
                    self.test(p, &path, t);
                }
            }
            Pat::Con(c, args) if c.rep != Rep::Tagged => {
                if let Rep::Typeof(class) = c.rep {
                    t.conds.push(self.cond(&match class {
                        JsClass::Array => format!("Array.isArray({subject})"),
                        class => format!("typeof {subject} === {}", names::string(class.name())),
                    }));
                }
                if let Rep::Literal(l) = &c.rep {
                    t.conds
                        .push(self.cond(&format!("{subject} === {}", names::enum_literal(l))));
                }
                for arg in args {
                    self.test(arg, subject, t);
                }
            }
            Pat::Con(c, args) if self.is_unboxed_option(subject) => {
                match names::native(self.options.lang, c) {
                    Some(names::Native::None) => {
                        t.conds.push(self.cond(&format!("{subject} === null")));
                    }
                    Some(names::Native::Some) => {
                        t.conds.push(self.cond(&format!("{subject} !== null")));
                        if let [arg] = args.as_slice() {
                            self.test(arg, subject, t);
                        }
                    }
                    _ => {
                        let (tag, fields) = self.shape(c, args.len());
                        t.conds.push(
                            self.cond(&format!("{subject}._tag === {}", names::string(&tag))),
                        );
                        for (arg, field) in args.iter().zip(fields) {
                            self.test(arg, &format!("{subject}.{field}"), t);
                        }
                    }
                }
            }
            Pat::Con(c, args) => {
                let (tag, fields) = self.shape(c, args.len());
                t.conds
                    .push(self.cond(&format!("{subject}._tag === {}", names::string(&tag))));
                for (arg, field) in args.iter().zip(fields) {
                    self.test(arg, &format!("{subject}.{field}"), t);
                }
            }
            Pat::Or(alternatives) => self.alternatives(alternatives, subject, t),
            Pat::As(inner, name) => {
                self.test(inner, subject, t);
                t.binds.push((names::ident(name), subject.to_owned()));
            }
        }
    }

    fn test_list(&mut self, items: &[Pat], rest: Option<&Pat>, subject: &str, t: &mut Test<'d>) {
        // a walked list starts at its offset (see `view`)
        let view = self.views.get(subject).cloned();
        let at = |n: usize| match &view {
            Some((offset, _)) if n == 0 => offset.clone(),
            Some((offset, _)) => format!("{offset} + {n}"),
            None => n.to_string(),
        };
        let op = if rest.is_some() { ">=" } else { "===" };
        t.conds
            .push(self.cond(&format!("{subject}.length {op} {}", at(items.len()))));
        for (i, item) in items.iter().enumerate() {
            self.test(item, &format!("{subject}[{}]", at(i)), t);
        }
        match (rest, &view) {
            // a jump moves the offset there instead
            (Some(Pat::Bind(r)), Some((_, pos))) => {
                self.rests.insert(r.clone(), (*pos, at(items.len())));
            }
            (Some(rest), _) => {
                self.test(rest, &format!("{subject}.slice({})", at(items.len())), t);
            }
            (None, _) => {}
        }
    }

    /// `items` joined by `op`, in parentheses.
    pub(super) fn chain_in_parens(&self, items: &[Js<'d>], op: &'d str) -> Js<'d> {
        let either = self.chain(items, op);
        let doc = either.at(self.a, Before::Delimiter, After::Delimiter);
        Js::code(doc, Head::Other, &[either]).in_parens()
    }

    /// The test of an or-pattern: one of the `alternatives` matches, and
    /// assigns the names it binds.
    fn alternatives(&mut self, alternatives: &[Pat], subject: &str, t: &mut Test<'d>) {
        let mut tests = Vec::new();
        for alt in alternatives {
            let mut inner = Test::new();
            self.test(alt, subject, &mut inner);
            let mut parts = inner.conds;
            if !inner.binds.is_empty() {
                let assigns: Vec<String> = inner
                    .binds
                    .iter()
                    .map(|(n, p)| format!("{n} = {p}"))
                    .collect();
                parts.push(self.cond(&format!("({}, true)", assigns.join(", "))));
            }
            for (name, _) in &inner.binds {
                if !t.lets.contains(name) {
                    t.lets.push(name.clone());
                }
            }
            t.lets.extend(inner.lets);
            tests.push(if parts.is_empty() {
                self.leaf("true")
            } else {
                self.chain(&parts, " && ")
            });
        }
        let alternatives = self.chain_in_parens(&tests, " || ");
        t.conds.push(alternatives);
    }

    /// The `_tag` of a constructor and the fields its arguments are in.
    pub(super) fn shape(&self, c: &Constructor, arity: usize) -> (String, Vec<String>) {
        match names::native(self.options.lang, c) {
            Some(names::Native::Some) => ("Some".into(), vec!["value".into()]),
            Some(names::Native::None) => ("None".into(), Vec::new()),
            Some(names::Native::Ok) => ("Success".into(), vec!["success".into()]),
            Some(names::Native::Err) => ("Failure".into(), vec!["failure".into()]),
            None => {
                let package = self.options.package(&c.module);
                let fields = (0..arity)
                    .map(|i| {
                        if i < c.arity {
                            format!("_{i}")
                        } else {
                            format!("${}", i - c.arity)
                        }
                    })
                    .collect();
                (names::tag(c, package), fields)
            }
        }
    }

    /// Binds the names of an irrefutable pattern.
    pub(super) fn destructure(&mut self, pat: &Pat, subject: &str) {
        let mut t = Test::new();
        self.test(pat, subject, &mut t);
        if !t.lets.is_empty() {
            self.buf.push(self.declare(&t.lets.join(", ")));
            let conds = self.chain(&t.conds, " && ");
            self.buf.push(self.expr_stmt(conds));
        }
        for (name, path) in t.binds {
            self.buf.push(self.constant(&name, self.leaf(&path)));
        }
    }

    /// `if (c) { body }`.
    pub(super) fn if_then(&self, c: Js<'d>, body: &[Stmt<'d>]) -> Stmt<'d> {
        let a = self.a;
        let doc = docvec![
            a,
            "if (",
            c.at(a, Before::Delimiter, After::Delimiter),
            ") ",
            block(a, body)
        ];
        Stmt::new(doc, c.flags | stmt_flags(body) | MULTILINE)
    }

    /// `head { body }`, a statement of the lines of `body`.
    pub(super) fn braced(&self, head: String, body: &[Stmt<'d>]) -> Stmt<'d> {
        let flags = text_flags(&head) | stmt_flags(body) | MULTILINE;
        Stmt::new(docvec![self.a, head, block(self.a, body)], flags)
    }

    /// The arms of a `match` on `subject`: with `result`, the value goes
    /// there; otherwise each arm is in tail position. Through the decision
    /// graph of the arms, or when it has none tried one by one.
    pub(super) fn arms(&mut self, subject: &str, arms: &[Arm], result: Option<&str>) {
        let label = result.map(|_| format!("$m{}", self.temps + 1));
        if label.is_some() {
            self.temps += 1;
        }
        let out_mode = match (result, label.as_deref()) {
            (Some(r), Some(l)) => MatchOut::Assign(r, l),
            _ => MatchOut::Return,
        };
        self.arms_mode(subject, arms, out_mode, label.as_deref());
    }

    /// The arms of a `match` on `subject` in discard/statement position.
    pub(super) fn arms_discard(&mut self, subject: &str, arms: &[Arm]) {
        self.temps += 1;
        let label = format!("$m{}", self.temps);
        let out_mode = MatchOut::Discard(&label);
        self.arms_mode(subject, arms, out_mode, Some(&label));
    }

    fn arms_mode(
        &mut self,
        subject: &str,
        arms: &[Arm],
        out_mode: MatchOut<'_>,
        label: Option<&str>,
    ) {
        let (mut out, decided) = self.block(|g| g.decide(subject, arms, out_mode));
        if !decided {
            let release = self.options.release;
            for (i, arm) in arms.iter().enumerate() {
                // the match is exhaustive: its last arm without a guard needs no test
                let end = i + 1 == arms.len();
                let last = release && end;
                let (stmts, ()) = self.block(|g| {
                    g.arm(
                        subject,
                        &arm.pat,
                        arm.guard.as_ref(),
                        &arm.body,
                        last,
                        |g, body| {
                            g.arm_body(body, out_mode, end);
                        },
                    );
                });
                out.extend(stmts);
            }
        }
        match label {
            Some(label) => self.buf.push(self.braced(format!("{label}: "), &out)),
            None => self.buf.extend(out),
        }
    }

    /// A selector for `try … with`. Pure guards choose a deferred body at once;
    /// guards that yield choose it outside the caught body, preserving the
    /// original cause through the runtime's `unhandled` continuation.
    pub(super) fn handlers(&mut self, subject: &str, arms: &[Arm]) -> Js<'d> {
        let a = self.a;
        let saved = (self.generator, self.tail.take());
        self.generator = true;
        self.fn_depth += 1;
        let (stmts, ()) = self.block(|g| {
            for arm in arms {
                g.arm(
                    subject,
                    &arm.pat,
                    arm.guard.as_ref(),
                    &arm.body,
                    false,
                    |g, body| {
                        let handler = g.gen_block(body);
                        g.buf.push(Stmt::ret(g.a, None, handler));
                    },
                );
            }
            let undefined = g.leaf("undefined");
            g.buf.push(Stmt::ret(g.a, None, undefined));
        });
        self.fn_depth -= 1;
        (self.generator, self.tail) = saved;
        if stmt_flags(&stmts) & YIELDS == 0 {
            return self.lambda_of(subject, block_js(a, &stmts));
        }
        let unhandled = self.temp();
        let selected = self.temp();
        let generator = self.generator_function("", &stmts);
        let selection = if self.kernel {
            call(a, generator.in_parens(), &[])
        } else {
            let effect_gen = self.effect("gen");
            call(a, effect_gen, &[generator])
        };
        let run = if self.kernel { "yield " } else { "yield* " };
        let selection = Js::code(
            docvec![a, run, selection.at(a, Before::Other, After::Delimiter)],
            Head::Ident,
            &[selection],
        )
        .with(YIELDS | YIELD_TEXT)
        .in_parens();
        let handler = self.leaf(&selected);
        let handler = if self.kernel {
            call(a, handler, &[])
        } else {
            handler
        };
        let missing = call(a, self.leaf(&unhandled), &[]);
        let continuation = Js::code(
            docvec![
                a,
                a.alloc_str(&selected),
                " === undefined ? ",
                missing.at(a, Before::Other, After::Other),
                " : ",
                handler.at(a, Before::Other, After::Delimiter)
            ],
            Head::Ident,
            &[missing, handler],
        );
        let continuation = if self.kernel {
            continuation
        } else {
            Js::code(
                docvec![a, "yield* (", continuation.doc, ")"],
                Head::Ident,
                &[continuation],
            )
            .with(YIELDS | YIELD_TEXT)
            .in_parens()
        };
        let stmts = [
            self.constant(&selected, selection),
            Stmt::ret(a, None, continuation),
        ];
        let deferred = self.generator_function("", &stmts);
        let deferred = if self.kernel {
            deferred
        } else {
            let effect_gen = self.effect("gen");
            call(a, effect_gen, &[deferred])
        };
        self.lambda_of(&format!("{subject}, {unhandled}"), deferred)
    }

    /// An arm on `subject`; `exhaustive`, it matches whatever reaches it.
    /// Runs `body` on `value` when `pat` matches `subject` and `guard`
    /// holds, with the names the pattern binds.
    pub(super) fn arm(
        &mut self,
        subject: &str,
        pat: &Pat,
        guard: Option<&Expr>,
        value: &Expr,
        exhaustive: bool,
        body: impl FnOnce(&mut Self, &Expr),
    ) {
        let mut t = Test::new();
        self.test(pat, subject, &mut t);
        if exhaustive && guard.is_none() && t.lets.is_empty() {
            t.conds.clear();
        }
        let (inner, ()) = self.block(|g| {
            for (name, path) in &t.binds {
                let c = g.constant(name, g.leaf(path));
                g.buf.push(c);
            }
            match guard {
                Some(guard) => {
                    let c = g.expr(guard);
                    let (b, ()) = g.block(|g| body(g, value));
                    let stmt = g.if_then(c, &b);
                    g.buf.push(stmt);
                }
                None => body(g, value),
            }
        });
        let mut block = Vec::new();
        if t.conds.is_empty() {
            block.extend(inner);
        } else {
            let conds = self.chain(&t.conds, " && ");
            block.push(self.if_then(conds, &inner));
        }
        // names are unique in a definition: only the or-pattern's need a block
        if t.lets.is_empty() {
            self.buf.extend(block);
        } else {
            block.insert(0, self.declare(&t.lets.join(", ")));
            self.buf.push(self.braced(String::new(), &block));
        }
    }
}
