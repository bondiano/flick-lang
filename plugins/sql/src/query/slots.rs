//! Placeholders shared by a query and its subqueries. Assign slots while
//! checking expressions, then share captures with the same encoder.

use flick_plugin::Span;

use super::{At, Capture, CaptureRole, Cx, Form, Literal, Param, Sql, Val};

impl Cx<'_> {
    pub(super) fn proxy(&mut self) -> usize {
        self.proxies += 1;
        self.proxies - 1
    }

    /// The named parameter `name`, added at its first use.
    pub fn param(&mut self, name: &str, span: Span) -> usize {
        if let Some(i) = self.params.iter().position(|p| p.name == name) {
            return i;
        }
        let proxy = self.proxy();
        self.params.push(Param {
            list: false,
            name: name.to_owned(),
            span,
            slot: self.slots.len(),
            nullable: false,
            form: None,
            proxy,
        });
        self.slots.push(At::Param(self.params.len() - 1));
        self.params.len() - 1
    }

    /// A capture of the expression at `inner`, `$` and it at `span`.
    pub fn capture(&mut self, text: String, span: Span, inner: Span) -> usize {
        let proxy = self.proxy();
        self.captures.push(Capture {
            role: CaptureRole::Value,
            guard: None,
            text,
            span,
            inner,
            slot: self.slots.len(),
            form: None,
            proxy,
        });
        self.slots.push(At::Capture(self.captures.len() - 1));
        self.captures.len() - 1
    }

    /// A disjoint `$(e)` splice (`Sql.Expr` or plain value) with a proxy and fallback slot.
    pub fn splice_expr_capture(&mut self, text: String, span: Span, inner: Span) -> usize {
        let proxy = self.proxy();
        let slot = self.slots.len();
        self.captures.push(Capture {
            role: CaptureRole::SpliceExpr,
            guard: None,
            text,
            span,
            inner,
            slot,
            form: None,
            proxy,
        });
        self.slots.push(At::Capture(self.captures.len() - 1));
        self.captures.len() - 1
    }

    /// A use of the guard reads the already evaluated capture. Give it a
    /// slot of its own until the column has chosen its encoder.
    pub(super) fn reference(&mut self, span: Span, inner: Span) -> usize {
        let text = self.block.text_of(span).to_owned();
        let guard = self
            .guards
            .iter()
            .rev()
            .copied()
            .find(|&k| self.captures[k].text == text);
        let k = self.capture(text, span, inner);
        self.captures[k].guard = guard;
        k
    }

    /// A template of the program used as a subquery: its type says no kind
    /// or cast, so it has no proxy.
    pub fn template(&mut self, text: String, span: Span, inner: Span) -> usize {
        self.captures.push(Capture {
            role: CaptureRole::Template,
            guard: None,
            text,
            span,
            inner,
            slot: self.slots.len(),
            form: None,
            proxy: usize::MAX,
        });
        self.slots.push(At::Capture(self.captures.len() - 1));
        self.captures.len() - 1
    }

    /// A non-slot capture evaluated once before the query: a `Sql.Scope`,
    /// `Sql.Order`, or `Bool` guard of `where_when`.
    pub fn special_capture(
        &mut self,
        role: CaptureRole,
        text: String,
        span: Span,
        inner: Span,
    ) -> usize {
        self.captures.push(Capture {
            role,
            guard: None,
            text,
            span,
            inner,
            slot: usize::MAX,
            form: None,
            proxy: usize::MAX,
        });
        self.captures.len() - 1
    }

    /// A column-typed wrapper capture (`where_filter`, `set_some`, `set_patch`)
    /// whose unwrapped inner value is bound into a dedicated placeholder slot.
    pub fn typed_capture(
        &mut self,
        role: CaptureRole,
        text: String,
        span: Span,
        inner: Span,
        form: Form,
    ) -> usize {
        let slot = self.slots.len();
        self.captures.push(Capture {
            role,
            guard: None,
            text,
            span,
            inner,
            slot,
            form: Some(form),
            proxy: usize::MAX,
        });
        self.slots.push(At::Capture(self.captures.len() - 1));
        self.captures.len() - 1
    }

    /// A literal at `at`, passed beside the text.
    pub fn literal(&mut self, at: Span) -> usize {
        let proxy = self.proxy();
        self.literals.push(Literal {
            at,
            slot: self.slots.len(),
            proxy,
        });
        self.slots.push(At::Literal(self.literals.len() - 1));
        self.literals.len() - 1
    }

    /// A placeholder compared with a column passes through its codec.
    pub fn adopt(&mut self, a: &Val, b: &Val) {
        for (p, other) in [(a, b), (b, a)] {
            let Some(form) = &other.form else {
                continue;
            };
            match p.at {
                Some(At::Param(i)) if self.params[i].form.is_none() => {
                    self.params[i].form = Some(form.clone());
                }
                Some(At::Capture(i)) if self.captures[i].form.is_none() => {
                    self.captures[i].form = Some(form.clone());
                }
                _ => {}
            }
        }
    }

    /// Reuse a simple captured name only after the comparison has chosen
    /// its encoder. Arbitrary expressions can perform effects and two
    /// columns of the same Flick type can use different codecs.
    pub(super) fn share_captures(&mut self, sql: &mut Sql) {
        let mut slots = Vec::new();
        let mut indices = Vec::new();
        for &at in &self.slots {
            let same = slots.iter().position(|&previous| match (at, previous) {
                (At::Capture(i), At::Capture(j)) => {
                    let (a, b) = (&self.captures[i], &self.captures[j]);
                    matches!(a.role, CaptureRole::Value | CaptureRole::List)
                        && a.role == b.role
                        && a.guard.is_some() == b.guard.is_some()
                        && (!a.text.starts_with("$(") || (a.guard.is_some() && a.guard == b.guard))
                        && a.text == b.text
                        && self.same_encoding(a, b)
                }
                _ => false,
            });
            indices.push(same.unwrap_or_else(|| {
                slots.push(at);
                slots.len() - 1
            }));
        }
        if slots.len() < self.slots.len() {
            sql.remap(&indices);
            self.slots = slots;
        }
    }

    /// Different aliases can refer to the same declared column.
    pub(super) fn same_column(&self, a: &Form, b: &Form) -> bool {
        match (a, b) {
            (
                Form::Table {
                    table: ta,
                    column: ca,
                    ..
                },
                Form::Table {
                    table: tb,
                    column: cb,
                    ..
                },
            ) => ca == cb && self.tables[*ta].written == self.tables[*tb].written,
            (Form::Poly { column: ca }, Form::Poly { column: cb }) => ca == cb,
            _ => false,
        }
    }

    fn same_encoding(&self, a: &Capture, b: &Capture) -> bool {
        let (Some(a), Some(b)) = (&a.form, &b.form) else {
            return a.form == b.form;
        };
        if a.is_via() || b.is_via() {
            return self.same_column(a, b);
        }
        let kind = |form: &Form| match form {
            Form::Table { table, column, .. } => self
                .columns(*table)
                .iter()
                .find(|c| c.name == *column)
                .map(|c| c.kind.as_str()),
            Form::Poly { .. } => None,
        };
        kind(a) == kind(b)
    }
}
