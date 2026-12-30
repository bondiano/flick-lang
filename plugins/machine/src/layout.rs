//! The layout of a block: a clause a line, after its `///` lines and a
//! blank line where one was. The cases of a clause, and the outcome and the
//! commands of a rule, stay on lines of their own where they were written
//! so.

use flick_plugin::{Block, Hole, HoleKind, Piece, Span};

use crate::part::{Case, Update, starts_line};
use crate::read::{Ask, Machine, Next, Outcome, Rule};

pub struct Layout<'a> {
    pub block: &'a Block,
    pub out: Vec<Piece>,
}

pub fn pieces(block: &Block, machine: &Machine) -> Vec<Piece> {
    let mut layout = Layout {
        block,
        out: Vec::new(),
    };
    layout.text(block.text_of(machine.name.span));
    layout.clauses(machine, None, &machine.clauses);
    layout.out
}

fn within(clause: Span, inner: Span) -> bool {
    clause.start <= inner.start && inner.end <= clause.end
}

impl Layout<'_> {
    /// The clauses of the machine, or of the state `parent`, in braces.
    fn clauses(
        &mut self,
        machine: &Machine,
        parent: Option<usize>,
        clauses: &[(&'static str, Span)],
    ) {
        let block = self.block;
        let body = parent.and_then(|i| machine.states[i].body.as_ref());
        self.text(" {");
        self.out.push(Piece::Indent);
        let mut after = None;
        for &(word, clause) in clauses {
            self.line(clause, &mut after);
            self.text(word);
            match word {
                "data" => {
                    let ty = machine.data.iter().map(|data| data.ty);
                    ty.for_each(|ty| self.hole(HoleKind::Ty, ty));
                }
                "limits" => {
                    (machine.limits.iter()).for_each(|(_, given)| self.updates(given));
                }
                "initial" => {
                    let own = body.and_then(|body| body.initial.as_ref());
                    let initial = own.unwrap_or(&machine.initial);
                    self.hole(HoleKind::Expr, initial.phase);
                    self.updates(&initial.updates);
                }
                "state" => self.states(machine, parent, clause),
                "terminal" => self.cases(&machine.terminal),
                "event" => self.cases(&machine.events),
                "internal" => self.cases(&machine.internal),
                "command" => self.cases(&machine.commands),
                "reason" => self.cases(&machine.reasons),
                "completion" => {
                    let own = machine.completions.iter();
                    for completion in own.filter(|c| within(clause, c.command.span)) {
                        self.text(" ");
                        self.text(block.text_of(completion.command.span));
                        self.text(" =");
                        self.cases(&completion.cases);
                    }
                }
                "on" => {
                    let own = machine.rules.iter().filter(|rule| rule.whole == clause);
                    own.for_each(|rule| self.rule(rule));
                }
                "entry" | "exit" => {
                    let asks = body.map(|b| if word == "entry" { &b.entry } else { &b.exit });
                    let mut deeper = false;
                    asks.into_iter()
                        .flatten()
                        .for_each(|ask| self.ask(ask, &mut deeper));
                    if deeper {
                        self.out.push(Piece::Dedent);
                    }
                }
                "publish" => self.text(" model"),
                _ => self.text(" reject"),
            }
        }
        self.out.extend([Piece::Dedent, Piece::Line]);
        if parent.is_some() {
            self.text("}");
        }
    }

    /// The states of one clause, those with a body followed by it.
    fn states(&mut self, machine: &Machine, parent: Option<usize>, clause: Span) {
        let mut deeper = false;
        for place in machine.inside(parent) {
            let state = &machine.states[place];
            if !within(clause, state.case.name.span) {
                continue;
            }
            self.case(&state.case, &mut deeper);
            if let Some(body) = &state.body {
                self.clauses(machine, Some(place), &body.clauses);
            }
        }
        if deeper {
            self.out.push(Piece::Dedent);
        }
    }

    fn ask(&mut self, ask: &Ask, deeper: &mut bool) {
        let word = if ask.raised.is_some() {
            "raise"
        } else {
            "emit"
        };
        self.part(ask.at, word, deeper);
        self.hole(HoleKind::Expr, ask.value);
    }

    pub fn text(&mut self, text: &str) {
        self.out.push(Piece::Text(text.to_owned()));
    }

    /// Starts the line of the clause at `clause`, which follows the one that
    /// ends at `after`.
    pub fn line(&mut self, clause: Span, after: &mut Option<u32>) {
        self.out.push(Piece::Line);
        // the whole lines between the two clauses
        let between = after.and_then(|end: u32| {
            let between = &self.block.text[end as usize..clause.start as usize];
            let (_, rest) = between.split_once('\n')?;
            rest.rsplit_once('\n').map(|(lines, _)| lines)
        });
        if between.is_some_and(|lines| lines.split('\n').any(|line| line.trim().is_empty())) {
            self.out.push(Piece::Line);
        }
        // the lines above `scenario "one" { start` are of the scenario
        let line = self.block.text[..clause.start as usize].trim_end_matches([' ', '\t']);
        let docs = if line.ends_with('{') {
            String::new()
        } else {
            self.block.docs_above(clause.start, "\n")
        };
        for line in docs.lines() {
            self.text(format!("/// {line}").trim_end());
            self.out.push(Piece::Line);
        }
        *after = Some(clause.end);
    }

    /// The user's code at `span`, after a space.
    pub fn hole(&mut self, kind: HoleKind, span: Span) {
        self.text(" ");
        self.bare(kind, span);
    }

    pub fn bare(&mut self, kind: HoleKind, span: Span) {
        self.out.push(Piece::Hole(Hole { kind, span }));
    }

    /// The last of what stands before `offset`.
    fn before(&self, offset: u32) -> &str {
        self.block.text[..offset as usize].trim_end()
    }

    /// The cases with the `|` they were written with, those that start a
    /// line on lines of their own.
    fn cases(&mut self, cases: &[Case]) {
        let mut deeper = false;
        for case in cases {
            self.case(case, &mut deeper);
        }
        if deeper {
            self.out.push(Piece::Dedent);
        }
    }

    fn case(&mut self, case: &Case, deeper: &mut bool) {
        let start = case.name.span.start;
        if let Some(bar) = self.before(start).strip_suffix('|') {
            let bar = u32::try_from(bar.len()).unwrap_or(start);
            self.part(bar, "|", deeper);
        }
        self.text(" ");
        self.text(self.block.text_of(case.name.span));
        for field in &case.fields {
            self.hole(HoleKind::Ty, *field);
        }
    }

    /// The data in braces: on lines of their own where no `;` separates the
    /// fields.
    fn updates(&mut self, updates: &[Update]) {
        if updates.is_empty() {
            return;
        }
        let broken = (updates.iter().skip(1))
            .any(|update| !self.before(update.label.span.start).ends_with(';'));
        self.text(" {");
        if broken {
            self.out.push(Piece::Indent);
        }
        for update in updates {
            if self.before(update.label.span.start).ends_with(';') {
                self.text(";");
            }
            if broken {
                self.out.push(Piece::Line);
            } else {
                self.text(" ");
            }
            self.text(self.block.text_of(update.label.span));
            if update.value != update.label.span {
                self.text(" =");
                self.hole(HoleKind::Expr, update.value);
            }
        }
        if broken {
            self.out.extend([Piece::Dedent, Piece::Line]);
            self.text("}");
        } else {
            self.text(" }");
        }
    }

    fn rule(&mut self, rule: &Rule) {
        if let Some(pattern) = rule.pattern {
            self.hole(HoleKind::Pat, pattern);
            self.text(" +");
        }
        self.hole(HoleKind::Pat, rule.input.1);
        if let Some(guard) = rule.guard {
            self.text(" when");
            self.hole(HoleKind::Expr, guard);
        }
        let mut deeper = false;
        self.part(rule.arrow, "->", &mut deeper);
        match &rule.outcome {
            Outcome::Reject(reason) => {
                self.text(" reject");
                self.hole(HoleKind::Expr, *reason);
            }
            Outcome::Accept { next, asks } => {
                match next {
                    Next::Stay(updates) => {
                        self.text(" stay");
                        self.updates(updates);
                    }
                    Next::Phase(target) | Next::Again(target) => {
                        if matches!(next, Next::Again(_)) {
                            self.text(" reenter");
                        }
                        self.hole(HoleKind::Expr, target.phase);
                        self.updates(&target.updates);
                    }
                }
                for ask in asks {
                    self.ask(ask, &mut deeper);
                }
            }
        }
        if deeper {
            self.out.push(Piece::Dedent);
        }
    }

    /// `word`, which stands at `offset`: on a deeper line if it was on one.
    fn part(&mut self, offset: u32, word: &str, deeper: &mut bool) {
        if starts_line(self.block, offset) {
            if !*deeper {
                self.out.push(Piece::Indent);
                *deeper = true;
            }
            self.out.push(Piece::Line);
        } else {
            self.text(" ");
        }
        self.text(word);
    }
}
