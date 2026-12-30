//! The layout of a block: a clause a line, after its `///` lines and a
//! blank line where one was. The cases of a clause, and the outcome and the
//! commands of a rule, stay on lines of their own where they were written
//! so.

use flick_plugin::{Block, Hole, HoleKind, Piece, Span};

use crate::part::{Case, Update, starts_line};
use crate::read::{Machine, Next, Outcome, Rule};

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
    layout.text(" {");
    layout.out.push(Piece::Indent);
    let mut completions = machine.completions.iter();
    let mut rules = machine.rules.iter();
    let mut after = None;
    for &(word, clause) in &machine.clauses {
        layout.line(clause, &mut after);
        layout.text(word);
        match word {
            "data" => {
                let ty = machine.data.iter().map(|data| data.ty);
                ty.for_each(|ty| layout.hole(HoleKind::Ty, ty));
            }
            "initial" => {
                layout.hole(HoleKind::Expr, machine.initial.phase);
                layout.updates(&machine.initial.updates);
            }
            "state" => layout.cases(&machine.states),
            "terminal" => layout.cases(&machine.terminal),
            "event" => layout.cases(&machine.events),
            "command" => layout.cases(&machine.commands),
            "reason" => layout.cases(&machine.reasons),
            "completion" => {
                for completion in completions.by_ref().take(1) {
                    layout.text(" ");
                    layout.text(block.text_of(completion.command.span));
                    layout.text(" =");
                    layout.cases(&completion.cases);
                }
            }
            "on" => (rules.by_ref().take(1)).for_each(|rule| layout.rule(rule)),
            "publish" => layout.text(" model"),
            _ => layout.text(" reject"),
        }
    }
    layout.out.extend([Piece::Dedent, Piece::Line]);
    layout.out
}

impl Layout<'_> {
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
        let docs = match line.ends_with('{') {
            true => String::new(),
            false => self.block.docs_above(clause.start, "\n"),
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
            let start = case.name.span.start;
            if let Some(bar) = self.before(start).strip_suffix('|') {
                let bar = u32::try_from(bar.len()).unwrap_or(start);
                self.part(bar, "|", &mut deeper);
            }
            self.text(" ");
            self.text(self.block.text_of(case.name.span));
            for field in &case.fields {
                self.hole(HoleKind::Ty, *field);
            }
        }
        if deeper {
            self.out.push(Piece::Dedent);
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
        self.hole(HoleKind::Pat, rule.phase.1);
        self.text(" +");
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
            Outcome::Accept { next, emits } => {
                match next {
                    Next::Stay(updates) => {
                        self.text(" stay");
                        self.updates(updates);
                    }
                    Next::Phase(target) => {
                        self.hole(HoleKind::Expr, target.phase);
                        self.updates(&target.updates);
                    }
                }
                for &(word, command) in emits {
                    self.part(word, "emit", &mut deeper);
                    self.hole(HoleKind::Expr, command);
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
