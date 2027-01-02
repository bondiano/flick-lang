//! The layout of a spec: a clause a line, a step a line, blank lines where
//! they were.

use flick_plugin::{Block, HoleKind, Piece, Span};

use super::temporal::{Action, Formula, Side, Way};
use super::{Clause, Limit, Phase, Reason, Refused, Spec, Step, Value};
use crate::layout::Layout;

pub fn pieces(block: &Block, spec: &Spec) -> Vec<Piece> {
    let mut layout = Layout {
        block,
        out: Vec::new(),
    };
    layout.text(block.text_of(spec.name.span));
    layout.text(" for ");
    layout.text(block.text_of(spec.machine));
    layout.text(" {");
    layout.out.push(Piece::Indent);
    let mut after = None;
    for (at, clause) in &spec.clauses {
        layout.line(*at, &mut after);
        match clause {
            Clause::Adapter(named) => {
                layout.text("adapter ");
                layout.text(block.text_of(*named));
            }
            Clause::Model { service, value } => {
                layout.text("model ");
                layout.text(block.text_of(*service));
                layout.text(" =");
                layout.after(*value, |layout| layout.bare(HoleKind::Expr, *value));
            }
            Clause::Scenario { name, steps } => {
                layout.text("scenario");
                layout.hole(HoleKind::Expr, *name);
                layout.text(" {");
                layout.out.push(Piece::Indent);
                let mut after = None;
                for (at, step) in steps {
                    layout.line(*at, &mut after);
                    layout.step(step);
                }
                layout.closed();
            }
            Clause::Invariant {
                name,
                params,
                holds,
            } => {
                layout.text("invariant");
                layout.hole(HoleKind::Expr, *name);
                layout.text(" on");
                for (i, param) in params.iter().enumerate() {
                    if i > 0 {
                        layout.text(",");
                    }
                    layout.hole(HoleKind::Pat, *param);
                }
                layout.text(" =");
                layout.after(*holds, |layout| layout.bare(HoleKind::Expr, *holds));
            }
            Clause::Temporal { name, formula } => {
                layout.text("temporal");
                layout.hole(HoleKind::Expr, *name);
                layout.text(" =");
                layout.formula(formula);
            }
            Clause::Fairness { strong, action } => {
                layout.text(if *strong {
                    "fairness strong "
                } else {
                    "fairness weak "
                });
                match action {
                    Action::Of { whole, .. } => layout.text(block.text_of(*whole)),
                    Action::Such(action) => {
                        match action.con {
                            Some(con) => layout.text(block.text_of(con.span)),
                            None => layout.bare(HoleKind::Pat, action.whole),
                        }
                        for argument in &action.arguments {
                            layout.hole(HoleKind::Pat, *argument);
                        }
                    }
                }
            }
            Clause::Explore(limits) => {
                layout.text("explore bounded {");
                layout.out.push(Piece::Indent);
                let mut after = None;
                for (at, limit) in limits {
                    layout.line(*at, &mut after);
                    layout.limit(limit);
                }
                layout.closed();
            }
        }
    }
    layout.closed();
    layout.out
}

impl Layout<'_> {
    /// The end of the braces, on a line of its own.
    fn closed(&mut self) {
        self.out.extend([Piece::Dedent, Piece::Line]);
        self.text("}");
    }

    /// What starts at `at`: after a space, or on a line of its own when it is
    /// there.
    fn after(&mut self, at: Span, write: impl FnOnce(&mut Self)) {
        let start = self.block.text[..at.start as usize].trim_end_matches([' ', '\t']);
        if start.ends_with('\n') {
            self.out.extend([Piece::Indent, Piece::Line]);
            write(self);
            self.out.push(Piece::Dedent);
        } else {
            self.text(" ");
            write(self);
        }
    }

    fn formula(&mut self, formula: &Formula) {
        match formula {
            Formula::LeadsTo(from, to) => self.after(from.whole, |layout| {
                layout.side(from);
                layout.text(" leads_to");
                layout.after(to.whole, |layout| layout.side(to));
            }),
            Formula::Always(side) | Formula::Eventually(side) => {
                self.text(" ");
                self.text(formula.sides().0);
                self.after(side.whole, |layout| layout.side(side));
            }
        }
    }

    fn side(&mut self, side: &Side) {
        for (i, way) in side.ways.iter().enumerate() {
            if i > 0 {
                self.text(" or ");
            }
            match way {
                Way::Phase(phase) => {
                    self.text("phase ");
                    self.phase(phase);
                }
                Way::Such(holds, _) => self.bare(HoleKind::Expr, *holds),
                Way::Any(side) => {
                    self.text("(");
                    self.side(side);
                    self.text(")");
                }
            }
        }
    }

    fn step(&mut self, step: &Step) {
        match step {
            Step::Start => self.text("start"),
            Step::Send(event, refused) => {
                self.text("send");
                self.value(event);
                self.refused(refused.as_ref());
            }
            Step::Complete(command, completion, refused) => {
                self.text("complete ");
                self.text(self.block.text_of(command.span));
                self.value(completion);
                self.refused(refused.as_ref());
            }
            Step::Commands(commands) => {
                self.text("expect commands [");
                for (i, (command, name)) in commands.iter().enumerate() {
                    if i > 0 {
                        self.text(", ");
                    }
                    self.value_here(command);
                    if let Some(name) = name {
                        self.text(" as ");
                        self.text(self.block.text_of(name.span));
                    }
                }
                self.text("]");
            }
            Step::Phase(phase) => {
                self.text("expect phase ");
                self.phase(phase);
            }
            Step::Holds(holds, _) => {
                self.text("expect");
                self.hole(HoleKind::Expr, *holds);
            }
        }
    }

    fn refused(&mut self, refused: Option<&Refused>) {
        let Some(refused) = refused else {
            return;
        };
        self.text(" expect rejected");
        match &refused.reason {
            None => {}
            Some(Reason::Machine(reason)) => {
                self.text(" ");
                self.text(self.block.text_of(reason.span));
            }
            Some(Reason::Denied(reason)) => {
                self.text(" (Denied");
                self.value(reason);
                self.text(")");
            }
        }
    }

    fn phase(&mut self, phase: &Phase) {
        let path = phase.path.iter().map(|con| self.block.text_of(con.span));
        self.text(&path.collect::<Vec<_>>().join("."));
        for argument in &phase.arguments {
            self.hole(HoleKind::Expr, *argument);
        }
    }

    fn value(&mut self, value: &Value) {
        self.text(" ");
        self.value_here(value);
    }

    fn value_here(&mut self, value: &Value) {
        match value.con {
            Some(con) => {
                self.text(self.block.text_of(con.span));
                for argument in &value.arguments {
                    self.hole(HoleKind::Expr, *argument);
                }
            }
            None => self.bare(HoleKind::Expr, value.whole),
        }
    }

    fn limit(&mut self, limit: &Limit) {
        match limit {
            Limit::Depth(value) => {
                self.text("max_depth");
                self.hole(HoleKind::Expr, *value);
            }
            Limit::States(value) => {
                self.text("max_states");
                self.hole(HoleKind::Expr, *value);
            }
            Limit::Domain {
                input,
                field,
                values,
            } => {
                self.text("event_domain ");
                self.text(self.block.text_of(input.span));
                self.text(".");
                self.text(self.block.text_of(field.span));
                self.text(" =");
                self.hole(HoleKind::Expr, *values);
            }
        }
    }
}
