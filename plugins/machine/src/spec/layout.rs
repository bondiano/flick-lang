//! The layout of a spec: a clause a line, a step a line, blank lines where
//! they were.

use flick_plugin::{Block, HoleKind, Piece};

use super::{Clause, Limit, Reason, Refused, Spec, Step, Value};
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
                // a condition on a line of its own stays there
                let start = block.text[..holds.start as usize].trim_end_matches([' ', '\t']);
                if start.ends_with('\n') {
                    layout.out.extend([Piece::Indent, Piece::Line]);
                    layout.bare(HoleKind::Expr, *holds);
                    layout.out.push(Piece::Dedent);
                } else {
                    layout.hole(HoleKind::Expr, *holds);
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
                self.text("expect phase");
                self.value(phase);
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
