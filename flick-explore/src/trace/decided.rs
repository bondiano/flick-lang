//! What the program decided on one input, beside what the rules decide.

use flick_ir::TypeRef;
use flick_spec::{Channel, Decision, Term};

use super::{Answer, Checker, Decided, Said, Verdict};
use crate::value::{alike, refusal, refused, shown};

impl Checker<'_> {
    /// The answer of the rules in this state, then the state after it and what
    /// the machine shows of that.
    pub(super) fn decide(
        &mut self,
        line: usize,
        channel: Channel,
        (state, view): (Term, Term),
        input: &Term,
    ) -> Result<(Answer, Term, Term), Verdict> {
        let unsupported = |what: String| Verdict::Incomplete {
            line,
            why: format!("the machine cannot be read there: {what}"),
        };
        let machine = self.machine;
        let rule = machine.rule(channel, &view, input);
        self.transition = rule.map(|rule| format!("{}+{}", rule.phase, rule.input));
        let decision = machine.decide(channel, &state, input);
        match decision.map_err(|why| unsupported(why.what))? {
            Decision::Accepted { state, commands } => {
                let view = (machine.show(&state)).map_err(|why| unsupported(why.what))?;
                Ok((Answer::Accepted(commands), state, view))
            }
            Decision::Rejected(why) => Ok((Answer::Rejected(why), state, view)),
        }
    }

    /// The first thing in which the program decided otherwise.
    pub(super) fn compare(
        &mut self,
        line: usize,
        answer: &Answer,
        view: &Term,
        decided: &Decided,
    ) -> Result<(), Verdict> {
        match (answer, decided) {
            (
                Answer::Accepted(expected),
                Decided::Took {
                    view: seen,
                    commands,
                },
            ) => {
                self.same(line, "the new state", seen, &self.machine.view, view)?;
                self.commands(line, commands, expected)
            }
            (Answer::Rejected(why), Decided::Refused(reason)) => self.reason(line, reason, why),
            (Answer::Rejected(why), Decided::Took { .. }) => {
                let expected = format!("rejected as `{}`", self.inputs.seen(why));
                Err(self.differs(line, "the decision", "accepted", &expected))
            }
            (_, Decided::Refused(_)) => {
                Err(self.differs(line, "the decision", "rejected", "accepted"))
            }
            (Answer::Stale, Decided::Took { .. }) => unreachable!("no decision is stale"),
        }
    }

    /// Whether a recorded value is what the machine has there.
    fn same(
        &mut self,
        line: usize,
        what: &str,
        said: &Said,
        ty: &TypeRef,
        expected: &Term,
    ) -> Result<(), Verdict> {
        match said {
            Said::Redacted(_) => self.seen.redacted += 1,
            Said::Shown(text)
                if shown(self.machine, ty, text).is_some_and(|seen| alike(&seen, expected)) => {}
            Said::Shown(text) => {
                let expected = self.inputs.seen(expected).to_string();
                return Err(self.differs(line, what, text, &expected));
            }
        }
        Ok(())
    }

    fn reason(&mut self, line: usize, said: &Said, why: &Term) -> Result<(), Verdict> {
        let Said::Shown(text) = said else {
            self.seen.redacted += 1;
            return Ok(());
        };
        let expected = refused(why);
        if refusal(self.machine, text).as_ref() == Some(&expected) {
            Ok(())
        } else {
            let expected = refused(&self.inputs.seen(why));
            Err(self.differs(line, "the reason", text, &expected))
        }
    }

    fn commands(&mut self, line: usize, said: &[Said], asked: &[Term]) -> Result<(), Verdict> {
        if said.len() != asked.len() {
            let [recorded, expected] = [said.len(), asked.len()].map(|n| n.to_string());
            return Err(self.differs(line, "the number of commands", &recorded, &expected));
        }
        for (i, (said, asked)) in said.iter().zip(asked).enumerate() {
            let what = format!("command {}", i + 1);
            self.same(line, &what, said, &self.machine.command, asked)?;
        }
        Ok(())
    }
}
