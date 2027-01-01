//! A machine among the parts it works with: a value of the program that says
//! what each of them may do next. Its decisions are read on known values, one
//! at a time, since it has no phases of its own to list rules by.

use flick_ir::{Span, TypeDecl, TypeRef};

use crate::decide::{Decision, known};
use crate::machine::reached;
use crate::read::Reader;
use crate::term::{Given, Place, Term, Unsupported};

pub struct System {
    pub state: TypeRef,
    /// The type of what may happen.
    pub action: TypeRef,
    pub command: TypeRef,
    pub view: TypeRef,
    /// The declarations of the types of its values, as those of a machine.
    pub types: Vec<(String, TypeDecl)>,
    pub initial: Term,
    /// The commands that it asks for when it starts.
    pub asked: Term,
    step: Term,
    observe: Term,
    done: Term,
    at: Span,
}

impl System {
    /// The system of a value with a `model` as a machine has one, whose type is
    /// over `types`: those of the state, the action, the command, the reason
    /// and the view. `done` says of a state that nothing more has to happen.
    pub fn new(
        reader: &Reader<'_>,
        types: [&TypeRef; 5],
        model: Term,
        done: Term,
        at: Span,
    ) -> Result<Self, Unsupported> {
        let [initial, step, observe, asked] = model.model();
        let [state, action, command, _, view] = types.map(TypeRef::clone);
        Ok(System {
            state,
            action,
            command,
            view,
            types: reached(reader, &types),
            initial: known(initial, Place(Some(at)))?,
            asked,
            step,
            observe,
            done,
            at,
        })
    }

    /// What the system makes of an action in a state that is not known.
    pub fn rule_for(&self, reader: &mut Reader<'_>, action: &Term) -> Term {
        let given = vec![Term::Given(Given::State), action.clone()];
        reader.value(&self.step, given, self.at)
    }

    /// What the system shows of a state.
    pub fn show(&self, reader: &mut Reader<'_>, state: &Term) -> Result<Term, Unsupported> {
        known(
            reader.value(&self.observe, vec![state.clone()], self.at),
            Place(Some(self.at)),
        )
    }

    /// Decides an action as the program does.
    pub fn decide(
        &self,
        reader: &mut Reader<'_>,
        state: &Term,
        action: &Term,
    ) -> Result<Decision, Unsupported> {
        let given = vec![state.clone(), action.clone()];
        let decided = known(
            reader.value(&self.step, given, self.at),
            Place(Some(self.at)),
        )?;
        if let Term::Con(con, mut fields) = decided {
            match (con.name.as_str(), &mut fields[..]) {
                ("Accepted", [_, Term::List(_)]) => {
                    if let (Some(Term::List(commands)), Some(state)) = (fields.pop(), fields.pop())
                    {
                        return Ok(Decision::Accepted { state, commands });
                    }
                }
                ("Rejected", [_]) => return Ok(Decision::Rejected(fields.remove(0))),
                _ => {}
            }
        }
        Err(Unsupported {
            what: "a step that is no decision".into(),
            at: Place(Some(self.at)),
        })
    }

    /// What the system shows of a state that is not known.
    pub fn shown(&self, reader: &mut Reader<'_>) -> Term {
        reader.value(&self.observe, vec![Term::Given(Given::State)], self.at)
    }

    /// Whether nothing more has to happen in a state, as a term.
    pub fn done(&self, reader: &mut Reader<'_>, state: &Term) -> Term {
        reader.value(&self.done, vec![state.clone()], self.at)
    }
}
