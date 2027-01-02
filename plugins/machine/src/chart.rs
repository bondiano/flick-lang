//! The code of a machine with states inside others, with work on entering
//! and leaving them, or with internal events:
//!
//! ```text
//! type Phase = Open Open | Closed        type Open = Dirty
//! type Internal = Save | Notify
//! type State$Input = State$Asked Event | State$Told Internal
//! let State$inOpen = Open Dirty
//! let State$enterDirty = [Start]         let State$leaveDirty = [Stop]
//! State$rules2 : State -> State$Input -> Machine.Move State Internal Command Reason
//! State$select : the innermost rule that takes the input
//! State$settled : a decision after every internal event it leads to
//! step : State -> Event -> Machine.Decision State Command Reason
//! ```
//!
//! A state that holds others is a constructor over the type of its own
//! states, so a value of `Phase` is a whole path. The rules of each depth are
//! one function, as a condition that fails leaves the input to the state
//! around. What a rule leaves and enters is known from its source and its
//! target, or is a `match` over the active state.
//!
//! The machine has `step` when no input can end in a fault, whichever way the
//! conditions of its internal events go, and `try_step` otherwise.

use flick_plugin::{Case as Constructor, Expr, NodeId, Pat, Span, Ty};

use crate::code::{Code, DATA};
use crate::part::{Case, Target};
use crate::read::Rule;
use crate::settle;

pub mod rules;
pub mod steps;

const IN: &str = "State$in";
const ENTER: &str = "State$enter";
const LEAVE: &str = "State$leave";
/// The end of the name of what an action raises.
const RAISED: &str = "$raised";
impl Code<'_> {
    pub fn chart(&mut self) -> Vec<NodeId> {
        let machine = self.declared;
        let told = !machine.internal.is_empty();
        let sure = settle::is_sure(self.block, machine);
        let mut decls = vec![self.states_in(None)];
        let groups: Vec<usize> = (0..machine.states.len())
            .filter(|i| machine.is_group(*i))
            .collect();
        for &group in &groups {
            decls.push(self.states_in(Some(group)));
        }
        decls.extend(self.vocabulary());
        if told {
            let internal: Vec<&Case> = machine.internal.iter().collect();
            decls.push(self.union("Internal", &internal, "What the machine tells itself."));
        }
        if !machine.completions.is_empty() {
            decls.push(self.completion());
        }
        if self.wraps() {
            decls.push(self.either());
        }
        for group in groups.into_iter().rev() {
            decls.push(self.entered(group));
        }
        decls.extend(self.actions());
        let depths = self.depths();
        for depth in &depths {
            decls.extend(self.of_depth(*depth));
        }
        decls.extend(self.select(&depths));
        if told {
            decls.push(self.inside());
            decls.push(self.settled());
        }
        let starts = self.start(&mut decls);
        decls.extend(self.observe());
        self.steps(sure, &mut decls);
        decls.extend(self.model_of(starts, sure));
        decls.extend(self.checked(sure));
        decls.extend(self.drawn(&depths, starts));
        decls
    }

    /// Whether an input is more than an event.
    fn wraps(&self) -> bool {
        !self.declared.completions.is_empty() || !self.declared.internal.is_empty()
    }

    /// `type Phase = Open Open | Closed`, and `type Open = …` for each state
    /// that holds others.
    fn states_in(&mut self, parent: Option<usize>) -> NodeId {
        let machine = self.declared;
        let mut cases = Vec::new();
        let mut spans = Vec::new();
        for i in machine.inside(parent) {
            let case = &machine.states[i].case;
            let name = self.text(case.name);
            spans.push(case.name.span);
            let fields = if machine.is_group(i) {
                vec![self.b.at(case.name.span).ty(Ty::Name(name.clone()))]
            } else {
                self.held(case)
            };
            cases.push(Constructor { name, fields });
        }
        if parent.is_none() {
            for case in &machine.terminal {
                spans.push(case.name.span);
                let fields = self.held(case);
                cases.push(Constructor {
                    name: self.text(case.name),
                    fields,
                });
            }
        }
        let at = self.around_all(spans.into_iter());
        let (name, about) = match parent {
            None => ("Phase".to_owned(), "The states of the machine.".to_owned()),
            Some(i) => {
                let name = self.text(machine.states[i].case.name);
                let about = format!("The states in `{name}`.");
                (name, about)
            }
        };
        let decl = self.adt(at, &name, cases);
        self.b.doc(&about, decl)
    }

    fn held(&mut self, case: &Case) -> Vec<NodeId> {
        (case.fields.iter())
            .map(|&span| self.b.at(span).ty(Ty::Hole(span)))
            .collect()
    }

    /// `let State$inOpen = Open Dirty`: the state with the one it starts in.
    fn entered(&mut self, group: usize) -> NodeId {
        let machine = self.declared;
        let name = self.text(machine.states[group].case.name);
        let initial = machine.states[group]
            .body
            .as_ref()
            .and_then(|body| body.initial.as_ref());
        let mut arguments = Vec::new();
        if let Some(initial) = initial {
            let first = self.text(initial.name);
            let inner = machine
                .place(self.block, &first)
                .filter(|i| machine.is_group(*i));
            arguments.push(match inner {
                Some(_) => self.name(&format!("{IN}{first}")),
                None => self.hole(initial.phase),
            });
        }
        self.b.at(self.block.whole());
        let body = self.call(&name, arguments);
        self.defined(&format!("{IN}{name}"), Vec::new(), body)
    }

    /// The phase of a run that enters `target`: its path from the outermost.
    fn phase_of(&mut self, target: &Target) -> NodeId {
        let machine = self.declared;
        let name = self.text(target.name);
        let Some(place) = machine.place(self.block, &name) else {
            return self.hole(target.phase);
        };
        let mut phase = if machine.is_group(place) {
            self.b
                .at(target.phase)
                .expr(Expr::Name(format!("{IN}{name}")))
        } else {
            self.hole(target.phase)
        };
        for around in machine.path(place).iter().rev().skip(1) {
            let around = self.text(machine.states[*around].case.name);
            phase = self.call(&around, vec![phase]);
        }
        phase
    }

    /// What each state asks for when it is entered and left, a function of
    /// the data.
    fn actions(&mut self) -> Vec<NodeId> {
        let machine = self.declared;
        let mut decls = Vec::new();
        for state in &machine.states {
            let Some(body) = &state.body else { continue };
            let name = self.text(state.case.name);
            for (action, asks) in [(ENTER, &body.entry), (LEAVE, &body.exit)] {
                for raised in [false, true] {
                    let mut own = asks.iter().filter(|ask| ask.raised.is_some() == raised);
                    let Some(first) = own.next() else { continue };
                    let last = own.next_back().unwrap_or(first);
                    let at = Span {
                        start: first.at,
                        end: last.value.end,
                    };
                    let items = self.asked(at, asks, raised);
                    let spans: Vec<Span> = (asks.iter())
                        .filter(|ask| ask.raised.is_some() == raised)
                        .map(|ask| ask.value)
                        .collect();
                    let body = self.reading(&spans, items);
                    let end = if raised { RAISED } else { "" };
                    let params = if machine.data.is_some() {
                        vec![self.var(DATA)]
                    } else {
                        Vec::new()
                    };
                    decls.push(self.defined(&format!("{action}{name}{end}"), params, body));
                }
            }
        }
        decls
    }

    /// `match State$data with data -> body`, with the first `data` that the
    /// user writes in `spans`, which hold no patterns; `body` alone where there
    /// is none.
    fn reading(&mut self, spans: &[Span], body: NodeId) -> NodeId {
        let Some(data) = &self.declared.data else {
            return body;
        };
        let name = self.block.text_of(data.word);
        let word = (self.block.tokens.iter()).find(|t| {
            self.block.text_of(t.span) == name
                && (spans.iter()).any(|s| s.start <= t.span.start && t.span.end <= s.end)
        });
        let Some(word) = word else { return body };
        let held = self.b.at(self.block.whole()).expr(Expr::Name(DATA.into()));
        let word = self.b.pat(Pat::Hole(word.span));
        self.matched(held, word, body)
    }

    /// The depths at which the machine has rules, and the outermost, where
    /// the terminal states have their answer.
    fn depths(&self) -> Vec<usize> {
        let machine = self.declared;
        let most = (0..machine.states.len())
            .map(|i| machine.path(i).len())
            .max();
        (1..=most.unwrap_or(1))
            .filter(|depth| *depth == 1 || !self.rules_at(*depth).is_empty())
            .collect()
    }
}

impl<'a> Code<'a> {
    /// The rules for the states at one depth, each with the place of its
    /// state.
    fn rules_at(&self, depth: usize) -> Vec<(&'a Rule, usize)> {
        let (machine, block) = (self.declared, self.block);
        (machine.rules.iter())
            .filter_map(|rule| {
                let place = machine.place(block, block.text_of(rule.phase.span))?;
                (machine.path(place).len() == depth).then_some((rule, place))
            })
            .collect()
    }
}
