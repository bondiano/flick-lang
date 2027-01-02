//! What a block keeps for the tools that draw a machine or explain what it
//! decided: its states and its rules by their names, and the rules of each
//! depth as functions.
//!
//! ```text
//! chart : Machine.Chart State Event Completion Internal Command Reason View
//! let chart = Machine.chart {
//!   name = "Editor"
//!   places = [Machine.Place { name = "Open.Dirty"; … }; …]
//!   rules = [Machine.Rule { state = "Open"; input = "Close"; … }; …]
//!   active = fun state -> match state with | … -> ["Open.Dirty"; "Open"]
//!   levels = [{ depth = 2; ask = …; report = …; tell = … }; …]
//!   …
//! }
//! ```
//!
//! A name stands at the place of what it names, which is how the tools find
//! the source of a rule.

use flick_plugin::{Arm, Expr, NodeId, Pat, Token, TokenKind};

use crate::chart::rules::{RULES, SELECT};
use crate::chart::steps::{INSIDE, START};
use crate::code::{ASKED, Code, DONE, INPUT, MAKE, PHASE, TOLD};
use crate::part::Case;
use crate::read::{Ask, Next, Outcome, Rule};

impl Code<'_> {
    /// `chart`. A machine without states inside others is of one depth, and
    /// its rules are `step` and `complete` themselves.
    pub fn drawn(&mut self, depths: &[usize], starts: bool) -> [NodeId; 2] {
        let machine = self.declared;
        let (told, settles) = (
            !machine.internal.is_empty(),
            !machine.completions.is_empty(),
        );
        let mut types = [
            "State", "Event", "Never", "Never", "Command", "Reason", "View",
        ];
        if settles {
            types[2] = "Completion";
        }
        if told {
            types[3] = "Internal";
        }
        self.b.at(self.block.whole());
        let ty = self.applied("Machine.Chart", &types);
        let completions: Vec<&Case> = machine.completions.iter().flat_map(|c| &c.cases).collect();
        let parts = [
            ("name", self.string(self.text(machine.name))),
            ("places", self.places()),
            ("rules", self.told_rules()),
            ("active", self.active()),
            (
                "event",
                self.named(&machine.events.iter().collect::<Vec<_>>()),
            ),
            ("completion", self.named(&completions)),
            (
                "internal",
                self.named(&machine.internal.iter().collect::<Vec<_>>()),
            ),
            ("levels", self.levels(depths)),
            ("start", self.first_move(told || starts)),
            ("ask", self.asking(None, ASKED)),
            ("report", self.asking(None, DONE)),
            (
                "inside",
                self.name(if told { INSIDE } else { "Machine.alone" }),
            ),
            ("observe", self.name("observe")),
        ];
        let parts = self.recorded(parts.into());
        let body = self.call("Machine.chart", vec![parts]);
        let held = self.defined("chart", Vec::new(), body);
        [
            self.signed("chart", ty),
            self.b
                .doc("The rules one by one, for `Machine.Inspect`.", held),
        ]
    }

    fn string(&mut self, text: impl Into<String>) -> NodeId {
        self.b.expr(Expr::Text(text.into()))
    }

    /// The names of a state and those around it, from the outermost.
    fn path_name(&self, place: usize) -> String {
        let machine = self.declared;
        let path = machine.path(place).into_iter();
        let names: Vec<String> = path
            .map(|i| self.text(machine.states[i].case.name))
            .collect();
        names.join(".")
    }

    fn name_of(&self, state: Token) -> String {
        let name = self.text(state);
        let place = self.declared.place(self.block, &name);
        place.map_or(name, |place| self.path_name(place))
    }

    fn places(&mut self) -> NodeId {
        let machine = self.declared;
        let mut items = Vec::new();
        for (i, state) in machine.states.iter().enumerate() {
            let around = state.parent.and_then(|i| machine.states[i].body.as_ref());
            let first = match state.parent {
                None => Some(&machine.initial),
                Some(_) => around.and_then(|body| body.initial.as_ref()),
            };
            let name = self.text(state.case.name);
            let initial = first.is_some_and(|first| self.text(first.name) == name);
            let body = state.body.as_ref();
            let work = [body.map(|b| &b.entry), body.map(|b| &b.exit)];
            let work = work.map(|asks| asks.map_or(&[][..], Vec::as_slice));
            items.push(self.placed(state.case.name, self.path_name(i), initial, false, work));
        }
        for case in &machine.terminal {
            let name = self.text(case.name);
            let initial = self.text(machine.initial.name) == name;
            items.push(self.placed(case.name, name, initial, true, [&[], &[]]));
        }
        self.b.at(self.block.whole()).expr(Expr::Items(items))
    }

    fn placed(
        &mut self,
        at: Token,
        name: String,
        initial: bool,
        terminal: bool,
        work: [&[Ask]; 2],
    ) -> NodeId {
        let [entry, exit] = work.map(|asks| self.told_asks(asks));
        self.b.at(at.span);
        let parts = [
            ("name", self.string(name)),
            ("initial", self.b.expr(Expr::Boolean(initial))),
            ("terminal", self.b.expr(Expr::Boolean(terminal))),
            ("entry", entry),
            ("exit", exit),
        ];
        let parts = self.recorded(parts.into());
        self.call("Machine.Place", vec![parts])
    }

    fn told_rules(&mut self) -> NodeId {
        let machine = self.declared;
        let items = machine
            .rules
            .iter()
            .map(|rule| self.told_rule(rule))
            .collect();
        self.b.at(self.block.whole()).expr(Expr::Items(items))
    }

    fn told_rule(&mut self, rule: &Rule) -> NodeId {
        let (target, asks) = match &rule.outcome {
            Outcome::Accept { next, asks } => {
                let to = match next {
                    Next::Stay(_) => None,
                    Next::Phase(to) => Some(("Machine.Enters", to)),
                    Next::Again(to) => Some(("Machine.Reenters", to)),
                };
                let target = match to {
                    None => self
                        .b
                        .at(rule.whole)
                        .expr(Expr::Name("Machine.Stays".into())),
                    Some((kind, to)) => {
                        self.b.at(to.name.span);
                        let name = self.string(self.name_of(to.name));
                        self.call(kind, vec![name])
                    }
                };
                (target, self.told_asks(asks))
            }
            Outcome::Reject(why) => {
                let target = self.b.at(*why).expr(Expr::Name("Machine.Rejects".into()));
                (target, self.told_asks(&[]))
            }
        };
        let (at, condition) = match rule.guard {
            Some(guard) => (guard, "Machine.When"),
            None => (rule.whole, "Machine.Always"),
        };
        let condition = self.b.at(at).expr(Expr::Name(condition.into()));
        self.b.at(rule.whole);
        let parts = [
            ("state", self.string(self.name_of(rule.phase))),
            ("input", self.string(self.text(rule.input.0))),
            ("condition", condition),
            ("target", target),
            ("asks", asks),
        ];
        let parts = self.recorded(parts.into());
        self.call("Machine.Rule", vec![parts])
    }

    /// `[Machine.Emits "Stop"; Machine.Raises "Save"]`. A command that no
    /// constructor starts has no name here.
    fn told_asks(&mut self, asks: &[Ask]) -> NodeId {
        let machine = self.declared;
        let mut items = Vec::new();
        for ask in asks {
            let (kind, name) = if let Some(event) = ask.raised {
                ("Machine.Raises", self.text(event))
            } else {
                let mut tokens = self.block.tokens.iter();
                let made = tokens
                    .find(|t| t.span.start >= ask.value.start && self.block.text_of(t.span) != "(");
                let name = made
                    .filter(|t| t.kind == TokenKind::Con && t.span.end <= ask.value.end)
                    .map(|t| self.text(*t))
                    .filter(|name| machine.commands.iter().any(|c| self.text(c.name) == *name));
                ("Machine.Emits", name.unwrap_or_else(|| "_".to_owned()))
            };
            self.b.at(ask.value);
            let name = self.string(name);
            items.push(self.call(kind, vec![name]));
        }
        self.b.at(self.block.whole()).expr(Expr::Items(items))
    }

    /// The active states by their names, the innermost first.
    fn active(&mut self) -> NodeId {
        let machine = self.declared;
        let mut arms = Vec::new();
        for leaf in machine.leaves() {
            let Some(place) = leaf.last() else { continue };
            let own = self.any_of(&machine.states[*place].case);
            let pattern = self.around(*place, own);
            let names = leaf.iter().rev().map(|i| self.path_name(*i));
            let names = names.collect::<Vec<_>>();
            arms.push(self.listed(pattern, names));
        }
        for case in &machine.terminal {
            let pattern = self.any_of(case);
            arms.push(self.listed(pattern, vec![self.text(case.name)]));
        }
        let scrutinee = self.name(PHASE);
        let body = self.b.expr(Expr::Match { scrutinee, arms });
        let mut arguments = vec![self.var(PHASE)];
        if machine.data.is_some() {
            arguments.push(self.b.pat(Pat::Wildcard));
        }
        let made = self.b.pat(Pat::Con {
            name: MAKE.into(),
            arguments,
        });
        self.b.expr(Expr::Lambda {
            params: vec![made],
            body,
        })
    }

    fn listed(&mut self, pattern: NodeId, names: Vec<String>) -> Arm {
        let names = names.into_iter().map(|name| self.string(name)).collect();
        Arm {
            pattern,
            guard: None,
            body: self.b.expr(Expr::Items(names)),
        }
    }

    /// `fun input -> match input with | Close _ -> "Close" …`.
    fn named(&mut self, cases: &[&Case]) -> NodeId {
        if cases.is_empty() {
            let (params, body) = (vec![self.b.pat(Pat::Wildcard)], self.string(""));
            return self.b.expr(Expr::Lambda { params, body });
        }
        let mut arms = Vec::new();
        for case in cases {
            arms.push(Arm {
                pattern: self.any_of(case),
                guard: None,
                body: self.string(self.text(case.name)),
            });
        }
        let (params, scrutinee) = (vec![self.var(INPUT)], self.name(INPUT));
        let body = self.b.expr(Expr::Match { scrutinee, arms });
        self.b.expr(Expr::Lambda { params, body })
    }

    fn levels(&mut self, depths: &[usize]) -> NodeId {
        let mut items = Vec::new();
        for &depth in depths.iter().rev() {
            // no one writes states thousands deep
            #[allow(clippy::cast_precision_loss)]
            let number = self.b.expr(Expr::Number(depth as f64));
            let parts = [
                ("depth", number),
                ("ask", self.asking(Some(depth), ASKED)),
                ("report", self.asking(Some(depth), DONE)),
                ("tell", self.asking(Some(depth), TOLD)),
            ];
            items.push(self.recorded(parts.into()));
        }
        self.b.expr(Expr::Items(items))
    }

    /// What the rules make of one kind of input: those at `depth`, or the
    /// innermost that takes it.
    fn asking(&mut self, depth: Option<usize>, kind: &str) -> NodeId {
        let machine = self.declared;
        let has = match kind {
            DONE => !machine.completions.is_empty(),
            TOLD => !machine.internal.is_empty(),
            _ => true,
        };
        if !has {
            return self.name("Machine.no_rule");
        }
        if !machine.is_chart() {
            let decide = self.name(if kind == DONE { "complete" } else { "step" });
            return self.call("Machine.single", vec![decide]);
        }
        let function = depth.map_or_else(|| SELECT.to_owned(), |depth| format!("{RULES}{depth}"));
        self.telling(&function, kind)
    }

    /// The first state as what entering it asks for and raises, which is
    /// `given` as a value of its own where there is any.
    fn first_move(&mut self, given: bool) -> NodeId {
        if given {
            return self.name(START);
        }
        let nothing = self.b.expr(Expr::Items(Vec::new()));
        let state = self.name("initial");
        let decision = self.call("Machine.Accepted", vec![state, nothing]);
        self.moved(decision, None)
    }
}
