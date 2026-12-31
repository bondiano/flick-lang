//! The code of a machine:
//!
//! ```text
//! type Phase = Writing | …          type Event = Append { count : Int } | …
//! type Command = …                  type Completion = …
//! type Reason = …
//! type State = State$Make Phase { bytes : Int }
//! type View = { phase : Phase; bytes : Int }
//! initial : State
//! observe : State -> View
//! step : State -> Event -> Machine.Decision State Command Reason
//! complete : State -> Completion -> Machine.Decision State Command Reason
//! model : Machine.Model State Event Command Reason View
//! let State$machine = Machine.checked_completions { model; complete; … }
//! type Path start finish = Machine.Path State Event start finish
//! let paths = { writing_seal = (… : Path "Writing" "Sealed"); … }
//! ```
//!
//! The constructor of `State` is a name only generated code writes. Rules
//! are the arms of one `match` over the phase and the input. The user's code
//! may stand in the result once, the word `data` that binds what the rules
//! read too, so a machine with completions has one function for both kinds of
//! input, `State$decide`, which `step` and `complete` call.

use flick_plugin::{
    Arena, Arm, Block, Builder, Case as Constructor, Decl, Expr, Field, NodeId, Pat, Span, Token,
    Ty,
};

use crate::part::{Case, Update};
use crate::read::{Ask, Machine, Next, Outcome, Rule};

pub const MAKE: &str = "State$Make";
pub const STATE: &str = "State$state";
pub const PHASE: &str = "State$phase";
pub const INPUT: &str = "State$input";
pub const DATA: &str = "State$data";
/// The function, the type and the constructors of a machine with completions.
const DECIDE: &str = "State$decide";
pub const EITHER: &str = "State$Input";
pub const ASKED: &str = "State$Asked";
pub const DONE: &str = "State$Done";
/// An internal event, which only the machine itself gives.
pub const TOLD: &str = "State$Told";

/// Writes the code of a block that declares `declared`.
pub struct Code<'a, D = Machine> {
    pub block: &'a Block,
    pub declared: &'a D,
    pub b: Builder,
}

pub fn arena(block: &Block, machine: &Machine) -> Arena {
    let mut code = Code {
        block,
        declared: machine,
        b: Builder::new(block.whole()),
    };
    if machine.is_chart() {
        let decls = code.chart();
        let root = code.b.group(decls);
        return code.b.finish(root);
    }
    let states = machine.states.iter().map(|state| &state.case);
    let phases: Vec<&Case> = states.chain(&machine.terminal).collect();
    let mut decls = vec![code.union("Phase", &phases, "The states of the machine.")];
    decls.extend(code.vocabulary());
    decls.extend(code.initial());
    decls.extend(code.observe());
    let rules = code.rules();
    if machine.completions.is_empty() {
        decls.extend(code.decision("step", "Event", rules, STEP));
    } else {
        decls.push(code.completion());
        decls.push(code.either());
        decls.extend(code.decision(DECIDE, EITHER, rules, ""));
        for (name, input, wrap, about) in [
            ("step", "Event", ASKED, STEP),
            ("complete", "Completion", DONE, COMPLETE),
        ] {
            let input_name = code.name(INPUT);
            let arguments = vec![code.name(STATE), code.call(wrap, vec![input_name])];
            let body = code.call(DECIDE, arguments);
            decls.extend(code.decision(name, input, body, about));
        }
    }
    decls.extend(code.model());
    decls.extend(code.checked(true));
    decls.extend(code.drawn(&[1], false));
    decls.extend(code.paths());
    let root = code.b.group(decls);
    code.b.finish(root)
}

pub const STEP: &str = "Decides an event. A refused one leaves the state as it was.";
const COMPLETION: &str = "What became of a command: only what ran it may say so.";
pub const COMPLETE: &str =
    "Decides what became of a command. Export it only to what runs the commands.";

impl<D> Code<'_, D> {
    pub fn text(&self, token: Token) -> String {
        self.block.text_of(token.span).to_owned()
    }

    pub fn ty(&mut self, name: &str) -> NodeId {
        self.b.ty(Ty::Name(name.into()))
    }

    pub fn name(&mut self, name: &str) -> NodeId {
        self.b.expr(Expr::Name(name.into()))
    }

    pub fn var(&mut self, name: &str) -> NodeId {
        self.b.pat(Pat::Var(name.into()))
    }

    pub fn hole(&mut self, span: Span) -> NodeId {
        self.b.at(span).expr(Expr::Hole(span))
    }

    pub fn call(&mut self, function: &str, arguments: Vec<NodeId>) -> NodeId {
        let function = self.name(function);
        self.b.expr(Expr::Apply {
            function,
            arguments,
        })
    }

    pub fn defined(&mut self, name: &str, params: Vec<NodeId>, body: NodeId) -> NodeId {
        self.b.at(self.block.whole()).decl(Decl::Let {
            name: name.into(),
            params,
            ty: None,
            body,
            rec: false,
        })
    }
}

impl Code<'_> {
    /// The types of the machine but `Phase` and `Completion`.
    pub fn vocabulary(&mut self) -> [NodeId; 5] {
        let machine = self.declared;
        [
            self.union(
                "Event",
                &machine.events.iter().collect::<Vec<_>>(),
                "What a caller may ask of the machine.",
            ),
            self.union(
                "Command",
                &machine.commands.iter().collect::<Vec<_>>(),
                "The work an accepted input asks for, as data.",
            ),
            self.union(
                "Reason",
                &machine.reasons.iter().collect::<Vec<_>>(),
                "Why a rule refuses an input.",
            ),
            self.state(),
            self.view(),
        ]
    }

    pub fn completion(&mut self) -> NodeId {
        let all = self.declared.completions.iter().flat_map(|c| &c.cases);
        self.union("Completion", &all.collect::<Vec<_>>(), COMPLETION)
    }

    /// `type name = cases`, or no value at all when there are none.
    pub fn union(&mut self, name: &str, cases: &[&Case], about: &str) -> NodeId {
        let at = self.around_all(cases.iter().map(|case| case.name.span));
        self.b.at(at);
        if cases.is_empty() {
            let ty = self.ty("Never");
            let alias = self.b.decl(Decl::Alias {
                name: name.into(),
                params: Vec::new(),
                ty,
            });
            return self.b.doc(about, alias);
        }
        let mut constructors = Vec::new();
        for case in cases {
            let fields = (case.fields.iter())
                .map(|&span| self.b.at(span).ty(Ty::Hole(span)))
                .collect();
            constructors.push(Constructor {
                name: self.text(case.name),
                fields,
            });
        }
        let decl = self.adt(at, name, constructors);
        self.b.doc(about, decl)
    }

    /// From the first of the names to the last, in any order: an editor goes
    /// to their clause from a type that it declares.
    pub fn around_all(&self, names: impl Iterator<Item = Span>) -> Span {
        names
            .reduce(|all, one| Span {
                start: all.start.min(one.start),
                end: all.end.max(one.end),
            })
            .unwrap_or_else(|| self.block.whole())
    }

    pub fn adt(&mut self, at: Span, name: &str, cases: Vec<Constructor>) -> NodeId {
        self.b.at(at).decl(Decl::Adt {
            name: name.into(),
            params: Vec::new(),
            cases,
            deriving: Vec::new(),
            unboxed: false,
        })
    }

    fn state(&mut self) -> NodeId {
        let mut fields = vec![self.ty("Phase")];
        if self.declared.data.is_some() {
            let data = self.data_fields();
            fields.push(self.b.at(self.block.whole()).ty(Ty::Record(data)));
        }
        let decl = self.adt(
            self.block.whole(),
            "State",
            vec![Constructor {
                name: MAKE.into(),
                fields,
            }],
        );
        let about = "A state with its data. `initial` and an accepted input make one.";
        self.b.doc(about, decl)
    }

    /// `State$Make phase data`.
    pub fn made(&mut self, phase: NodeId, data: Option<NodeId>) -> NodeId {
        self.call(MAKE, [phase].into_iter().chain(data).collect())
    }

    pub fn fields(&mut self, updates: &[Update]) -> Vec<Field> {
        (updates.iter())
            .map(|update| Field {
                label: self.text(update.label),
                value: self.hole(update.value),
            })
            .collect()
    }

    fn initial(&mut self) -> [NodeId; 2] {
        let phase = self.hole(self.declared.initial.phase);
        self.starting("initial", phase)
    }

    /// `name : State`, the first state, in `phase`.
    pub fn starting(&mut self, name: &str, phase: NodeId) -> [NodeId; 2] {
        let machine = self.declared;
        let ty = self.b.at(self.block.whole()).ty(Ty::Name("State".into()));
        let signature = self.b.decl(Decl::Signature {
            name: name.into(),
            ty,
        });
        let data = machine.data.is_some().then(|| {
            let fields = self.fields(&machine.initial.updates);
            self.b.expr(Expr::Record(fields))
        });
        let body = self.made(phase, data);
        let held = self.defined(name, Vec::new(), body);
        [
            signature,
            self.b.doc("The state a machine starts in.", held),
        ]
    }

    /// `type State$Input = State$Asked Event | State$Done Completion`, with
    /// `State$Told Internal` where the machine has such.
    pub fn either(&mut self) -> NodeId {
        let machine = self.declared;
        let kinds = [
            (ASKED, "Event", true),
            (DONE, "Completion", !machine.completions.is_empty()),
            (TOLD, "Internal", !machine.internal.is_empty()),
        ];
        let cases = (kinds.into_iter().filter(|(.., is)| *is))
            .map(|(name, ty, _)| Constructor {
                name: name.into(),
                fields: vec![self.ty(ty)],
            })
            .collect();
        self.adt(self.block.whole(), EITHER, cases)
    }

    /// The pattern of the input of a rule.
    pub fn input(&mut self, rule: &Rule) -> NodeId {
        let machine = self.declared;
        let input = self.b.at(rule.input.1).pat(Pat::Hole(rule.input.1));
        if machine.completions.is_empty() && machine.internal.is_empty() {
            return input;
        }
        let name = self.text(rule.input.0);
        let is = |cases: &[Case]| cases.iter().any(|c| self.text(c.name) == name);
        let kind = if is(&machine.events) {
            ASKED
        } else if is(&machine.internal) {
            TOLD
        } else {
            DONE
        };
        self.b.pat(Pat::Con {
            name: kind.into(),
            arguments: vec![input],
        })
    }

    /// How many inputs the machine takes.
    pub fn inputs(&self) -> usize {
        let machine = self.declared;
        let completions = machine.completions.iter().map(|c| c.cases.len());
        machine.events.len() + machine.internal.len() + completions.sum::<usize>()
    }

    /// The pattern `State$Make phase data`.
    pub fn taken(&mut self) -> NodeId {
        let mut arguments = vec![self.var(PHASE)];
        if self.declared.data.is_some() {
            arguments.push(self.var(DATA));
        }
        self.b.pat(Pat::Con {
            name: MAKE.into(),
            arguments,
        })
    }

    pub fn observe(&mut self) -> [NodeId; 2] {
        self.b.at(self.block.whole());
        let mut fields = vec![Field {
            label: "phase".into(),
            value: self.name(PHASE),
        }];
        if let Some(data) = &self.declared.data {
            for (label, _) in &data.fields {
                let (record, label) = (self.name(DATA), self.text(*label));
                let value = self.b.expr(Expr::Get {
                    record,
                    label: label.clone(),
                });
                fields.push(Field { label, value });
            }
        }
        let taken = self.taken();
        let body = self.b.expr(Expr::Record(fields));
        let held = self.defined("observe", vec![taken], body);
        let (state, view) = (self.ty("State"), self.ty("View"));
        let ty = self.b.arrow(state, view);
        let name = "observe".into();
        let signature = self.b.decl(Decl::Signature { name, ty });
        [
            signature,
            self.b.doc("What others may see of a state.", held),
        ]
    }

    /// `name : State -> input -> Decision` with `body` over its parameters.
    fn decision(&mut self, name: &str, input: &str, body: NodeId, about: &str) -> [NodeId; 2] {
        self.b.at(self.block.whole());
        let function = self.ty("Machine.Decision");
        let arguments = ["State", "Command", "Reason"].map(|n| self.ty(n)).into();
        let decision = self.b.ty(Ty::Apply {
            function,
            arguments,
        });
        let (state, input) = (self.ty("State"), self.ty(input));
        let decided = self.b.arrow(input, decision);
        let ty = self.b.arrow(state, decided);
        let signature = self.b.decl(Decl::Signature {
            name: name.into(),
            ty,
        });
        let params = [STATE, INPUT].map(|n| self.var(n)).into();
        let held = self.defined(name, params, body);
        [signature, self.b.doc(about, held)]
    }

    pub fn matched(&mut self, scrutinee: NodeId, pattern: NodeId, body: NodeId) -> NodeId {
        let arms = vec![Arm {
            pattern,
            guard: None,
            body,
        }];
        self.b.expr(Expr::Match { scrutinee, arms })
    }

    /// The rules over the state and the input of the function around them.
    fn rules(&mut self) -> NodeId {
        let arms = self.arms();
        self.b.at(self.block.whole());
        let pair = [PHASE, INPUT].map(|n| self.name(n)).into();
        let scrutinee = self.b.expr(Expr::Tuple(pair));
        let mut body = self.b.expr(Expr::Match { scrutinee, arms });
        if let Some(data) = self.declared.data.as_ref().filter(|d| self.reads(d.word)) {
            let (held, word) = (self.name(DATA), self.b.pat(Pat::Hole(data.word)));
            body = self.matched(held, word, body);
        }
        let (state, pattern) = (self.name(STATE), self.taken());
        self.matched(state, pattern, body)
    }

    /// Whether a rule names the shared data: a binding nothing reads would be
    /// a warning.
    fn reads(&self, word: Span) -> bool {
        let name = self.block.text_of(word);
        self.declared.rules.iter().any(|rule| {
            (self.block.tokens.iter())
                .filter(|t| rule.whole.start <= t.span.start && t.span.end <= rule.whole.end)
                .any(|t| self.block.text_of(t.span) == name)
        })
    }

    fn arms(&mut self) -> Vec<Arm> {
        let machine = self.declared;
        let mut arms = Vec::new();
        for rule in &machine.rules {
            let phase = self.of_leaf(rule);
            let input = self.input(rule);
            let pattern = self.b.at(rule.whole).pat(Pat::Tuple(vec![phase, input]));
            let body = self.ruled(rule);
            arms.push(Arm {
                pattern,
                guard: None,
                body,
            });
        }
        self.b.at(self.block.whole());
        for case in &machine.terminal {
            let arguments = (case.fields.iter())
                .map(|_| self.b.pat(Pat::Wildcard))
                .collect();
            let phase = self.b.pat(Pat::Con {
                name: self.text(case.name),
                arguments,
            });
            let any = self.b.pat(Pat::Wildcard);
            let pattern = self.b.pat(Pat::Tuple(vec![phase, any]));
            arms.push(Arm {
                pattern,
                guard: None,
                body: self.refused("Machine.Terminal"),
            });
        }
        // an arm nothing reaches would be a warning in code the user did not write
        let covered = machine.rules.len() == machine.states.len() * self.inputs()
            && machine.rules.iter().all(|rule| rule.is_total(self.block));
        if !covered {
            arms.push(Arm {
                pattern: self.b.pat(Pat::Wildcard),
                guard: None,
                body: self.refused("Machine.Unhandled"),
            });
        }
        arms
    }

    /// The pattern of the state of a rule that holds no others.
    pub fn of_leaf(&mut self, rule: &Rule) -> NodeId {
        if let Some(pattern) = rule.pattern {
            return self.b.at(pattern).pat(Pat::Hole(pattern));
        }
        self.b.at(rule.whole);
        let name = self.text(rule.phase);
        let states = self.declared.states.iter().map(|state| &state.case);
        let fields = (states.filter(|case| self.text(case.name) == name)).map(|c| c.fields.len());
        let arguments = (0..fields.sum()).map(|_| self.b.pat(Pat::Wildcard));
        let arguments = arguments.collect();
        self.b.pat(Pat::Con { name, arguments })
    }

    pub fn refused(&mut self, why: &str) -> NodeId {
        let why = self.name(why);
        self.call("Machine.Rejected", vec![why])
    }

    fn ruled(&mut self, rule: &Rule) -> NodeId {
        let then = match &rule.outcome {
            Outcome::Reject(reason) => {
                let reason = self.hole(*reason);
                self.b.at(rule.whole);
                let denied = self.call("Machine.Denied", vec![reason]);
                self.call("Machine.Rejected", vec![denied])
            }
            Outcome::Accept { next, asks } => {
                let next = self.next(rule, next);
                let commands = self.asked(rule.whole, asks, false);
                self.call("Machine.Accepted", vec![next, commands])
            }
        };
        let Some(guard) = rule.guard else {
            return then;
        };
        let condition = self.hole(guard);
        self.b.at(rule.whole);
        let otherwise = self.refused("Machine.GuardFailed");
        self.b.expr(Expr::If {
            condition,
            then,
            otherwise,
        })
    }

    /// The commands of `asks`, or the events they raise.
    pub fn asked(&mut self, at: Span, asks: &[Ask], raised: bool) -> NodeId {
        let asks = asks.iter().filter(|ask| ask.raised.is_some() == raised);
        let items = asks.map(|ask| self.hole(ask.value)).collect();
        self.b.at(at).expr(Expr::Items(items))
    }

    /// The next state: the very one the rule got when nothing changes.
    fn next(&mut self, rule: &Rule, next: &Next) -> NodeId {
        let (phase, updates) = match next {
            Next::Stay(updates) if updates.is_empty() => {
                return self.b.at(rule.whole).expr(Expr::Name(STATE.into()));
            }
            Next::Stay(updates) => (self.name(PHASE), updates),
            Next::Phase(target) | Next::Again(target) => (self.hole(target.phase), &target.updates),
        };
        let fields = self.fields(updates);
        self.b.at(rule.whole);
        let data = self.declared.data.is_some().then(|| {
            let base = self.name(DATA);
            if fields.is_empty() {
                return base;
            }
            self.b.record_spread(base, fields)
        });
        self.made(phase, data)
    }
}
