//! The functions a program calls, and the machine as one value.

use flick_plugin::{Decl, Expr, Field, NodeId, Pat, Ty};

use super::ENTER;
use super::rules::SELECT;
use crate::code::{ASKED, COMPLETE, Code, DATA, DONE, EITHER, INPUT, MAKE, STATE, STEP, TOLD};
use crate::read::Limits;

const INSIDE: &str = "State$inside";
const SETTLED: &str = "State$settled";
const FIRST: &str = "State$first";
const START: &str = "State$start";
const MOVE: &str = "State$move";
const CHART: &str = "State$chart";

impl Code<'_> {
    pub fn input_type(&mut self) -> NodeId {
        let name = if self.wraps() { EITHER } else { "Event" };
        self.ty(name)
    }

    /// `name : State -> input -> result`, with `body` over its parameters.
    pub fn over(&mut self, name: &str, input: NodeId, result: NodeId, body: NodeId) -> [NodeId; 2] {
        let state = self.ty("State");
        let decided = self.b.arrow(input, result);
        let ty = self.b.arrow(state, decided);
        let params = [STATE, INPUT].map(|n| self.var(n)).into();
        [self.signed(name, ty), self.defined(name, params, body)]
    }

    fn signed(&mut self, name: &str, ty: NodeId) -> NodeId {
        self.b.decl(Decl::Signature {
            name: name.into(),
            ty,
        })
    }

    /// `State$select state (wrap input)`.
    fn selected(&mut self, wrap: Option<&str>) -> NodeId {
        let input = self.name(INPUT);
        let input = match wrap.filter(|_| self.wraps()) {
            Some(wrap) => self.call(wrap, vec![input]),
            None => input,
        };
        let state = self.name(STATE);
        self.call(SELECT, vec![state, input])
    }

    /// `let State$inside = { queue = 2; microsteps = 3; tell = fun … }`.
    pub fn inside(&mut self) -> NodeId {
        self.b.at(self.block.whole());
        let Limits { queue, microsteps } = (self.declared.limits.as_ref()).map_or(
            Limits {
                queue: 1,
                microsteps: 1,
            },
            |(limits, _)| *limits,
        );
        let tell = self.telling(TOLD);
        // both are at most a hundred
        #[allow(clippy::cast_precision_loss)]
        let [queue, microsteps] = [queue, microsteps].map(|n| self.b.expr(Expr::Number(n as f64)));
        let fields = [("queue", queue), ("microsteps", microsteps), ("tell", tell)];
        let body = self.recorded(fields.into());
        self.defined(INSIDE, Vec::new(), body)
    }

    /// `fun state input -> State$select state (wrap input)`.
    fn telling(&mut self, wrap: &str) -> NodeId {
        let params = [STATE, INPUT].map(|n| self.var(n)).into();
        let body = self.selected(Some(wrap));
        self.b.expr(Expr::Lambda { params, body })
    }

    fn recorded(&mut self, fields: Vec<(&str, NodeId)>) -> NodeId {
        let fields = (fields.into_iter())
            .map(|(label, value)| Field {
                label: label.into(),
                value,
            })
            .collect();
        self.b.expr(Expr::Record(fields))
    }

    /// `let State$settled move = Machine.settle State$inside move`.
    pub fn settled(&mut self) -> NodeId {
        let arguments = [INSIDE, MOVE].map(|n| self.name(n)).into();
        let body = self.call("Machine.settle", arguments);
        let params = vec![self.var(MOVE)];
        self.defined(SETTLED, params, body)
    }

    /// The first state; whether it is `start`, with the commands of entering
    /// it, and not `initial`.
    pub fn start(&mut self, decls: &mut Vec<NodeId>) -> bool {
        let machine = self.declared;
        let initial = &machine.initial;
        let name = self.text(initial.name);
        let path = (machine.place(self.block, &name)).map_or_else(Vec::new, |place| {
            machine.entered(self.block, machine.path(place))
        });
        let phase = self.phase_of(initial);
        let ways = vec![(path.clone(), path)];
        let [commands, raised] = [false, true].map(|raised| {
            self.b.at(self.block.whole());
            self.work(ENTER, &ways, raised, DATA)
        });
        let asks = commands.is_some() || raised.is_some();
        let [signature, held] = self.starting(if asks { FIRST } else { "initial" }, phase);
        decls.push(signature);
        decls.push(held);
        self.b.at(self.block.whole());
        let first = if asks { FIRST } else { "initial" };
        if !machine.internal.is_empty() || asks {
            let commands = commands.unwrap_or_else(|| self.b.expr(Expr::Items(Vec::new())));
            let state = self.name(first);
            let decision = self.call("Machine.Accepted", vec![state, commands]);
            let mut body = self.moved(decision, raised);
            if asks && machine.data.is_some() {
                let arguments = vec![self.b.pat(Pat::Wildcard), self.var(DATA)];
                let made = self.b.pat(Pat::Con {
                    name: MAKE.into(),
                    arguments,
                });
                let state = self.name(first);
                body = self.matched(state, made, body);
            }
            let ty = self.move_type();
            decls.push(self.signed(START, ty));
            decls.push(self.defined(START, Vec::new(), body));
        }
        if !asks {
            return false;
        }
        let moved = self.name(START);
        let settled = if machine.internal.is_empty() {
            let decision = self.call("Machine.decided", vec![moved]);
            self.call("Ok", vec![decision])
        } else {
            self.call(SETTLED, vec![moved])
        };
        let state = self.name(FIRST);
        let body = self.call("Machine.started", vec![state, settled]);
        let state = self.ty("State");
        let command = self.applied("List", &["Command"]);
        let ty = self.b.ty(Ty::Record(
            [("state", state), ("commands", command)]
                .map(|(label, value)| Field {
                    label: label.into(),
                    value,
                })
                .into(),
        ));
        decls.push(self.signed("start", ty));
        let held = self.defined("start", Vec::new(), body);
        let about = "The state a machine starts in, with the commands it asks for then.";
        decls.push(self.b.doc(about, held));
        true
    }

    /// `step` and `complete`, or `try_step` and `try_complete` when an input
    /// may end in a fault.
    pub fn steps(&mut self, sure: bool, decls: &mut Vec<NodeId>) {
        let machine = self.declared;
        let told = !machine.internal.is_empty();
        let mut kinds = vec![("step", "Event", ASKED, STEP)];
        if !machine.completions.is_empty() {
            kinds.push(("complete", "Completion", DONE, COMPLETE));
        }
        for (name, input, wrap, about) in kinds {
            self.b.at(self.block.whole());
            let selected = self.selected(Some(wrap));
            let mut body = if told {
                self.call(SETTLED, vec![selected])
            } else {
                self.call("Machine.decided", vec![selected])
            };
            let mut result = self.applied("Machine.Decision", &["State", "Command", "Reason"]);
            let mut name = name.to_owned();
            let mut about = about.to_owned();
            if told && sure {
                body = self.call("Machine.sure", vec![body]);
            } else if told {
                name = format!("try_{name}");
                about.push_str(" An `Err` says why the internal events came to no end: no state and no command of that input counts.");
                let function = self.ty("Result");
                let fault = self.ty("Machine.Fault");
                result = self.b.ty(Ty::Apply {
                    function,
                    arguments: vec![fault, result],
                });
            }
            let input = self.ty(input);
            let [signature, held] = self.over(&name, input, result, body);
            decls.push(signature);
            decls.push(self.b.doc(&about, held));
        }
    }

    /// The type of the reasons of `model`.
    pub fn reason(&mut self, sure: bool) -> NodeId {
        if sure {
            return self.ty("Reason");
        }
        self.applied("Machine.Stopped", &["Reason"])
    }

    /// `fun state input -> Machine.or_stopped (try_step state input)`, or the
    /// name of the function when it gives a decision itself.
    pub fn deciding(&mut self, name: &str, sure: bool) -> NodeId {
        if sure {
            return self.name(name);
        }
        let params = [STATE, INPUT].map(|n| self.var(n)).into();
        let arguments = [STATE, INPUT].map(|n| self.name(n)).into();
        let tried = self.call(&format!("try_{name}"), arguments);
        let body = self.call("Machine.or_stopped", vec![tried]);
        self.b.expr(Expr::Lambda { params, body })
    }

    /// The rules one by one, for the tools that show what is inside a step.
    pub fn for_tools(&mut self) -> [NodeId; 2] {
        self.b.at(self.block.whole());
        let settles = !self.declared.completions.is_empty();
        let completion = if settles { "Completion" } else { "Never" };
        let arguments = [
            "State", "Event", completion, "Internal", "Command", "Reason",
        ];
        let ty = self.applied("Machine.Chart", &arguments);
        let start = self.name(START);
        let ask = self.telling(ASKED);
        let report = if settles {
            self.telling(DONE)
        } else {
            let params = (0..2).map(|_| self.b.pat(Pat::Wildcard)).collect();
            let refused = self.refused("Machine.Unhandled");
            let body = self.call("Machine.Passed", vec![refused]);
            self.b.expr(Expr::Lambda { params, body })
        };
        let inside = self.name(INSIDE);
        let parts = [
            ("start", start),
            ("ask", ask),
            ("report", report),
            ("inside", inside),
        ];
        let parts = self.recorded(parts.into());
        let body = self.call("Machine.chart", vec![parts]);
        [
            self.signed(CHART, ty),
            self.defined(CHART, Vec::new(), body),
        ]
    }
}
