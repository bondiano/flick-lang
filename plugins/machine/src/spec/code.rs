//! The code of a spec, one value of the type the package marks:
//!
//! ```text
//! type alias UploadRules = Never
//! let UploadRules$spec =
//!   Machine.Spec.of_model Upload.model [scenarios] ([properties], [fairness]) search
//! ```
//!
//! With `adapter Client.volatile` it is
//! `Machine.Spec.of_system (Upload.model, Client.volatile) …`, and with models
//! for the system:
//!
//! ```text
//! let UploadRules$models = { wire = Channel.bounded { … } }
//! let UploadRules$system = Client.volatile UploadRules$models
//! ```
//!
//! A constructor that the block writes by its own name is one of the module of
//! the machine. An event, a command and a reason are of the module of the
//! system, where there is one. Each condition is tied to the model, which
//! knows the types of what it gets.

use flick_plugin::{Arena, Arm, Block, Builder, Decl, Expr, Field, NodeId, Pat, Span};

use super::temporal::{Action, Formula, Side, Way};
use super::{Clause, Limit, Phase, Reason, Refused, Spec, Step, Value};
use crate::code::Code;

const GIVEN: &str = "Spec$given";

pub fn arena(block: &Block, spec: &Spec) -> Arena {
    let mut code = Code {
        block,
        declared: spec,
        b: Builder::new(block.whole()),
    };
    let [mut scenarios, mut properties, mut fairness] = [Vec::new(), Vec::new(), Vec::new()];
    for (at, clause) in &spec.clauses {
        match clause {
            Clause::Scenario { name, steps } => {
                let steps = steps.iter().filter_map(|(at, step)| code.step(*at, step));
                let steps = steps.collect();
                let name = code.hole(*name);
                let steps = code.b.at(*at).expr(Expr::Items(steps));
                scenarios.push(code.call("Machine.Spec.Scenario", vec![name, steps]));
            }
            Clause::Invariant {
                name,
                params,
                holds,
            } => properties.push(code.property(*at, *name, params, *holds)),
            Clause::Temporal { name, formula } => {
                properties.push(code.temporal(*at, *name, formula));
            }
            Clause::Fairness { strong, action } => fairness.push(code.fair(*at, *strong, action)),
            Clause::Adapter(_) | Clause::Model { .. } | Clause::Explore(_) => {}
        }
    }
    let search = code.search();
    code.b.at(block.whole());
    let model = code.model();
    let [scenarios, properties, fairness] =
        [scenarios, properties, fairness].map(|items| code.b.expr(Expr::Items(items)));
    let properties = code.b.expr(Expr::Tuple(vec![properties, fairness]));
    let mut declared = code.models();
    let (of, subject) = match system(spec) {
        None => ("Machine.Spec.of_model", model),
        Some(named) => {
            let system = if declared.is_empty() {
                code.hole(named)
            } else {
                code.name(&code.system(named))
            };
            code.b.at(block.whole());
            let both = code.b.expr(Expr::Tuple(vec![model, system]));
            ("Machine.Spec.of_system", both)
        }
    };
    let body = code.call(of, vec![subject, scenarios, properties, search]);
    let name = format!("{}$spec", code.text(spec.name));
    let value = code.defined(&name, Vec::new(), body);
    let ty = code.ty("Never");
    let alias = code.b.decl(Decl::Alias {
        name: code.text(spec.name),
        params: Vec::new(),
        ty,
    });
    let about = "The name of a spec. It has no values: `flick spec` reads the block.";
    let named = code.b.doc(about, alias);
    declared.extend([named, value]);
    let root = code.b.group(declared);
    code.b.finish(root)
}

/// The name of the system, when the machine is checked in one.
pub fn system(spec: &Spec) -> Option<Span> {
    match spec.clauses.first() {
        Some((_, Clause::Adapter(named))) => Some(*named),
        _ => None,
    }
}

impl Code<'_, Spec> {
    fn own(&mut self, name: &str) -> NodeId {
        let name = self.of_own(name);
        self.name(&name)
    }

    /// `name` of the module of the system, or of the machine without one.
    pub fn of_own(&self, name: &str) -> String {
        let of = match system(self.declared) {
            None => Some(self.block.text_of(self.declared.machine)),
            Some(named) => (self.block.text_of(named).rsplit_once('.')).map(|(module, _)| module),
        };
        match of {
            Some(module) => format!("{module}.{name}"),
            None => name.to_owned(),
        }
    }

    /// A state of the machine. One inside another is what that one holds.
    fn phase(&mut self, phase: &Phase) -> NodeId {
        let module = self.block.text_of(self.declared.machine).to_owned();
        let parts = module.split('.').count();
        let named = phase.path.iter().take(parts).map(|con| self.text(*con));
        let own = if phase.path.len() > parts && named.eq(module.split('.')) {
            &phase.path[parts..]
        } else {
            &phase.path[..]
        };
        let mut arguments: Vec<_> = phase.arguments.iter().map(|&a| self.hole(a)).collect();
        for con in own.iter().rev() {
            self.b.at(con.span);
            let function = self.name(&format!("{module}.{}", self.text(*con)));
            let made = if arguments.is_empty() {
                function
            } else {
                self.b.expr(Expr::Apply {
                    function,
                    arguments,
                })
            };
            arguments = vec![made];
        }
        arguments.remove(0)
    }

    fn value(&mut self, value: &Value) -> NodeId {
        self.made(value, Self::own)
    }

    fn made(&mut self, value: &Value, name: impl FnOnce(&mut Self, &str) -> NodeId) -> NodeId {
        let Some(con) = value.con else {
            return self.hole(value.whole);
        };
        let arguments: Vec<_> = value.arguments.iter().map(|&a| self.hole(a)).collect();
        self.b.at(con.span);
        let con = self.text(con);
        let function = name(self, &con);
        if arguments.is_empty() {
            return function;
        }
        self.b.at(value.whole);
        self.b.expr(Expr::Apply {
            function,
            arguments,
        })
    }

    pub fn spec(&mut self, name: &str, arguments: Vec<NodeId>) -> NodeId {
        self.call(&format!("Machine.Spec.{name}"), arguments)
    }

    fn step(&mut self, at: Span, step: &Step) -> Option<NodeId> {
        let (name, arguments) = match step {
            Step::Start => return None,
            Step::Send(event, refused) => {
                let event = self.value(event);
                ("Send", vec![event, self.expected(at, refused.as_ref())])
            }
            Step::Complete(command, completion, refused) => {
                let command = self.text(*command);
                let command = self.b.at(at).expr(Expr::Text(command));
                let completion = self.value(completion);
                let expected = self.expected(at, refused.as_ref());
                ("Complete", vec![command, completion, expected])
            }
            Step::Commands(commands) => {
                let mut items = Vec::new();
                for (command, name) in commands {
                    let value = self.value(command);
                    let name = name.map_or_else(String::new, |name| self.text(name));
                    let name = self.b.at(command.whole).expr(Expr::Text(name));
                    items.push(self.spec("Asked", vec![value, name]));
                }
                ("Commands", vec![self.b.at(at).expr(Expr::Items(items))])
            }
            Step::Phase(phase) => ("Phase", vec![self.phase(phase)]),
            Step::Holds(holds, state) => ("Holds", vec![self.condition(at, *holds, *state)]),
        };
        self.b.at(at);
        Some(self.spec(name, arguments))
    }

    /// `fun state -> holds`, with the first `state` of the condition.
    fn condition(&mut self, at: Span, holds: Span, state: Option<Span>) -> NodeId {
        let param = match state {
            Some(state) => self.b.at(state).pat(Pat::Hole(state)),
            None => self.b.at(at).pat(Pat::Wildcard),
        };
        let body = self.hole(holds);
        let params = vec![param];
        let holds = self.b.at(at).expr(Expr::Lambda { params, body });
        self.of("of_state", holds)
    }

    fn model(&mut self) -> NodeId {
        let machine = self.block.text_of(self.declared.machine);
        self.name(&format!("{machine}.model"))
    }

    /// A condition of the model, `of_state` or `of_step`.
    fn of(&mut self, of: &str, holds: NodeId) -> NodeId {
        let model = match system(self.declared) {
            None => self.model(),
            Some(named) => {
                let system = self.name(&self.system(named));
                self.spec("model_of", vec![system])
            }
        };
        self.spec(of, vec![model, holds])
    }

    fn temporal(&mut self, at: Span, name: Span, formula: &Formula) -> NodeId {
        let of = match formula {
            Formula::Always(_) => "Always",
            Formula::Eventually(_) => "Eventually",
            Formula::LeadsTo(..) => "LeadsTo",
        };
        let mut arguments = vec![self.hole(name)];
        arguments.extend(formula.sides().1.into_iter().map(|side| self.side(side)));
        self.b.at(at);
        self.spec(of, arguments)
    }

    fn side(&mut self, side: &Side) -> NodeId {
        let mut ways = Vec::new();
        self.ways(side, &mut ways);
        self.b.at(side.whole).expr(Expr::Items(ways))
    }

    fn ways(&mut self, side: &Side, all: &mut Vec<NodeId>) {
        for way in &side.ways {
            let (of, what) = match way {
                Way::Phase(phase) => ("In", self.phase(phase)),
                Way::Such(holds, state) => ("Such", self.condition(*holds, *holds, *state)),
                Way::Any(side) => {
                    self.ways(side, all);
                    continue;
                }
            };
            all.push(self.spec(of, vec![what]));
        }
    }

    /// `Weak "Deliver _" (fun given -> match given with | Event (Client.Deliver _) -> true | _ -> false)`.
    fn fair(&mut self, at: Span, strong: bool, action: &Action) -> NodeId {
        let (pattern, holds) = match action {
            Action::Such(Value {
                whole, con: None, ..
            }) => (self.b.at(*whole).pat(Pat::Hole(*whole)), None),
            Action::Such(Value {
                whole,
                con: Some(con),
                arguments,
            }) => {
                let holes = arguments.iter();
                let arguments = holes.map(|&hole| self.b.at(hole).pat(Pat::Hole(hole)));
                let arguments = arguments.collect();
                let name = self.of_own(self.block.text_of(con.span));
                let pattern = self.b.at(*whole).pat(Pat::Con { name, arguments });
                (pattern, None)
            }
            Action::Of { service, kind, .. } => {
                let (pattern, holds) = self.chosen(*service, kind.span);
                (pattern, Some(holds))
            }
        };
        let event = self.b.pat(Pat::Con {
            name: "Machine.Spec.Event".into(),
            arguments: vec![pattern],
        });
        let rest = self.b.pat(Pat::Wildcard);
        let holds = holds.unwrap_or_else(|| self.b.expr(Expr::Boolean(true)));
        let other = self.b.expr(Expr::Boolean(false));
        let arms = [(event, holds), (rest, other)].map(|(pattern, body)| Arm {
            pattern,
            guard: None,
            body,
        });
        let scrutinee = self.name(GIVEN);
        let body = self.b.expr(Expr::Match {
            scrutinee,
            arms: arms.into(),
        });
        let params = vec![self.var(GIVEN)];
        let takes = self.b.expr(Expr::Lambda { params, body });
        let words = self.block.text_of(action.whole()).split_whitespace();
        let name = words.collect::<Vec<_>>().join(" ");
        let name = self.b.at(at).expr(Expr::Text(name));
        self.spec(if strong { "Strong" } else { "Weak" }, vec![name, takes])
    }

    fn expected(&mut self, at: Span, refused: Option<&Refused>) -> NodeId {
        self.b.at(at);
        match refused.map(|refused| &refused.reason) {
            None => self.name("Machine.Spec.Taken"),
            Some(None) => self.name("Machine.Spec.Refused"),
            Some(Some(Reason::Machine(reason))) => {
                let reason = self.text(*reason);
                self.name(&format!("Machine.Spec.{reason}"))
            }
            Some(Some(Reason::Denied(reason))) => {
                let reason = self.value(reason);
                self.b.at(at);
                self.spec("Denied", vec![reason])
            }
        }
    }

    fn property(&mut self, at: Span, name: Span, params: &[Span], holds: Span) -> NodeId {
        let name = self.hole(name);
        let always = params.len() == 1;
        let mut params: Vec<NodeId> = params.iter().map(|&p| self.param(p, holds)).collect();
        self.b.at(at);
        if params.len() == 3 {
            params.push(self.b.pat(Pat::Wildcard));
        }
        let body = self.hole(holds);
        let holds = self.b.at(at).expr(Expr::Lambda { params, body });
        if !always {
            let function = self.of("of_step", holds);
            let holds = self.around(function);
            return self.spec("Each", vec![name, holds]);
        }
        let holds = self.of("of_state", holds);
        let holds = self.spec("Such", vec![holds]);
        let holds = self.b.expr(Expr::Items(vec![holds]));
        self.spec("Always", vec![name, holds])
    }

    /// `fun a b c d -> function a b c d`. A machine without completions leaves
    /// their type open. It stays general in a function that is written, but
    /// not in one that a call gives.
    fn around(&mut self, function: NodeId) -> NodeId {
        let names = ["before", "input", "after", "commands"].map(|name| format!("Spec${name}"));
        let arguments = names.iter().map(|name| self.name(name)).collect();
        let body = self.b.expr(Expr::Apply {
            function,
            arguments,
        });
        let params = names.iter().map(|name| self.var(name)).collect();
        self.b.expr(Expr::Lambda { params, body })
    }

    /// The name the user gives a value, or none when the condition does not
    /// read it: a binding nothing reads would be a warning.
    fn param(&mut self, name: Span, holds: Span) -> NodeId {
        let inside = |span: Span, token: Span| span.start <= token.start && token.end <= span.end;
        let mut tokens = self.block.tokens.iter().map(|t| t.span);
        let word = self.block.text_of(name);
        let one = tokens.clone().any(|token| token == name);
        let read = tokens.any(|t| inside(holds, t) && self.block.text_of(t) == word);
        let pat = if one && !read {
            Pat::Wildcard
        } else {
            Pat::Hole(name)
        };
        self.b.at(name).pat(pat)
    }

    fn search(&mut self) -> NodeId {
        let spec = self.declared;
        let limits = spec.clauses.iter().find_map(|(_, clause)| match clause {
            Clause::Explore(limits) => Some(limits.as_slice()),
            _ => None,
        });
        let limits = limits.unwrap_or_default();
        let (mut depth, mut states) = (None, None);
        let mut domains = Vec::new();
        for (at, limit) in limits {
            match limit {
                Limit::Depth(value) => depth = Some(self.some(*value)),
                Limit::States(value) => states = Some(self.some(*value)),
                Limit::Domain {
                    input,
                    field,
                    values,
                } => {
                    let texts = [*input, *field].map(|token| self.text(token));
                    let values = self.hole(*values);
                    self.b.at(*at);
                    let typed = self.typed(&texts);
                    let [input, field] = texts.map(|text| self.b.expr(Expr::Text(text)));
                    domains.push(self.spec("domain", vec![input, field, values, typed]));
                }
            }
        }
        self.b.at(self.block.whole());
        let mut all = self.b.expr(Expr::Unit);
        for domain in domains.into_iter().rev() {
            all = self.b.expr(Expr::Tuple(vec![domain, all]));
        }
        let [depth, states] = [depth, states].map(|limit| match limit {
            Some(limit) => limit,
            None => self.name("None"),
        });
        let fields = [("depth", depth), ("states", states), ("domains", all)];
        let fields = fields.map(|(label, value)| Field {
            label: label.into(),
            value,
        });
        let record = self.b.expr(Expr::Record(fields.into()));
        self.spec("Search", vec![record])
    }

    fn some(&mut self, value: Span) -> NodeId {
        let value = self.hole(value);
        self.call("Some", vec![value])
    }

    /// `fun given -> (Upload.Append given, given.count)`.
    fn typed(&mut self, [input, field]: &[String; 2]) -> NodeId {
        let (function, given) = (self.own(input), self.name(GIVEN));
        let made = self.b.expr(Expr::Apply {
            function,
            arguments: vec![given],
        });
        let record = self.name(GIVEN);
        let held = self.b.expr(Expr::Get {
            record,
            label: field.clone(),
        });
        let body = self.b.expr(Expr::Tuple(vec![made, held]));
        let params = vec![self.var(GIVEN)];
        self.b.expr(Expr::Lambda { params, body })
    }
}
