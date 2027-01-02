//! What a machine gives to code that is written for any machine: `View`,
//! `model`, and `paths`, the requests its rules accept with the states each
//! one leads between.

use flick_plugin::{Arm, Decl, Expr, Field, NodeId, Pat, Ty, snake};

use crate::code::{Code, MAKE, PHASE};
use crate::part::Case;
use crate::read::{Machine, Next, Outcome, Rule};

/// The function that tells whether a state is the one a path starts from.
const AT: &str = "State$at";
/// The machine as the tools that check one read it.
const MACHINE: &str = "State$machine";
const COMPLETED: &str = "State$completed";
/// What a caller puts in an event.
const GIVEN: &str = "State$given";

impl Code<'_> {
    /// The fields of `data`, with the types of the user.
    pub fn data_fields(&mut self) -> Vec<Field> {
        let fields = self.declared.data.iter().flat_map(|data| &data.fields);
        fields
            .map(|&(label, ty)| Field {
                label: self.text(label),
                value: self.b.at(ty).ty(Ty::Hole(ty)),
            })
            .collect()
    }

    pub fn view(&mut self) -> NodeId {
        self.b.at(self.block.whole());
        let mut fields = vec![Field {
            label: "phase".into(),
            value: self.ty("Phase"),
        }];
        fields.extend(self.data_fields());
        let ty = self.b.at(self.block.whole()).ty(Ty::Record(fields));
        let view = self.alias("View", Vec::new(), ty);
        self.b.doc("What `observe` gives of a state.", view)
    }

    /// The functions of the machine as one value.
    pub fn model(&mut self) -> [NodeId; 2] {
        self.model_of(false, true)
    }

    /// The same for one that `starts` with commands, and one that is not
    /// `sure` to decide every input.
    pub fn model_of(&mut self, starts: bool, sure: bool) -> [NodeId; 2] {
        self.b.at(self.block.whole());
        let function = self.ty("Machine.Model");
        let mut arguments = ["State", "Event", "Command", "Reason", "View"].map(|n| self.ty(n));
        arguments[3] = self.reason(sure);
        let ty = self.b.ty(Ty::Apply {
            function,
            arguments: arguments.into(),
        });
        let signature = self.b.decl(Decl::Signature {
            name: "model".into(),
            ty,
        });
        let (make, mut parts) = if starts {
            let first = [("initial", "state"), ("asked", "commands")];
            let first = first.map(|(part, label)| (part, self.of_start(label)));
            ("Machine.make_started", first.to_vec())
        } else {
            ("Machine.make", vec![("initial", self.name("initial"))])
        };
        parts.push(("step", self.deciding("step", sure)));
        parts.push(("observe", self.name("observe")));
        let parts = parts.into_iter().map(|(label, value)| Field {
            label: label.into(),
            value,
        });
        let parts = self.b.expr(Expr::Record(parts.collect()));
        let body = self.call(make, vec![parts]);
        let held = self.defined("model", Vec::new(), body);
        [
            signature,
            self.b.doc("The machine for code that takes any.", held),
        ]
    }

    /// `start.state` or `start.commands`.
    fn of_start(&mut self, label: &str) -> NodeId {
        let record = self.name("start");
        self.b.expr(Expr::Get {
            record,
            label: label.into(),
        })
    }

    /// The machine with what its module may keep to itself.
    pub fn checked(&mut self, sure: bool) -> [NodeId; 2] {
        self.b.at(self.block.whole());
        let machine = self.declared;
        let settled = !machine.completions.is_empty();
        let completion = if settled { "Completion" } else { "Never" };
        let function = self.ty("Machine.Checked");
        let mut arguments =
            ["State", "Event", completion, "Command", "Reason", "View"].map(|n| self.ty(n));
        arguments[4] = self.reason(sure);
        let ty = self.b.ty(Ty::Apply {
            function,
            arguments: arguments.into(),
        });
        let signature = self.b.decl(Decl::Signature {
            name: MACHINE.into(),
            ty,
        });
        let mut parts = vec![("model", self.name("model"))];
        if settled {
            parts.push(("complete", self.deciding("complete", sure)));
            parts.push(("settles", self.settles()));
        }
        parts.push(("publish", self.b.expr(Expr::Boolean(machine.publish))));
        let parts = (parts.into_iter())
            .map(|(label, value)| Field {
                label: label.into(),
                value,
            })
            .collect();
        let parts = self.b.expr(Expr::Record(parts));
        let make = if settled {
            "Machine.checked_completions"
        } else {
            "Machine.checked"
        };
        let body = self.call(make, vec![parts]);
        [signature, self.defined(MACHINE, Vec::new(), body)]
    }

    /// `fun completed -> match completed with | CommitConfirmed -> "Commit" …`.
    fn settles(&mut self) -> NodeId {
        let machine = self.declared;
        let mut arms = Vec::new();
        for completion in &machine.completions {
            let command = self.text(completion.command);
            for case in &completion.cases {
                let fields = case.fields.iter().map(|_| self.b.pat(Pat::Wildcard));
                let arguments = fields.collect();
                let pattern = self.b.pat(Pat::Con {
                    name: self.text(case.name),
                    arguments,
                });
                arms.push(Arm {
                    pattern,
                    guard: None,
                    body: self.b.expr(Expr::Text(command.clone())),
                });
            }
        }
        let (params, scrutinee) = (vec![self.var(COMPLETED)], self.name(COMPLETED));
        let body = self.b.expr(Expr::Match { scrutinee, arms });
        self.b.expr(Expr::Lambda { params, body })
    }

    /// A request for each rule that accepts an event, by the names of its
    /// state and its event.
    pub fn paths(&mut self) -> Vec<NodeId> {
        self.b.at(self.block.whole());
        let mut decls = vec![self.path_type()];
        let mut requests = Vec::new();
        let machine = self.declared;
        for state in machine.states.iter().map(|state| &state.case) {
            let from = self.text(state.name);
            let accepted: Vec<(&Case, String)> = (machine.rules.iter())
                .filter(|rule| self.text(rule.phase) == from)
                .filter_map(|rule| self.accepted(machine, rule))
                .collect();
            if accepted.is_empty() {
                continue;
            }
            decls.push(self.is_at(state));
            for (event, to) in accepted {
                let name = self.text(event.name);
                let value = self.path(event, &from, &to);
                requests.push((snake(&from), snake(&name), value));
            }
        }
        if requests.is_empty() {
            return Vec::new();
        }
        // `Foo + BarBaz` and `FooBar + Baz`
        let same = |label: &str| {
            let labels = (requests.iter()).filter(|(from, event, _)| {
                label
                    .strip_prefix(from.as_str())
                    .and_then(|l| l.strip_prefix('_'))
                    == Some(event)
            });
            labels.count() > 1
        };
        let fields = (requests.iter())
            .map(|(from, event, value)| {
                let label = format!("{from}_{event}");
                let label = if same(&label) {
                    format!("{from}__{event}")
                } else {
                    label
                };
                Field {
                    label,
                    value: *value,
                }
            })
            .collect();
        let body = self.b.expr(Expr::Record(fields));
        let held = self.defined("paths", Vec::new(), body);
        decls.push(self.b.doc(PATHS, held));
        decls
    }

    /// The event a rule accepts and the state it leads to.
    fn accepted<'m>(&self, machine: &'m Machine, rule: &Rule) -> Option<(&'m Case, String)> {
        let name = self.text(rule.input.0);
        let event = (machine.events.iter()).find(|e| self.text(e.name) == name)?;
        let next = match &rule.outcome {
            Outcome::Accept { next, .. } => next,
            Outcome::Reject(_) => return None,
        };
        let to = match next {
            Next::Stay(_) => rule.phase,
            Next::Phase(target) | Next::Again(target) => target.name,
        };
        Some((event, self.text(to)))
    }

    /// `type alias Path start finish = Machine.Path State Event start finish`.
    fn path_type(&mut self) -> NodeId {
        let function = self.ty("Machine.Path");
        let arguments = ["State", "Event", "start", "finish"]
            .map(|n| self.ty(n))
            .into();
        let ty = self.b.ty(Ty::Apply {
            function,
            arguments,
        });
        let path = self.alias("Path", vec!["start".into(), "finish".into()], ty);
        let about = "Requests that lead from one state to another, each by its name.";
        self.b.doc(about, path)
    }

    /// `let State$atWriting (State$Make phase _) = match phase with …`.
    fn is_at(&mut self, state: &Case) -> NodeId {
        let name = self.text(state.name);
        let mut arguments = vec![self.var(PHASE)];
        if self.declared.data.is_some() {
            arguments.push(self.b.pat(Pat::Wildcard));
        }
        let taken = self.b.pat(Pat::Con {
            name: MAKE.into(),
            arguments,
        });
        let fields = state.fields.iter().map(|_| self.b.pat(Pat::Wildcard));
        let arguments = fields.collect();
        let pattern = self.b.pat(Pat::Con {
            name: name.clone(),
            arguments,
        });
        let other = self.b.pat(Pat::Wildcard);
        let arms = [(pattern, true), (other, false)].map(|(pattern, is)| Arm {
            pattern,
            guard: None,
            body: self.b.expr(Expr::Boolean(is)),
        });
        let scrutinee = self.name(PHASE);
        let body = self.b.expr(Expr::Match {
            scrutinee,
            arms: arms.into(),
        });
        self.defined(&format!("{AT}{name}"), vec![taken], body)
    }

    /// `(Machine.request State$atWriting [Seal] : Path "Writing" "Sealed")`,
    /// or a function of what the event holds, as in
    /// `(fun given -> … : { count : Int } -> Path "Writing" "Writing")`. Its
    /// type names what it takes: a value that hides its constructors may hold
    /// storage, and no caller could say which.
    fn path(&mut self, event: &Case, from: &str, to: &str) -> NodeId {
        let given: Vec<String> = (0..event.fields.len())
            .map(|i| format!("{GIVEN}{i}"))
            .collect();
        let name = self.text(event.name);
        let request = if given.is_empty() {
            self.name(&name)
        } else {
            let arguments = given.iter().map(|g| self.name(g)).collect();
            self.call(&name, arguments)
        };
        let events = self.b.expr(Expr::Items(vec![request]));
        let at = self.name(&format!("{AT}{from}"));
        let expr = self.call("Machine.request", vec![at, events]);
        let function = self.ty("Path");
        let arguments = [from, to].map(|name| self.b.ty(Ty::Text(name.into())));
        let path = self.b.ty(Ty::Apply {
            function,
            arguments: arguments.into(),
        });
        if given.is_empty() {
            return self.b.expr(Expr::Annot { expr, ty: path });
        }
        let params = given.iter().map(|g| self.var(g)).collect();
        let expr = self.b.expr(Expr::Lambda { params, body: expr });
        let ty = (event.fields.iter().rev()).fold(path, |output, &field| {
            let input = self.b.at(field).ty(Ty::Hole(field));
            self.b.at(self.block.whole()).ty(Ty::Function {
                input,
                output,
                services: None,
                errors: None,
            })
        });
        self.b.expr(Expr::Annot { expr, ty })
    }

    fn alias(&mut self, name: &str, params: Vec<String>, ty: NodeId) -> NodeId {
        self.b.decl(Decl::Alias {
            name: name.into(),
            params,
            ty,
        })
    }
}

const PATHS: &str = "The request of each rule that accepts an event. `Machine.then_` joins two where the first ends in the state the second starts from.";
