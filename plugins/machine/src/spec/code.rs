//! The code of a spec, one value of the type the package marks:
//!
//! ```text
//! type alias UploadRules = Never
//! let UploadRules$spec =
//!   Machine.Spec.of_model Upload.model [scenarios] [properties] search
//! ```
//!
//! A constructor of the machine that the block writes by its own name is one
//! of the machine's module. The model comes first, so that the conditions
//! after it know the types of what they get.

use flick_plugin::{Arena, Block, Builder, Decl, Expr, Field, NodeId, Pat, Span};

use super::{Clause, Limit, Reason, Refused, Spec, Step, Value};
use crate::code::Code;

const GIVEN: &str = "Spec$given";

pub fn arena(block: &Block, spec: &Spec) -> Arena {
    let mut code = Code {
        block,
        declared: spec,
        b: Builder::new(block.whole()),
    };
    let (mut scenarios, mut properties) = (Vec::new(), Vec::new());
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
            Clause::Explore(_) => {}
        }
    }
    let search = code.search();
    code.b.at(block.whole());
    let model = code.name(&format!("{}.model", block.text_of(spec.machine)));
    let [scenarios, properties] =
        [scenarios, properties].map(|items| code.b.expr(Expr::Items(items)));
    let arguments = vec![model, scenarios, properties, search];
    let body = code.call("Machine.Spec.of_model", arguments);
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
    let root = code.b.group(vec![named, value]);
    code.b.finish(root)
}

impl Code<'_, Spec> {
    /// `name` of the module of the machine.
    fn own(&mut self, name: &str) -> NodeId {
        let module = self.block.text_of(self.declared.machine);
        self.name(&format!("{module}.{name}"))
    }

    fn value(&mut self, value: &Value) -> NodeId {
        let Some(con) = value.con else {
            return self.hole(value.whole);
        };
        let con = self.text(con);
        if value.arguments.is_empty() {
            self.b.at(value.whole);
            return self.own(&con);
        }
        let arguments = value.arguments.iter().map(|&a| self.hole(a)).collect();
        self.b.at(value.whole);
        let function = self.own(&con);
        self.b.expr(Expr::Apply {
            function,
            arguments,
        })
    }

    fn spec(&mut self, name: &str, arguments: Vec<NodeId>) -> NodeId {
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
            Step::Phase(phase) => ("Phase", vec![self.value(phase)]),
            Step::Holds(holds, state) => {
                let param = match state {
                    Some(state) => self.b.at(*state).pat(Pat::Hole(*state)),
                    None => self.b.at(at).pat(Pat::Wildcard),
                };
                let body = self.hole(*holds);
                let holds = self.b.at(at).expr(Expr::Lambda {
                    params: vec![param],
                    body,
                });
                ("Holds", vec![holds])
            }
        };
        self.b.at(at);
        Some(self.spec(name, arguments))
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
        self.spec(if always { "Always" } else { "Each" }, vec![name, holds])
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
