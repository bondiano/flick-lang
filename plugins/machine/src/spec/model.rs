//! What the system of a spec gets for the services it calls, as `model Wire =
//! Channel.bounded { … }`: a field of the one record that the adapter takes,
//! by the name of the service.

use std::collections::BTreeSet;

use flick_plugin::{Block, Compiler, Expr, Field, NodeId, Pat, Span, Token, TokenKind};

use super::code::system;
use super::temporal::Action;
use super::{Clause, Spec};
use crate::code::Code;
use crate::part::{Part, Read, refuse};

const CHOICE: &str = "Spec$choice";
const USAGE: &str = "expected a service and its model, as `model Wire = Channel.bounded { … }`";

pub fn model(part: Part<'_>, compiler: &mut dyn Compiler) -> Read<Clause> {
    let (service, value) = part.split_at("=");
    let (Some(at), Some(value)) = (service.span(), value.after("=")) else {
        return refuse(USAGE, part.here());
    };
    if path(service, TokenKind::Con).is_none() {
        return refuse(USAGE, at);
    }
    Ok(Clause::Model {
        service: at,
        value: value.expr("a model", compiler)?,
    })
}

/// The last name of a path like `Host.Clock`, when it is of this kind.
pub fn path(part: Part<'_>, last: TokenKind) -> Option<Token> {
    let (end, before) = part.tokens.split_last()?;
    let (before, rest) = before.as_chunks::<2>();
    let named =
        (before.iter()).all(|[con, dot]| con.kind == TokenKind::Con && part.text(*dot) == ".");
    (named && rest.is_empty() && end.kind == last).then_some(*end)
}

/// The last name of a service.
pub fn name(block: &Block, service: Span) -> &str {
    let path = block.text_of(service);
    path.rsplit('.').next().unwrap_or(path).trim()
}

/// The field with the model of a service: `http_client` for `HttpClient`.
pub fn field(block: &Block, service: Span) -> String {
    let mut field = String::new();
    for c in name(block, service).chars() {
        if c.is_uppercase() && field.ends_with(|c: char| c != '_') {
            field.push('_');
        }
        field.extend(c.to_lowercase());
    }
    field
}

/// The models are for the one system, each by a name of its own, and what is
/// said of a service is of one that has a model.
pub fn agree(block: &Block, clauses: &[(Span, Clause)]) -> Read<()> {
    let adapted = matches!(clauses.first(), Some((_, Clause::Adapter(_))));
    let mut fields = BTreeSet::new();
    for (at, clause) in clauses {
        if let Clause::Model { service, .. } = clause {
            if !adapted {
                let message = "a `model` is for the system that `adapter` names";
                return refuse(message, *at);
            }
            let field = field(block, *service);
            if fields.contains(&field) {
                return refuse(format!("the spec already has a model `{field}`"), *service);
            }
            fields.insert(field);
        }
    }
    for (_, clause) in clauses {
        if let Clause::Fairness {
            action: Action::Of { service, .. },
            ..
        } = clause
            && !fields.contains(&field(block, *service))
        {
            let of = block.text_of(*service);
            return refuse(format!("the spec has no `model {of} = …`"), *service);
        }
    }
    Ok(())
}

impl Code<'_, Spec> {
    /// The models and the system that takes them, or none without models.
    pub fn models(&mut self) -> Vec<NodeId> {
        let mut fields = Vec::new();
        for (_, clause) in &self.declared.clauses {
            if let Clause::Model { service, value } = clause {
                let label = field(self.block, *service);
                let value = self.hole(*value);
                fields.push(Field { label, value });
            }
        }
        let Some(named) = system(self.declared).filter(|_| !fields.is_empty()) else {
            return Vec::new();
        };
        let [models, made] = ["models", "system"].map(|what| self.generated(what));
        self.b.at(self.block.whole());
        let record = self.b.expr(Expr::Record(fields));
        let record = self.defined(&models, Vec::new(), record);
        let function = self.hole(named);
        let arguments = vec![self.name(&models)];
        let system = self.b.at(named).expr(Expr::Apply {
            function,
            arguments,
        });
        vec![record, self.defined(&made, Vec::new(), system)]
    }

    fn generated(&self, what: &str) -> String {
        format!("{}${what}", self.text(self.declared.name))
    }

    /// The name of the system `named` with its models.
    pub fn system(&self, named: Span) -> String {
        let clauses = &self.declared.clauses;
        if (clauses.iter()).any(|(_, clause)| matches!(clause, Clause::Model { .. })) {
            self.generated("system")
        } else {
            self.block.text_of(named).to_owned()
        }
    }

    /// `Client.Wire choice` and `(Machine.Spec.actions_of models.wire).deliver
    /// choice`: the action of the system with a choice of the service.
    pub fn chosen(&mut self, service: Span, kind: Span) -> (NodeId, NodeId) {
        self.b.at(service);
        let arguments = vec![self.var(CHOICE)];
        let name = self.of_own(name(self.block, service));
        let pattern = self.b.pat(Pat::Con { name, arguments });
        let record = self.name(&self.generated("models"));
        let label = field(self.block, service);
        let model = self.b.expr(Expr::Get { record, label });
        let record = self.spec("actions_of", vec![model]);
        let label = self.block.text_of(kind).to_owned();
        let function = self.b.at(kind).expr(Expr::Get { record, label });
        let arguments = vec![self.name(CHOICE)];
        let holds = self.b.expr(Expr::Apply {
            function,
            arguments,
        });
        (pattern, holds)
    }
}
