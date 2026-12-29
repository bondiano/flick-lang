//! What code requires, what it uses and who is affected by it, from the
//! queries behind `flick agent context`.

use std::sync::Arc;

use flick_core::ide::Ide;
use flick_core::ide::context::{ContextOptions, Graph, Name};
use flick_core::project::Analyzed;
use serde::Serialize;
use serde_json::{Value, json};

use super::answer::{Found, Question, Refusal};
use super::questions::LIMIT;
use super::target::{Target, invalid};
use super::tools::Arguments;
use crate::commands::agent::missed;

/// The module a question is about, the declaration there and what the
/// queries read.
struct Subject<'a> {
    ide: Ide<'a>,
    graph: Graph,
    module: &'a Analyzed,
    name: Option<Name>,
}

fn subject(target: &Target) -> Option<Subject<'_>> {
    let snapshot = &target.snapshot;
    // finding the target may have read other projects since
    snapshot.enter();
    let ide = Ide {
        analysis: &snapshot.analysis,
        sources: &snapshot.sources,
    };
    let module = snapshot.analysis.by_file(target.file)?;
    let name = ide.declaration_at(module, target.at);
    let graph = Graph::of(&ide);
    Some(Subject {
        ide,
        graph,
        module,
        name,
    })
}

impl Question<'_> {
    /// `payload` about `target` with its paths as the other tools show them.
    fn shown(&self, target: &Target, payload: &impl Serialize) -> Value {
        let mut payload = json!(payload);
        self.position(&target.snapshot, &mut payload);
        payload
    }

    /// What `answer` says of the declaration `asked` selects.
    fn declared(
        &self,
        target: &Target,
        answer: impl FnOnce(&Subject<'_>, &Name) -> Value,
    ) -> Result<Value, Refusal> {
        let subject = subject(target);
        let answered = (subject.as_ref()).and_then(|s| Some(answer(s, s.name.as_ref()?)));
        answered.ok_or_else(|| self.nothing(target))
    }

    /// The payload of `flick agent --json context`.
    pub fn context(&mut self, asked: &Arguments) -> Result<Found, Refusal> {
        let target = match (&asked.path, &asked.symbol) {
            (Some(path), None) => self.module(path)?,
            (_, Some(_)) => self.target(asked)?,
            (None, None) => {
                return Err(invalid("give `path`, `symbol` or both".to_owned()).into());
            }
        };
        let Some(subject) = subject(&target) else {
            return Err(self.nothing(&target));
        };
        let symbol = match (&asked.symbol, &subject.name) {
            (None, _) => None,
            (Some(_), Some(name)) => Some(name.name.replace('$', ".")),
            (Some(_), None) => return Err(self.nothing(&target)),
        };
        let options = ContextOptions {
            symbol: symbol.as_deref(),
            depth: asked.depth.unwrap_or(usize::from(symbol.is_some())),
            limit: asked.limit.unwrap_or(LIMIT),
        };
        let context =
            (subject.ide.context(&subject.graph, subject.module, options)).map_err(|miss| {
                let symbol = symbol.as_deref().unwrap_or_default();
                missed("declaration of the module", symbol, miss)
            })?;
        let payload = self.shown(&target, &context);
        Ok(if context.partial {
            self.about(&target, payload)
        } else {
            payload.into()
        })
    }

    pub fn effects(&mut self, asked: &Arguments) -> Result<Found, Refusal> {
        let target = self.target(asked)?;
        let limit = asked.limit.unwrap_or(LIMIT);
        let payload = self.declared(&target, |s, name| {
            self.shown(&target, &s.ide.effects(&s.graph, name, limit))
        })?;
        Ok(self.about(&target, payload))
    }

    pub fn dependencies(&mut self, asked: &Arguments) -> Result<Found, Refusal> {
        let target = self.target(asked)?;
        let depth = asked.depth.unwrap_or(1);
        let limit = asked.limit.unwrap_or(LIMIT);
        let payload = self.declared(&target, |s, name| {
            self.shown(&target, &s.ide.dependencies(&s.graph, name, depth, limit))
        })?;
        Ok(self.about(&target, payload))
    }

    pub fn impact(&mut self, asked: &Arguments) -> Result<Found, Refusal> {
        let target = self.target(asked)?;
        let depth = asked.depth.unwrap_or(usize::MAX);
        let limit = asked.limit.unwrap_or(LIMIT);
        let mut payload = self.declared(&target, |s, name| {
            self.shown(&target, &s.ide.impact(&s.graph, name, depth, limit))
        })?;
        // one analysis is of one project: the others may use it too
        let others: Vec<String> = (self.session.projects().iter())
            .filter(|dir| **dir != target.snapshot.root)
            .map(|dir| match self.paths.shown(dir) {
                here if here.is_empty() => ".".to_owned(),
                dir => dir,
            })
            .collect();
        payload["projects-not-searched"] = others.into();
        Ok(self.across(&[Arc::clone(&target.snapshot)], payload))
    }
}
