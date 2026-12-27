//! `:deps`, `:dependents` and `:impact`: the direct edges of one value in
//! both directions, and every definition and committed phrase an edit of
//! it reaches, read from the accepted revision and the committed phrases.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;

use super::Session;
use super::deps::{Graph, Kind, Node, number_of};
use super::inspect::{ResolvedSymbol, phrase_number_of};
use super::reload::first_line_preview;
use super::render::Space;
use crate::diagnostics::Diagnostic;
use crate::iface::{Decl, Export, Namespace};
use crate::types::written;

/// The question a dependency query asks about a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DependencyQuery {
    /// `:deps`: what it uses directly.
    Uses,
    /// `:dependents`: what uses it directly.
    UsedBy,
    /// `:impact`: every definition and phrase an edit of it reaches.
    Impact,
}

impl DependencyQuery {
    /// The command that asks it.
    #[must_use]
    pub const fn command(self) -> &'static str {
        match self {
            Self::Uses => ":deps",
            Self::UsedBy => ":dependents",
            Self::Impact => ":impact",
        }
    }
}

/// Why a name does not resolve to one value.
enum Miss {
    Unknown,
    Refused(String),
}

impl Session {
    /// Answers `query` about the value `name` names in the session's scope.
    /// It reads the accepted revision and the committed phrases and changes
    /// nothing but the sources an error is placed in.
    pub fn dependencies(
        &mut self,
        query: DependencyQuery,
        name: &str,
    ) -> Result<String, Vec<Diagnostic>> {
        let name = name.trim();
        let (module, member) = match self.dependency_target(query, name) {
            Ok(found) => found,
            Err(miss) => {
                let q = self.next_query_id();
                let file = self.sources.add(format!("repl:deps:{q}"), name);
                return Err(vec![match miss {
                    Miss::Unknown => self.unknown_symbol_diagnostic(file, name),
                    Miss::Refused(message) => self.input_error(file, message),
                }]);
            }
        };
        let method = (self.value_export(&module, &member)).is_some_and(|e| e.decl == Decl::Method);
        let graph = self.dependency_graph();
        let target = Node::Def(module, member);
        let mut out = match query {
            DependencyQuery::Uses => self.uses_report(&graph, &target),
            DependencyQuery::UsedBy => self.used_by_report(&graph, &target),
            DependencyQuery::Impact => impact_report(&graph, &target),
        };
        if query != DependencyQuery::Uses {
            unknown_users(&mut out, &graph, &target, method);
        }
        Ok(written(out.trim_end()).into_owned())
    }

    /// The module and name of the value `name` names: the newest session
    /// binding of an unqualified name first, then the focused module's,
    /// then the one loaded module exposing it, then the prelude's.
    fn dependency_target(
        &self,
        query: DependencyQuery,
        name: &str,
    ) -> Result<(String, String), Miss> {
        if name.is_empty() {
            let command = query.command();
            return Err(Miss::Refused(format!("expected a name after `{command}`")));
        }
        if let Some((qualifier, member)) = name.rsplit_once('.') {
            let module = self.resolve_module_name(qualifier);
            return match self.value_export(&module, member) {
                Some(_) => Ok((module, member.to_owned())),
                None => Err(self.not_a_value(name)),
            };
        }
        if let Some((_, module)) = self.scope.names.get(&(Space::Value, name.to_owned())) {
            return Ok((module.clone(), name.to_owned()));
        }
        if let Some(active) = &self.active_module
            && self.value_export(active, name).is_some()
        {
            return Ok((active.clone(), name.to_owned()));
        }
        let mut modules: BTreeSet<String> = (self.loaded_modules.iter())
            .filter(|(_, state)| state.interface.find(Namespace::Value, name).is_some())
            .map(|(module, _)| module.clone())
            .collect();
        if modules.is_empty()
            && let Some(ResolvedSymbol::Exports { entries, .. }) = self.resolve_symbol(name)
        {
            let values = entries.into_iter();
            let values = values.filter(|e| e.export.entity.namespace == Namespace::Value);
            modules.extend(values.map(|e| e.defining_module));
        }
        if modules.len() > 1 {
            let choices: Vec<String> = modules.iter().map(|m| format!("`{m}.{name}`")).collect();
            return Err(Miss::Refused(format!(
                "`{name}` names a value in {} modules; ask for one: {}",
                choices.len(),
                choices.join(", ")
            )));
        }
        match modules.pop_first() {
            Some(module) => Ok((module, name.to_owned())),
            None => Err(self.not_a_value(name)),
        }
    }

    fn not_a_value(&self, name: &str) -> Miss {
        match self.resolve_symbol(name) {
            Some(_) => Miss::Refused(format!(
                "`{name}` is not a value: dependencies are followed between values, \
                 instances and phrases"
            )),
            None => Miss::Unknown,
        }
    }

    fn value_export(&self, module: &str, name: &str) -> Option<&Export> {
        match self.loaded_modules.get(module) {
            Some(state) => state.declarations.find(Namespace::Value, name),
            None => self
                .find_module_interface(module)?
                .find(Namespace::Value, name),
        }
    }

    fn uses_report(&self, graph: &Graph, target: &Node) -> String {
        let shown = label(graph, target);
        let mut out = String::new();
        let Node::Def(module, name) = target else {
            return out;
        };
        match graph.uses.get(target) {
            Some(used) => {
                let used: Vec<&Node> = used.iter().filter(|n| *n != target).collect();
                let whole = phrase_number_of(module)
                    .map_or_else(String::new, |n| format!(" (the whole of <repl:{n}>)"));
                if used.is_empty() {
                    let _ = writeln!(out, "{shown} uses no other definition{whole}.");
                } else {
                    let _ = writeln!(out, "{shown} uses directly{whole}:");
                    self.list(&mut out, graph, used);
                }
            }
            None => {
                let _ = writeln!(out, "{shown}: not followed.");
            }
        }
        let key = (module.clone(), name.clone());
        let unknown = match graph.defs.get(&key).map(|(kind, _)| *kind) {
            Some(Kind::Constrained) => {
                "evidence for its class constraints: each caller chooses the instances".to_owned()
            }
            Some(Kind::Foreign) => "its implementation, which is foreign: outside Flick".to_owned(),
            Some(Kind::Value | Kind::Instance) => return out,
            None if graph.attached.contains(module) => {
                format!("`{module}` is attached from a running process without its source")
            }
            None if graph.uses.contains_key(target) => return out,
            None => format!("`{module}` is not a loaded module: what it uses is not read"),
        };
        let _ = writeln!(out, "unknown: {unknown}");
        out
    }

    fn used_by_report(&self, graph: &Graph, target: &Node) -> String {
        let shown = label(graph, target);
        let users: BTreeSet<Node> = (graph.uses.iter())
            .filter(|(node, used)| *node != target && used.contains(target))
            .map(|(node, _)| as_phrase(node))
            .collect();
        let mut out = String::new();
        if users.is_empty() {
            let _ = writeln!(out, "{shown} is used directly by no definition or phrase.");
        } else {
            let _ = writeln!(out, "{shown} is used directly by:");
            self.list(&mut out, graph, users.iter().collect());
        }
        out
    }

    fn list(&self, out: &mut String, graph: &Graph, nodes: Vec<&Node>) {
        let rows: Vec<(String, Option<String>)> = (nodes.into_iter())
            .map(|node| (label(graph, node), self.location(graph, node)))
            .collect();
        let width = rows
            .iter()
            .map(|(l, _)| l.chars().count())
            .max()
            .unwrap_or(0);
        for (shown, place) in rows {
            match place {
                Some(place) => {
                    let _ = writeln!(out, "  {shown:width$}  {place}");
                }
                None => {
                    let _ = writeln!(out, "  {shown}");
                }
            }
        }
    }

    /// Where `node` is: a project definition's file and line, a phrase's
    /// first line.
    fn location(&self, graph: &Graph, node: &Node) -> Option<String> {
        match node {
            Node::Phrase(n) => {
                let index =
                    (0..self.phrases.len()).find(|&i| number_of(i, &self.phrases[i]) == *n)?;
                let preview = first_line_preview(&self.sources.get(self.phrases[index].input).text);
                (!preview.is_empty()).then_some(preview)
            }
            Node::Def(module, name) => {
                let (_, span) = graph.defs.get(&(module.clone(), name.clone()))?;
                let state = self.loaded_modules.get(module)?;
                let path = self.external_host.as_ref().map_or_else(
                    || state.path.display().to_string(),
                    |host| host.display(&state.path),
                );
                let line = self.sources.get(span.file).line_col(span.start).0 + 1;
                Some(format!("{path}:{line}"))
            }
        }
    }
}

fn impact_report(graph: &Graph, target: &Node) -> String {
    let mut users: BTreeMap<&Node, BTreeSet<&Node>> = BTreeMap::new();
    for (node, used) in &graph.uses {
        for dependency in used {
            users.entry(dependency).or_default().insert(node);
        }
    }
    // breadth first, so each path is a shortest one; sets keep it stable
    let mut via: BTreeMap<&Node, &Node> = BTreeMap::new();
    let mut queue = VecDeque::from([target]);
    while let Some(node) = queue.pop_front() {
        for user in users.get(node).into_iter().flatten() {
            if *user != target && !via.contains_key(user) {
                via.insert(user, node);
                queue.push_back(user);
            }
        }
    }
    let path = |node: &Node| {
        let mut steps = vec![label(graph, node)];
        let mut at = node;
        while let Some(next) = via.get(at) {
            steps.push(label(graph, next));
            at = next;
        }
        (steps.len(), steps.join(" ← "))
    };
    // nearest first, then in the order `:dependents` lists them
    let mut definitions: Vec<(usize, &Node, String)> = Vec::new();
    let mut phrases: Vec<String> = Vec::new();
    for node in via.keys() {
        match node {
            Node::Phrase(_) => phrases.push(path(node).1),
            Node::Def(module, _) if phrase_number_of(module).is_none() => {
                let (steps, line) = path(node);
                definitions.push((steps, node, line));
            }
            Node::Def(..) => {}
        }
    }
    definitions.sort();
    let shown = label(graph, target);
    let mut out = String::new();
    if definitions.is_empty() && phrases.is_empty() {
        let _ = writeln!(
            out,
            "An edit of {shown} reaches no other definition and no phrase."
        );
        return out;
    }
    let _ = writeln!(
        out,
        "An edit of {shown} reaches {} and {}:",
        counted(definitions.len(), "definition"),
        counted(phrases.len(), "session phrase")
    );
    for line in definitions.iter().map(|(_, _, line)| line).chain(&phrases) {
        let _ = writeln!(out, "  {line}");
    }
    out
}

/// How `node` reads: `App.Calc.price`, `instance Show Money (App.Calc)`,
/// `total <repl:2>` or `<repl:3>`.
fn label(graph: &Graph, node: &Node) -> String {
    match node {
        Node::Phrase(n) => format!("<repl:{n}>"),
        Node::Def(module, name) => match phrase_number_of(module) {
            Some(n) => format!("{name} <repl:{n}>"),
            None if graph.instances.contains(&(module.clone(), name.clone())) => {
                format!("instance {name} ({module})")
            }
            None => format!("{module}.{name}"),
        },
    }
}

/// A definition of a phrase stands for its phrase among the users.
fn as_phrase(node: &Node) -> Node {
    match node {
        Node::Def(module, _) => phrase_number_of(module).map_or_else(|| node.clone(), Node::Phrase),
        Node::Phrase(_) => node.clone(),
    }
}

fn counted(n: usize, what: &str) -> String {
    if n == 1 {
        format!("1 {what}")
    } else {
        format!("{n} {what}s")
    }
}

/// Where users were searched for, and where they could not be: unknown
/// coverage is never shown as no users.
fn unknown_users(out: &mut String, graph: &Graph, target: &Node, method: bool) {
    let project = counted(graph.project_modules.len(), "project module");
    let phrases = counted(graph.phrases, "committed phrase");
    let _ = match graph.package_modules.len() {
        0 => writeln!(out, "searched: {project} and {phrases}"),
        packages => writeln!(
            out,
            "searched: {project}, {} and {phrases}",
            counted(packages, "package module")
        ),
    };
    if !graph.attached.is_empty() {
        let attached = graph.attached.join(", ");
        let _ = writeln!(
            out,
            "unknown: users in modules attached without source: {attached}"
        );
    }
    if method && let Node::Def(_, name) = target {
        let _ = writeln!(
            out,
            "unknown: calls of the class method `{name}` name the instance the checker chose, \
             not the method"
        );
    }
    // no package imports the project, but a package's value can have users
    // in package and built-in modules that were never loaded
    if let Node::Def(module, _) = target
        && !graph.project_modules.contains(module)
        && !graph.attached.contains(module)
        && phrase_number_of(module).is_none()
    {
        let _ = writeln!(
            out,
            "unknown: users inside package and built-in modules that are not loaded \
             (`{module}` is not a project module)"
        );
    }
}
