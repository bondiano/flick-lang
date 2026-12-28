//! `:promote <name> <module>`: a preview of moving a session definition,
//! with the session definitions it uses, into a project module, and
//! `:promote apply`, which writes the reviewed preview after checking that
//! neither the file nor the promotion changed since.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use super::Session;
use super::deps::{Via, each_reference, item_names, number_of};
use super::phrase_log::SessionPhraseKind;
use super::promote_edit::{imported_modules, promoted_text};
use super::render::{Name, Space, name_of};
use crate::diagnostics::Severity;
use crate::iface::Namespace;
use crate::project::Host;
use crate::resolve::declarations;
use crate::source::FileId;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;
use crate::syntax::parse;
use crate::types::show_signature_external_qualified;

/// What `:promote` asks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PromoteCommand {
    Preview { name: String, module: String },
    Apply,
}

/// What `:promote` gives.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Promoted {
    /// The diff, and why apply is disabled when it is: the pending preview.
    Preview(String),
    /// Checked as reviewed: the caller writes `text` to `path` atomically.
    Write {
        path: PathBuf,
        text: String,
        report: String,
    },
}

/// The preview `:promote apply` writes.
pub(super) struct Pending {
    name: String,
    module: String,
    path: PathBuf,
    original: String,
    proposed: String,
}

/// A promotion worked out against the session and the file as they are.
struct Plan {
    path: PathBuf,
    original: String,
    proposed: String,
    report: String,
    problems: Vec<String>,
}

impl Session {
    /// Previews a promotion, keeping it as the pending one, or writes the
    /// pending one when nothing changed since.
    pub fn promote(&mut self, command: PromoteCommand) -> Result<Promoted, String> {
        let PromoteCommand::Preview { name, module } = command else {
            return self.apply_promotion();
        };
        let plan = self.plan_promotion(&name, &module)?;
        let mut report = plan.report.clone();
        if plan.problems.is_empty() {
            report.push_str("`:promote apply` writes it while the file stays as it is\n");
        } else {
            report.push_str("apply is disabled:\n");
            for problem in &plan.problems {
                let _ = writeln!(report, "  {problem}");
            }
        }
        self.pending_promotion = Some(Pending {
            name,
            module,
            path: plan.path,
            original: plan.original,
            proposed: plan.proposed,
        });
        Ok(Promoted::Preview(report))
    }

    fn apply_promotion(&mut self) -> Result<Promoted, String> {
        let pending = (self.pending_promotion.take())
            .ok_or("no promotion to apply: `:promote <name> <module>` previews one")?;
        let again = format!(
            "`:promote {} {}` previews it again",
            pending.name, pending.module
        );
        let shown = self.session_host().display(&pending.path);
        if self.read_text(&pending.path).as_deref() != Some(pending.original.as_str()) {
            return Err(format!(
                "{shown} changed since the preview: nothing written; {again}"
            ));
        }
        let plan = self.plan_promotion(&pending.name, &pending.module)?;
        if plan.proposed != pending.proposed {
            return Err(format!(
                "the promotion changed since the preview: nothing written; {again}"
            ));
        }
        if !plan.problems.is_empty() {
            let problems = plan.problems.join("; ");
            return Err(format!("apply is disabled: {problems}; nothing written"));
        }
        Ok(Promoted::Write {
            path: plan.path,
            text: plan.proposed,
            report: format!(
                "promoted `{}` to {} ({shown}); `:reload` loads it\n",
                pending.name, pending.module
            ),
        })
    }

    fn read_text(&self, path: &Path) -> Option<String> {
        String::from_utf8(self.session_host().read(path).ok()?).ok()
    }

    fn plan_promotion(&mut self, name: &str, module: &str) -> Result<Plan, String> {
        let selected = self.selected_phrase(name)?;
        let id = self.module_id(module);
        let module = id.as_deref().unwrap_or(module);
        let state = (self.loaded_modules.get(module))
            .filter(|s| s.package.is_none() && !s.attached)
            .ok_or_else(|| format!("no module `{module}` in the project"))?;
        let path = state.path.clone();
        let shown = self.session_host().display(&path);
        let original = (self.read_text(&path)).ok_or_else(|| format!("cannot read {shown}"))?;
        let mut problems = Vec::new();
        let moved = self.moved_phrases(selected, module, &mut problems);

        // each name moved once, none the destination defines already
        let parsed = parse(&original, FileId::default());
        let defined: BTreeSet<Name> = declarations(&parsed.tree, &original, FileId::default())
            .into_iter()
            .map(|d| (Space::of(d.namespace), d.name))
            .collect();
        let mut owners: BTreeMap<Name, usize> = BTreeMap::new();
        for &index in &moved {
            for name in self.own_names(index) {
                if defined.contains(&name) {
                    problems.push(format!("{module} already defines `{}`", name.1));
                }
                if let Some(&other) = owners.get(&name) {
                    problems.push(format!(
                        "`{}` is needed twice, as {} and {} define it: a module defines it once",
                        name.1,
                        self.label(other),
                        self.label(index)
                    ));
                } else {
                    owners.insert(name, index);
                }
            }
        }

        let imports = self.promoted_imports(&moved, module, &original);
        let blocks: Vec<String> = moved.iter().map(|&i| self.with_signature(i)).collect();
        let blocks: Vec<&str> = blocks.iter().map(String::as_str).collect();
        let (proposed, diff) = promoted_text(&original, &shown, name, &imports, &blocks);
        // a known problem already disables apply; the check would restate it
        if problems.is_empty() {
            self.recheck_promotion(&path, &proposed, &moved, module, &mut problems);
        }

        let with: Vec<String> = (moved.iter())
            .filter(|&&i| i != selected)
            .flat_map(|&i| self.own_names(i).into_iter().map(|n| format!("`{}`", n.1)))
            .collect();
        let mut report = format!("promote `{name}` to {module} ({shown})");
        if !with.is_empty() {
            let _ = write!(report, " with {}", with.join(", "));
        }
        report.push('\n');
        report.push_str(&diff);
        Ok(Plan {
            path,
            original,
            proposed,
            report,
            problems,
        })
    }

    /// The phrase that defines the value `name` the session sees.
    fn selected_phrase(&self, name: &str) -> Result<usize, String> {
        let Some((index, from)) = self.scope.names.get(&(Space::Value, name.to_owned())) else {
            if self
                .scope
                .names
                .contains_key(&(Space::Con, name.to_owned()))
            {
                return Err(format!(
                    "`:promote` moves a value: the type or constructor `{name}` moves with the values that use it"
                ));
            }
            return Err(format!("no definition `{name}` in this session"));
        };
        if self.phrases.get(*index).is_none_or(|p| p.module != *from) {
            return Err(format!("`{name}` comes from {from}, not from this session"));
        }
        Ok(*index)
    }

    /// The phrases the one at `selected` needs, it included, in the order
    /// they were entered; what cannot move with them goes to `problems`.
    fn moved_phrases(
        &self,
        selected: usize,
        module: &str,
        problems: &mut Vec<String>,
    ) -> Vec<usize> {
        let index_of: BTreeMap<&str, usize> = (self.phrases.iter().enumerate())
            .map(|(i, p)| (p.module.as_str(), i))
            .collect();
        let mut moved = BTreeSet::from([selected]);
        let mut queue = vec![selected];
        while let Some(index) = queue.pop() {
            let phrase = &self.phrases[index];
            let names = || {
                let names: Vec<String> = self.own_names(index).into_iter().map(|n| n.1).collect();
                format!("`{}`", names.join("`, `"))
            };
            match self.phrase_kind(index) {
                Some(SessionPhraseKind::LetBang) => problems.push(format!(
                    "{} of {} is a live let! binding: its value came from running effects, which promotion never repeats",
                    names(),
                    self.label(index)
                )),
                Some(SessionPhraseKind::Expression) => problems.push(format!(
                    "{} of {} is the value of an expression, which promotion does not evaluate",
                    names(),
                    self.label(index)
                )),
                _ => {}
            }
            let mut needs = Vec::new();
            for (from, name) in phrase.deps.iter().chain(&phrase.evidence) {
                if let Some(&other) = index_of.get(from.as_str()) {
                    needs.push(other);
                } else if from != module
                    && phrase.deps.contains(&(from.clone(), name.clone()))
                    && (self.loaded_modules.get(from)).is_some_and(|s| {
                        s.package.is_none() && !s.attached && !s.interface.exports_value(name)
                    })
                {
                    problems.push(format!("`{from}.{name}` is private to {from}"));
                }
            }
            // types and constructors, which the IR names by position only
            for token in self.phrase_source(index).map_or_else(Vec::new, upper_names) {
                let key = (Space::Con, token);
                needs.extend((0..index).rev().find(|&i| self.own_names(i).contains(&key)));
            }
            for other in needs {
                if moved.insert(other) {
                    queue.push(other);
                }
            }
        }
        moved.into_iter().collect()
    }

    /// The session's imports the moved phrases use, and an import of each
    /// project module they use, that `original` does not have already.
    fn promoted_imports(&self, moved: &[usize], module: &str, original: &str) -> Vec<String> {
        let mut have: BTreeSet<String> = imported_modules(original).into_iter().collect();
        have.insert(module.to_owned());
        let used: BTreeSet<&str> = (moved.iter())
            .flat_map(|&i| self.phrases[i].deps.iter().chain(&self.phrases[i].evidence))
            .map(|(from, _)| from.as_str())
            .filter(|from| !from.starts_with("Repl."))
            .collect();
        let sources: String = (moved.iter())
            .filter_map(|&i| self.phrase_source(i))
            .collect();
        let last = moved.last().copied().unwrap_or_default();
        let mut imports = Vec::new();
        let lines = (self.phrase_log.iter())
            .filter(|p| p.kind == SessionPhraseKind::Import)
            .filter(|p| self.phrases.iter().position(|q| q.module == p.module) < Some(last))
            .flat_map(|p| p.source.lines().map(str::trim));
        for line in lines {
            let words: Vec<&str> = line.split_whitespace().collect();
            let Some(&imported) = words.get(1) else {
                continue;
            };
            let alias = words
                .iter()
                .position(|w| *w == "as")
                .and_then(|i| words.get(i + 1));
            let qualifier = format!("{}.", alias.unwrap_or(&imported));
            if (used.contains(imported) || sources.contains(&qualifier))
                && have.insert(imported.to_owned())
            {
                imports.push(line.to_owned());
            }
        }
        // the REPL opens the project's modules: their names, as the session used them
        let mut named: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
        for (from, name) in moved.iter().flat_map(|&i| &self.phrases[i].deps) {
            let operator = !name.starts_with(|c: char| c.is_alphanumeric() || c == '_');
            let name = if operator {
                format!("({name})")
            } else {
                name.clone()
            };
            named.entry(from.as_str()).or_default().insert(name);
        }
        for from in used {
            let project = (self.loaded_modules.get(from)).is_some_and(|s| s.package.is_none());
            let path = self.import_path(from);
            if project && have.insert(path.to_string()) {
                imports.push(match named.get(from) {
                    Some(exposed) => {
                        let exposed: Vec<&str> = exposed.iter().map(String::as_str).collect();
                        format!("import {path} exposing ({})", exposed.join(", "))
                    }
                    None => format!("import {path}"),
                });
            }
        }
        imports
    }

    /// Checks `proposed` as the file at `path` in the accepted project, and
    /// that each moved phrase names in it what it named in the session.
    fn recheck_promotion(
        &mut self,
        path: &Path,
        proposed: &str,
        moved: &[usize],
        module: &str,
        problems: &mut Vec<String>,
    ) {
        let (checked, compilation) = self.checked_buffer(path, proposed);
        let errors: Vec<_> = (checked.diagnostics.iter())
            .filter(|d| d.severity == Severity::Error)
            .collect();
        for error in &errors {
            let place = error.file.as_deref().map_or_else(
                || format!("line {}", error.start.0 + 1),
                |file| format!("in {file}"),
            );
            problems.push(format!(
                "the promoted file does not check: {} {} ({place})",
                error.code, error.message
            ));
        }
        let Some(compiled) = (errors.is_empty())
            .then(|| compilation.modules.iter().find(|m| m.name == module))
            .flatten()
        else {
            return;
        };
        let moved_modules: BTreeSet<&str> = moved
            .iter()
            .map(|&i| self.phrases[i].module.as_str())
            .collect();
        for &index in moved {
            let phrase = &self.phrases[index];
            let own: BTreeSet<String> = self.own_names(index).into_iter().map(|n| n.1).collect();
            let place = |from: &str| -> String {
                let moved = moved_modules.contains(from);
                if moved { module } else { from }.to_owned()
            };
            let tagged = |via, set: &BTreeSet<(String, String)>| {
                set.iter()
                    .map(move |(from, name)| (via, place(from), name.clone()))
                    .collect::<Vec<_>>()
            };
            let before: BTreeSet<_> = (tagged(0, &phrase.deps).into_iter())
                .chain(tagged(1, &phrase.evidence))
                .collect();
            let mut after = BTreeSet::new();
            let items = (compiled.ir.items.iter())
                .filter(|item| item_names(item).iter().any(|n| own.contains(n)));
            for item in items {
                each_reference(item, &mut |via, from, name| {
                    let via = match via {
                        Via::Name => 0,
                        Via::Instance => 1,
                        Via::Dictionary => return,
                    };
                    if !(from == module && own.contains(name)) {
                        after.insert((via, from.to_owned(), name.to_owned()));
                    }
                });
            }
            if before != after {
                let show = |set: &BTreeSet<(u8, String, String)>, other: &BTreeSet<_>| {
                    let names: Vec<String> = (set.difference(other))
                        .map(|(via, from, name)| match via {
                            1 => format!("instance {name} ({from})"),
                            _ => format!("{from}.{name}"),
                        })
                        .collect();
                    if names.is_empty() {
                        "nothing".to_owned()
                    } else {
                        names.join(", ")
                    }
                };
                problems.push(format!(
                    "in {module}, {} would use {} where the session uses {}",
                    self.label(index),
                    show(&after, &before),
                    show(&before, &after)
                ));
            }
        }
    }

    /// The source of the phrase at `index`, with the signature a module asks
    /// of a function when it is one `let` without one.
    fn with_signature(&self, index: usize) -> String {
        let source = self.phrase_source(index).unwrap_or_default().trim();
        let parsed = parse(source, FileId::default());
        let nodes = || parsed.tree.nodes();
        let lets = nodes().filter(|n| n.kind == K::LetDecl && !n.has_token(K::Bang));
        if lets.count() != 1 || nodes().any(|n| matches!(n.kind, K::Signature | K::InstanceDecl)) {
            return source.to_owned();
        }
        let phrase = &self.phrases[index];
        let mut values = (phrase.names.iter())
            .filter(|e| e.entity.module == phrase.module && e.entity.namespace == Namespace::Value);
        match (values.next(), values.next()) {
            (Some(export), None) if let Some(ty) = &export.scheme => {
                let signature = show_signature_external_qualified(ty);
                format!("{} : {signature}\n{source}", export.entity.name)
            }
            _ => source.to_owned(),
        }
    }

    /// The names the phrase at `index` defines itself.
    fn own_names(&self, index: usize) -> Vec<Name> {
        let phrase = &self.phrases[index];
        (phrase.names.iter())
            .filter(|e| e.entity.module == phrase.module)
            .map(name_of)
            .collect()
    }

    fn phrase_kind(&self, index: usize) -> Option<SessionPhraseKind> {
        let module = &self.phrases[index].module;
        (self.phrase_log.iter())
            .find(|p| p.module == *module)
            .map(|p| p.kind)
    }

    fn phrase_source(&self, index: usize) -> Option<&str> {
        let module = &self.phrases[index].module;
        (self.phrase_log.iter())
            .find(|p| p.module == *module)
            .map(|p| p.source.as_str())
    }

    /// `<repl:N>`, the phrase at `index`.
    fn label(&self, index: usize) -> String {
        format!("<repl:{}>", number_of(index, &self.phrases[index]))
    }
}

/// The capitalized names in `source`.
fn upper_names(source: &str) -> Vec<String> {
    let (tokens, _) = lex(source, FileId::default());
    (tokens.into_iter())
        .filter(|t| t.kind == K::Con)
        .map(|t| source[t.start as usize..t.end as usize].to_owned())
        .collect()
}
