//! What a question is about: a position in a file, or a declaration by its
//! name, both inside the root.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_core::diagnostics::codes;
use flick_core::diagnostics::suggest::closest_all;
use flick_core::ide::context::{self, Miss, Place};
use flick_core::ide::{Ide, Symbol, Target as Origin};
use flick_core::project::{self, Analyzed};
use flick_core::source::{FileId, SourceMap};
use flick_core::types::{Form, Range, written};

use super::answer::{Question, Refusal};
use super::tools::Arguments;
use crate::commands::agent::envelope::Outcome;
use crate::commands::agent::{Failure, missed, missing};
use crate::lsp::{Snapshot, canonical};

/// Where the paths of questions and answers start and may lead.
pub struct Paths {
    /// Nothing outside it is asked about.
    pub root: PathBuf,
    /// Relative paths are from here, as those of `flick agent` are.
    pub cwd: PathBuf,
}

impl Paths {
    /// The file `path` names, links followed.
    pub fn resolve(&self, path: &str) -> Result<PathBuf, Failure> {
        let full = canonical(&self.cwd.join(path));
        if full.starts_with(&self.root) {
            return Ok(full);
        }
        let root = self.root.display();
        Err(invalid(format!("`{path}` is outside `{root}`")))
    }

    pub fn shown(&self, path: &Path) -> String {
        (path.strip_prefix(&self.cwd).unwrap_or(path))
            .display()
            .to_string()
    }
}

pub fn invalid(message: String) -> Failure {
    Failure {
        outcome: Outcome::Invalid,
        ..missing(codes::P018, message)
    }
}

/// A module and an offset in it.
pub struct Target {
    pub path: PathBuf,
    pub file: FileId,
    pub at: u32,
    pub snapshot: Arc<Snapshot>,
}

impl Target {
    pub fn text(&self) -> &str {
        &self.snapshot.sources.get(self.file).text
    }
}

/// A declaration and the names that select it.
struct Named {
    /// With the module and, for a member, what it belongs to.
    full: String,
    /// A member without what it belongs to, as programs write constructors.
    short: Option<String>,
    file: FileId,
    range: Range,
    snapshot: Arc<Snapshot>,
}

impl Question<'_> {
    pub fn target(&mut self, asked: &Arguments) -> Result<Target, Refusal> {
        let path = asked.path.as_deref();
        match (path, &asked.symbol, asked.line, asked.column) {
            (Some(path), None, Some(line), Some(column)) => {
                let mut target = self.module(path)?;
                target.at = self.offset(&target, line, column)?;
                Ok(target)
            }
            (path, Some(symbol), None, None) => self.declaration(path, symbol),
            _ => {
                let message = "a target is `path`, `line` and `column`, or `symbol`, alone or with the `path` it is in";
                Err(invalid(message.to_owned()).into())
            }
        }
    }

    /// The start of the module at `path`.
    pub fn module(&mut self, path: &str) -> Result<Target, Refusal> {
        let full = self.paths.resolve(path)?;
        if !self.session.is_open(&full) && !full.is_file() {
            return Err(missing(codes::P001, format!("no file `{path}`")).into());
        }
        let snapshot = self.snapshot(&full)?;
        let Some(file) = snapshot.file(&full) else {
            return Err(missing(codes::P018, format!("`{path}` is no Flick module")).into());
        };
        Ok(Target {
            path: full,
            file,
            at: 0,
            snapshot,
        })
    }

    /// The offset of a line and a column in characters, both from 1.
    pub fn offset(&self, target: &Target, line: usize, column: usize) -> Result<u32, Refusal> {
        if line == 0 || column == 0 {
            return Err(invalid("lines and columns count from 1".to_owned()).into());
        }
        offset(target.text(), line, column).ok_or_else(|| {
            let path = self.paths.shown(&target.path);
            missing(codes::P018, format!("`{path}` has no {line}:{column}")).into()
        })
    }

    /// The one declaration `symbol` names in the projects, or in `path`.
    fn declaration(&mut self, path: Option<&str>, symbol: &str) -> Result<Target, Refusal> {
        let names: Vec<Named> = if let Some(path) = path {
            let module = self.module(path)?;
            (names(&module.snapshot).into_iter())
                .filter(|named| named.file == module.file)
                .collect()
        } else {
            let mut found: Vec<Named> = self.projects()?.iter().flat_map(names).collect();
            // a link in the project may lead out of it
            found.retain(|named| self.is_inside(named));
            found
        };
        let ends = |name: &str| {
            (name.strip_suffix(symbol)).is_some_and(|rest| rest.is_empty() || rest.ends_with('.'))
        };
        let select = |fits: &dyn Fn(&Named) -> bool| -> Vec<&Named> {
            names.iter().filter(|named| fits(named)).collect()
        };
        let mut found = select(&|named| named.full == symbol);
        if found.is_empty() {
            found = select(&|named| ends(&named.full));
        }
        if found.is_empty() {
            found = select(&|named| named.short.as_deref().is_some_and(ends));
        }
        if let [named] = found[..] {
            let source = named.snapshot.sources.get(named.file);
            return Ok(Target {
                path: canonical(Path::new(&source.path)),
                file: named.file,
                at: named.range.0,
                snapshot: Arc::clone(&named.snapshot),
            });
        }
        let ambiguous = !found.is_empty();
        if !ambiguous {
            found = nearest(symbol, &names);
        }
        let candidates = found.iter().map(|named| named.full.clone()).collect();
        let miss = if ambiguous {
            Miss::Ambiguous(candidates)
        } else {
            Miss::Unknown(candidates)
        };
        Err(Refusal::Failed {
            failure: missed("declaration of the project", symbol, miss),
            places: found.iter().map(|named| self.place_of(named)).collect(),
        })
    }

    /// The analysis of each project of the root.
    pub fn projects(&mut self) -> Result<Vec<Arc<Snapshot>>, Refusal> {
        let dirs = self.session.projects();
        if dirs.is_empty() {
            let root = self.paths.root.display();
            let message = format!("no `{}` in `{root}` or above", project::CONFIG_FILE);
            let diagnostic = project::no_project(message);
            return Err(Failure::new(SourceMap::default(), vec![diagnostic]).into());
        }
        (dirs.iter())
            .map(|dir| self.snapshot(&dir.join(project::CONFIG_FILE)))
            .collect()
    }

    fn is_inside(&self, named: &Named) -> bool {
        let source = named.snapshot.sources.get(named.file);
        canonical(Path::new(&source.path)).starts_with(&self.paths.root)
    }

    fn place_of(&self, named: &Named) -> Place {
        let source = named.snapshot.sources.get(named.file);
        let path = self.paths.shown(Path::new(&source.path));
        context::place(&path, &source.text, named.range)
    }
}

/// The declarations of the project's own modules.
fn names(snapshot: &Arc<Snapshot>) -> Vec<Named> {
    snapshot.enter();
    let ide = Ide {
        analysis: &snapshot.analysis,
        sources: &snapshot.sources,
    };
    (snapshot.analysis.modules.iter())
        .filter(|m| m.package.is_none() && !m.inline)
        .flat_map(|m| {
            let module = written(&m.name).into_owned();
            let mut names = Vec::new();
            let mut add = |owner: Option<&str>, name: &str, range| {
                // a type and its constructor of one name are one declaration
                if owner == Some(name) {
                    return;
                }
                let short = format!("{module}.{name}");
                let full = owner.map(|owner| format!("{module}.{owner}.{name}"));
                names.push(Named {
                    short: full.is_some().then(|| short.clone()),
                    full: full.unwrap_or(short),
                    file: m.file,
                    range,
                    snapshot: Arc::clone(snapshot),
                });
            };
            for outline in ide.document_symbols(m.file) {
                add(None, &outline.name, outline.selection);
                for member in &outline.children {
                    add(Some(&outline.name), &member.name, member.selection);
                }
            }
            for (service, operation, range) in operations(&ide, m) {
                add(Some(&service), &operation, range);
            }
            names
        })
        .collect()
}

/// The operations of the services of `m`, which an outline leaves out.
fn operations(ide: &Ide<'_>, m: &Analyzed) -> Vec<(String, String, Range)> {
    let exports = m.typing.declarations.exports.iter();
    exports
        .filter(|export| export.entity.module == m.name)
        .filter_map(|export| match &export.definition.as_deref()?.form {
            Form::Service { operations, .. } => Some((&export.entity.name, operations)),
            _ => None,
        })
        .flat_map(|(service, operations)| operations.iter().map(move |o| (service, &o.name)))
        .filter_map(|(service, name)| {
            let found = ide.definition(&Symbol::Operation {
                module: m.name.clone(),
                service: service.clone(),
                name: name.clone(),
            })?;
            matches!(found.target, Origin::File(file) if file == m.file)
                .then(|| (service.clone(), name.clone(), (found.start, found.end)))
        })
        .collect()
}

/// The names closest to `symbol`, each compared by as many of its last
/// parts as `symbol` has.
fn nearest<'a>(symbol: &str, names: &'a [Named]) -> Vec<&'a Named> {
    let parts = symbol.split('.').count();
    let end = |full: &'a str| {
        let start = full.rmatch_indices('.').nth(parts - 1);
        start.map_or(full, |(dot, _)| &full[dot + 1..])
    };
    let near: Vec<&str> = closest_all(symbol, names.iter().map(|n| end(&n.full))).collect();
    let mut found: Vec<&Named> = (names.iter())
        .filter(|named| near.contains(&end(&named.full)))
        .collect();
    found.sort_by(|a, b| a.full.cmp(&b.full));
    found
}

/// The byte offset of a line and a column in characters, both from 1; the
/// column after the last character is the end of the line.
fn offset(text: &str, line: usize, column: usize) -> Option<u32> {
    let start = match line {
        1 => 0,
        _ => text.match_indices('\n').nth(line - 2)?.0 + 1,
    };
    let line = text[start..].split('\n').next()?;
    let ends = line.char_indices().map(|(at, _)| at).chain([line.len()]);
    u32::try_from(start + ends.into_iter().nth(column - 1)?).ok()
}

#[cfg(test)]
mod tests {
    use super::offset;

    #[test]
    fn columns_count_characters() {
        let text = "a\nπ𝄞x\n";
        assert_eq!(offset(text, 2, 1), Some(2));
        assert_eq!(offset(text, 2, 3), Some(8));
        // the end of the line, and of the file
        assert_eq!(offset(text, 2, 4), Some(9));
        assert_eq!(offset(text, 3, 1), Some(10));
        assert_eq!(offset(text, 2, 5), None);
        assert_eq!(offset(text, 4, 1), None);
    }
}
