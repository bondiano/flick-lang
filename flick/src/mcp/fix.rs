//! The safe fixes of one file, for the tool `flick_fix`, `flick agent fix`
//! and the hook of either: made and checked again in memory, and kept only
//! when they settle and bring no new error.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{fs, io, ptr, slice};

use flick_core::diagnostics::{Diagnostic, Edit, Severity, codes, taken};
use flick_core::fmt::canonical;
use flick_core::ide::Ide;
use flick_core::ide::context::{self, Graph, Place};
use flick_core::source::{FileId, SourceMap};
use flick_core::syntax;
use flick_core::syntax::cst::Node;
use flick_core::syntax::kind::SyntaxKind as K;
use flick_core::types::Range;
use serde::Serialize;

use super::answer::{Question, Refusal};
use super::target::{Paths, Target, invalid};
use crate::commands::agent::{Failure, diff, missing};
use crate::lsp::{Snapshot, session};
use crate::saved;

/// What is asked for one file.
#[derive(Clone, Copy)]
pub struct Wanted<'a> {
    pub path: &'a str,
    /// Says what would be done and does nothing.
    pub preview: bool,
    /// Only while the files are at this revision.
    pub revision: Option<&'a str>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Verdict {
    Fixed,
    /// No fix is safe to make.
    Unchanged,
    /// The fixes are not made, all of them.
    Refused,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Reason {
    /// Each pass of the fixes left another one to make.
    NotSettled,
    /// The fixed text has an error the original has not.
    NewError,
    /// The file is no longer what was fixed.
    Changed,
    /// The disk does not take the fixed text.
    NotWritten,
}

#[derive(Debug, Serialize)]
pub struct Refused {
    pub reason: Reason,
    pub message: String,
}

#[derive(Debug, Serialize)]
pub struct Applied {
    pub code: String,
    pub message: String,
}

/// What was done to the file, or with a preview would be.
#[derive(Debug, Serialize)]
#[serde(rename_all = "kebab-case")]
pub struct Repair {
    pub path: String,
    pub result: Verdict,
    pub refusal: Option<Refused>,
    pub written: bool,
    pub revision_before: String,
    pub revision_after: String,
    pub fixes: Vec<Applied>,
    /// Where the fixed text differs, in it.
    pub changes: Vec<Place>,
    /// From the original to the fixed text, also of fixes that are refused.
    pub diff: String,
    /// The fixed text of an unsaved buffer, which is nowhere else.
    pub text: Option<String>,
}

pub struct Repaired {
    pub payload: Repair,
    /// What is left to repair: every diagnostic of the file and the errors
    /// of the modules that use it.
    pub left: Vec<Diagnostic>,
    /// The analysis that found it.
    pub snapshot: Arc<Snapshot>,
}

impl Repaired {
    /// Whether the file still needs its author.
    pub fn is_partial(&self) -> bool {
        self.payload.refusal.is_some() || self.left.iter().any(|d| d.severity == Severity::Error)
    }

    /// The sources of `left`, with their paths as answers show them.
    pub fn sources(&self, paths: &Paths) -> SourceMap {
        shown(&self.snapshot.sources, paths)
    }
}

/// The text the safe fixes of a file lead to, on no disk yet.
struct Attempt {
    text: String,
    applied: Vec<Applied>,
    /// The analysis of that text.
    checked: Arc<Snapshot>,
    refusal: Option<Refused>,
}

impl Question<'_> {
    /// Fixes the file `wanted` names, or its unsaved buffer.
    pub fn repair(&mut self, wanted: &Wanted<'_>) -> Result<Repaired, Refusal> {
        let target = self.module(wanted.path)?;
        self.admit(&target, wanted)?;
        let open = self.session.is_open(&target.path);
        let attempt = self.attempt(&target);
        let kept = open && !wanted.preview;
        if !(kept && matches!(&attempt, Ok(attempt) if attempt.refusal.is_none())) {
            self.restore(&target, open);
        }
        Ok(self.finish(&target, attempt?, wanted.preview, open))
    }

    /// Refuses what is no file to fix, or not the one that was seen.
    fn admit(&self, target: &Target, wanted: &Wanted<'_>) -> Result<(), Refusal> {
        if let Some((sources, unread)) = self.session.unread(&target.path) {
            return Err(Failure::new(shown(&sources, self.paths), vec![unread]).into());
        }
        let module = target.snapshot.analysis.by_file(target.file);
        if module.is_none_or(|m| m.package.is_some()) {
            let message = format!("`{}` is no module of the project", wanted.path);
            return Err(missing(codes::P018, message).into());
        }
        let now = session::revision(slice::from_ref(&target.snapshot));
        match wanted.revision {
            Some(seen) if seen != now => {
                let message = format!("the files are at revision `{now}`, no longer at `{seen}`");
                Err(invalid(message).into())
            }
            _ => Ok(()),
        }
    }

    /// Makes the fixes in memory. The session is left with the text they
    /// reached in place of the file.
    fn attempt(&mut self, target: &Target) -> Result<Attempt, Refusal> {
        let mut checked = Arc::clone(&target.snapshot);
        let first = fixable(&checked, target.file);
        if canonical::safe_fixes(&first, target.file, target.text()).is_empty() {
            return Ok(Attempt {
                text: target.text().to_owned(),
                applied: Vec::new(),
                checked,
                refusal: None,
            });
        }
        let members = self.session.dependents(&target.path);
        let before = self.with_members(&checked, &members)?;
        let (mut applied, mut stopped) = (Vec::new(), None);
        let settled = canonical::fixed(target.text(), |current| {
            if text_of(&checked, &target.path) != Some(current) {
                self.session.buffer(&target.path, Some(current));
                match self.session.snapshot(&target.path, self.cancelled) {
                    Ok(snapshot) => checked = snapshot,
                    Err(stop) => {
                        stopped = Some(stop);
                        return None;
                    }
                }
            }
            let file = checked.file(&target.path)?;
            let found = fixable(&checked, file);
            applied.extend(made(&found, file, current));
            Some((found, file))
        });
        if let Some(stop) = stopped {
            return Err(stop.into());
        }
        let (text, refusal) = match settled {
            // the last pass read this text and found nothing more to fix
            Ok(text) if text_of(&checked, &target.path) == Some(&text) => {
                let after = self.with_members(&checked, &members)?;
                let refusal = self.new_error(&before, &after).map(|error| Refused {
                    reason: Reason::NewError,
                    message: format!("the fixed text has a new error, {error}"),
                });
                (text, refusal)
            }
            Ok(text) | Err(text) => {
                let last = applied.last().map_or("", |fix: &Applied| &fix.code);
                let message = format!(
                    "the fixes do not settle in {} passes, the last one of `{last}`",
                    canonical::PASSES
                );
                let reason = Reason::NotSettled;
                (text, Some(Refused { reason, message }))
            }
        };
        Ok(Attempt {
            text,
            applied,
            checked,
            refusal,
        })
    }

    /// Makes the session read the file, or its buffer, as before the attempt.
    fn restore(&mut self, target: &Target, open: bool) {
        let path = &target.path;
        let text = open.then(|| target.text());
        let same = self.session.is_open(path) == open
            && (text.is_none() || self.session.text(path).as_deref() == text);
        if !same {
            self.session.buffer(path, text);
        }
    }

    /// Writes the file, when that is asked and nothing speaks against it.
    fn finish(&mut self, target: &Target, attempt: Attempt, preview: bool, open: bool) -> Repaired {
        let before = target.text();
        let changed = attempt.text != before;
        let mut refusal = attempt.refusal;
        let mut written = false;
        if changed && refusal.is_none() && !preview && !open {
            match saved::rewrite(&target.path, Some(before), &attempt.text) {
                Ok(()) => written = true,
                Err(why) => refusal = Some(self.unwritten(target, &why)),
            }
        }
        let result = match &refusal {
            Some(_) => Verdict::Refused,
            None if changed => Verdict::Fixed,
            None => Verdict::Unchanged,
        };
        let fixed = result == Verdict::Fixed;
        let snapshot = if fixed {
            attempt.checked
        } else {
            Arc::clone(&target.snapshot)
        };
        if !preview {
            // what the files are from now on
            self.read = vec![Arc::clone(&snapshot)];
        }
        let path = self.paths.shown(&target.path);
        let revision = |snapshot| session::revision(slice::from_ref(snapshot));
        let payload = Repair {
            result,
            refusal,
            written,
            revision_before: revision(&target.snapshot),
            revision_after: revision(&snapshot),
            fixes: if fixed { attempt.applied } else { Vec::new() },
            changes: if fixed {
                places(&path, before, &attempt.text)
            } else {
                Vec::new()
            },
            diff: diff::unified(&path, &path, before, &attempt.text),
            text: (fixed && open && !preview).then_some(attempt.text),
            path,
        };
        Repaired {
            payload,
            left: left(&snapshot, &target.path),
            snapshot,
        }
    }

    fn unwritten(&self, target: &Target, why: &io::Error) -> Refused {
        let now = fs::read_to_string(&target.path).ok();
        if now.as_deref() != Some(target.text()) {
            return Refused {
                reason: Reason::Changed,
                message: "the file changed while it was fixed".to_owned(),
            };
        }
        let path = self.paths.shown(&target.path);
        Refused {
            reason: Reason::NotWritten,
            message: format!("cannot write `{path}`: {why}"),
        }
    }

    /// `own` and the current analyses of `members`, the projects that
    /// compile it.
    fn with_members(
        &mut self,
        own: &Arc<Snapshot>,
        members: &[PathBuf],
    ) -> Result<Vec<Arc<Snapshot>>, Refusal> {
        let mut found = vec![Arc::clone(own)];
        for member in members {
            found.push(self.session.snapshot(member, self.cancelled)?);
        }
        Ok(found)
    }

    /// The first error of `after` that `before` has not, or has less often.
    /// A fix moves the others, so their places do not count.
    fn new_error(&self, before: &[Arc<Snapshot>], after: &[Arc<Snapshot>]) -> Option<String> {
        let mut known: BTreeMap<[String; 3], usize> = BTreeMap::new();
        for (snapshot, d) in errors(before) {
            *known.entry(key(snapshot, d)).or_default() += 1;
        }
        errors(after)
            .find(|(snapshot, d)| match known.get_mut(&key(snapshot, d)) {
                Some(count) if *count > 0 => {
                    *count -= 1;
                    false
                }
                _ => true,
            })
            .map(|(snapshot, d)| said(snapshot, self.paths, d))
    }
}

fn errors(snapshots: &[Arc<Snapshot>]) -> impl Iterator<Item = (&Snapshot, &Diagnostic)> {
    snapshots.iter().flat_map(|snapshot| {
        (snapshot.analysis.diagnostics.iter())
            .filter(|d| d.severity == Severity::Error)
            .map(move |d| (&**snapshot, d))
    })
}

fn key(snapshot: &Snapshot, d: &Diagnostic) -> [String; 3] {
    let path = d.span.map(|s| snapshot.sources.get(s.file).path.clone());
    [
        path.unwrap_or_default(),
        d.code.to_string(),
        d.message.clone(),
    ]
}

/// `d` on one line, as compilers print it.
pub fn said(snapshot: &Snapshot, paths: &Paths, d: &Diagnostic) -> String {
    let place = d.span.map(|span| {
        let source = snapshot.sources.get(span.file);
        let path = paths.shown(Path::new(&source.path));
        context::place(&path, &source.text, (span.start, span.end))
    });
    let place = place.map_or_else(String::new, |p| {
        format!("{}:{}:{}: ", p.path, p.line, p.column)
    });
    format!("{place}{}: {}", d.code, d.message)
}

fn shown(sources: &SourceMap, paths: &Paths) -> SourceMap {
    let mut out = SourceMap::default();
    for source in sources.files() {
        out.add(paths.shown(Path::new(&source.path)), source.text.as_str());
    }
    out
}

fn text_of<'a>(snapshot: &'a Snapshot, path: &Path) -> Option<&'a str> {
    let file = snapshot.file(path)?;
    Some(&snapshot.sources.get(file).text)
}

/// The diagnostics whose safe fixes may be made in `file` without its author:
/// those of `flick check --fix`, but none that edits a signature or a row.
/// What a function may do is for its author to say, also when a runner
/// provides the service.
fn fixable(snapshot: &Snapshot, file: FileId) -> Vec<Diagnostic> {
    let safe = |d: &&Diagnostic| d.fixes.iter().any(|fix| fix.safe);
    let mut found: Vec<Diagnostic> = (snapshot.analysis.diagnostics.iter())
        .filter(safe)
        .cloned()
        .collect();
    if found.is_empty() {
        return found;
    }
    let mut promised = Vec::new();
    promises(
        &syntax::parse(&snapshot.sources.get(file).text, file).tree,
        &mut promised,
    );
    for d in &mut found {
        d.fixes.retain(|fix| {
            (fix.edits.iter())
                .all(|e| e.span.file == file && !promised.iter().any(|p| edits(e, *p)))
        });
    }
    found
}

/// Whether `edit` changes what is written at `range`, or adds to its end.
fn edits(edit: &Edit, (from, to): Range) -> bool {
    let (start, end) = (edit.span.start, edit.span.end);
    if start == end {
        from < start && start <= to
    } else {
        start < to && from < end
    }
}

/// The ranges of the signatures under `node` and of every other type that
/// says what a function needs.
fn promises(node: &Node, out: &mut Vec<Range>) {
    if matches!(
        node.kind,
        K::Signature
            | K::ForeignDecl
            | K::ForeignGroup
            | K::KindSignature
            | K::Context
            | K::ArrowType
            | K::ConstrainedType
            | K::ForallType
            | K::EffectAnnot
            | K::Row
            | K::RowType
    ) {
        out.push(node.range());
        return;
    }
    for child in node.nodes() {
        promises(child, out);
    }
}

/// The safe fixes of `found` that one pass makes: one that overlaps another
/// waits for the next pass.
fn made(found: &[Diagnostic], file: FileId, text: &str) -> Vec<Applied> {
    let taken = taken(canonical::safe_fixes(found, file, text));
    (found.iter())
        .flat_map(|d| d.fixes.iter().map(move |fix| (d, fix)))
        .filter(|(_, fix)| {
            let first = fix.edits.first();
            first.is_some_and(|first| taken.iter().any(|edit| ptr::eq(*edit, first)))
        })
        .map(|(d, fix)| Applied {
            code: d.code.to_string(),
            message: fix.message.clone(),
        })
        .collect()
}

/// Where the lines of `new` differ from those of `old`.
fn places(path: &str, old: &str, new: &str) -> Vec<Place> {
    let lines = diff::lines(new);
    let offset = |line: usize| {
        let before: usize = lines[..line].iter().map(|line| line.len()).sum();
        u32::try_from(before).expect("source offsets fit in u32")
    };
    (diff::changes(&diff::lines(old), &lines).into_iter())
        .map(|(_, lines)| context::place(path, new, (offset(lines.start), offset(lines.end))))
        .collect()
}

/// What the author of the file at `path` still has to repair, errors first.
fn left(snapshot: &Snapshot, path: &Path) -> Vec<Diagnostic> {
    snapshot.enter();
    let analysis = &snapshot.analysis;
    let Some(module) = snapshot.file(path).and_then(|file| analysis.by_file(file)) else {
        return Vec::new();
    };
    let graph = Graph::of(&Ide {
        analysis,
        sources: &snapshot.sources,
    });
    let mut users = BTreeSet::from([module.name.as_str()]);
    loop {
        let more: Vec<&str> = (graph.modules.iter())
            .filter(|(id, m)| {
                !users.contains(id.as_str()) && m.imports.iter().any(|i| users.contains(i.as_str()))
            })
            .map(|(id, _)| id.as_str())
            .collect();
        if more.is_empty() {
            break;
        }
        users.extend(more);
    }
    let mut found: Vec<Diagnostic> = (analysis.diagnostics.iter())
        .filter(|d| {
            d.span.is_some_and(|span| {
                span.file == module.file
                    || d.severity == Severity::Error
                        && (analysis.by_file(span.file))
                            .is_some_and(|m| users.contains(m.name.as_str()))
            })
        })
        .cloned()
        .collect();
    found.sort_by_key(|d| {
        let own = d.span.is_some_and(|span| span.file == module.file);
        let place = d.span.map(|span| (span.file, span.start));
        (Reverse(d.severity == Severity::Error), Reverse(own), place)
    });
    found
}

#[cfg(test)]
mod tests;
