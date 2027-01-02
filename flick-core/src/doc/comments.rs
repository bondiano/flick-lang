//! `///` documentation comment extraction with source byte ranges for span
//! remapping back into `.fl` files.

mod members;
#[cfg(test)]
mod tests;

use std::collections::{HashMap, HashSet};

#[cfg(feature = "native-project")]
pub use members::located_member_docs;
pub use members::{leading_doc, member_docs};

use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::parse;

/// Parsed directives extracted from a `///` documentation comment without
/// changing Flick language syntax.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocDirectives {
    /// Whether the comment contains `@doc hidden` to omit an internal or
    /// macro-plumbing module/item from primary API listings.
    pub hidden: bool,
    /// The remaining Markdown documentation with directive lines removed.
    pub body: String,
}

/// Extracts standalone `@doc <directive>` lines from `doc` and returns the
/// remaining Markdown prose.
#[must_use]
pub fn parse_directives(doc: &str) -> DocDirectives {
    let mut hidden = false;
    let mut kept = Vec::new();
    let mut in_fence = false;
    for line in doc.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("```") {
            in_fence = !in_fence;
            kept.push(line);
            continue;
        }
        if !in_fence && let Some(rest) = trimmed.strip_prefix("@doc") {
            let arg = rest.trim();
            if arg.eq_ignore_ascii_case("hidden") {
                hidden = true;
                continue;
            }
        }
        kept.push(line);
    }
    let body = kept.join("\n").trim().to_owned();
    DocDirectives { hidden, body }
}

/// Cleans a `///` documentation comment for interactive display (LSP hover,
/// completion popups, Playground tooltips, REPL `:doc`): removes `@doc`
/// directives, strips hidden `#` / `# ` setup lines inside ```` ```flick ````
/// code blocks, and removes doctest-only fence keywords (`keep`, `ignore`,
/// `fail`) while keeping display attributes such as `title="..."`.
#[must_use]
pub fn format_for_display(doc: &str) -> String {
    let directives = parse_directives(doc);
    let mut out = Vec::new();
    let mut in_flick = false;
    for line in directives.body.lines() {
        let trimmed = line.trim_start();
        if !in_flick {
            if let Some(after) = trimmed.strip_prefix("```flick")
                && (after.is_empty() || after.starts_with(' '))
            {
                in_flick = true;
                let cleaned_meta = strip_checker_fence_words(after.trim());
                let indent = &line[..line.len() - trimmed.len()];
                if cleaned_meta.is_empty() {
                    out.push(format!("{indent}```flick"));
                } else {
                    out.push(format!("{indent}```flick {cleaned_meta}"));
                }
                continue;
            }
            out.push(line.to_owned());
        } else if trimmed == "```" {
            in_flick = false;
            out.push(line.to_owned());
        } else if line == "#" || line.starts_with("# ") {
            // Hidden doctest setup line: omit from reader-facing output.
        } else {
            out.push(line.to_owned());
        }
    }
    out.join("\n")
}

/// Strips doctest-only leading words (`keep`, `ignore`, `fail` and their
/// reasons/codes) from a ```` ```flick ```` info string, keeping `key=value`
/// display props such as `title="Main.fl"`.
fn strip_checker_fence_words(meta: &str) -> String {
    let first = meta.split_whitespace().next().unwrap_or("");
    if !matches!(first, "ignore" | "fail" | "keep") {
        return meta.to_owned();
    }
    let mut props = Vec::new();
    let bytes = meta.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        let start = i;
        while i < bytes.len() && !bytes[i].is_ascii_whitespace() {
            if bytes[i] == b'=' && i + 1 < bytes.len() && matches!(bytes[i + 1], b'"' | b'\'') {
                let quote = bytes[i + 1];
                i += 2;
                while i < bytes.len() && bytes[i] != quote {
                    i += 1;
                }
                if i < bytes.len() {
                    i += 1;
                }
            } else {
                i += 1;
            }
        }
        let token = &meta[start..i];
        if let Some((key, val)) = token.split_once('=')
            && !key.is_empty()
            && !val.is_empty()
            && key
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
        {
            props.push(token);
        }
    }
    props.join(" ")
}

/// One `///` line of a doc comment, with its byte range in the original source
/// text (after `///` and optional single space, excluding line ending) and its
/// starting byte offset inside [`DocComment::text`].
#[cfg(feature = "native-project")]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DocLine {
    pub source_start: u32,
    pub source_end: u32,
    pub joined_start: u32,
}

/// A `///` documentation comment with its cleaned Markdown text and a line
/// table mapping byte offsets in `text` back to the original `.fl` source.
#[cfg(feature = "native-project")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocComment {
    pub text: String,
    pub lines: Vec<DocLine>,
}

#[cfg(feature = "native-project")]
impl DocComment {
    /// Maps a byte range `start..end` inside [`Self::text`] back to a byte
    /// range in the original source text.
    pub fn source_span(&self, start: u32, end: u32) -> Option<(u32, u32)> {
        if self.lines.is_empty() {
            return None;
        }
        let end = end.max(start);
        let map_point = |at: u32| -> u32 {
            let idx = self
                .lines
                .partition_point(|l| l.joined_start <= at)
                .saturating_sub(1);
            let line = self.lines[idx];
            let len = line.source_end.saturating_sub(line.source_start);
            let rel = at.saturating_sub(line.joined_start).min(len);
            line.source_start.saturating_add(rel)
        };
        let src_start = map_point(start);
        let src_end = if end > start {
            let idx = self
                .lines
                .partition_point(|l| l.joined_start <= end)
                .saturating_sub(1);
            let line = self.lines[idx];
            if idx > 0 && end == line.joined_start {
                self.lines[idx - 1].source_end
            } else {
                map_point(end)
            }
        } else {
            src_start
        };
        Some((src_start, src_end.max(src_start)))
    }
}

#[cfg(feature = "native-project")]
fn build_doc_comment(pending: &[(u32, u32, &str)]) -> DocComment {
    let mut text = String::new();
    let mut lines = Vec::with_capacity(pending.len());
    for (i, &(source_start, source_end, content)) in pending.iter().enumerate() {
        if i > 0 {
            text.push('\n');
        }
        let joined_start = u32::try_from(text.len()).expect("doc comment offset fits u32");
        text.push_str(content);
        lines.push(DocLine {
            source_start,
            source_end,
            joined_start,
        });
    }
    DocComment { text, lines }
}

/// The `///` comment right above each top-level declaration or recursive
/// group member, and above each constructor on its own line, by name.
/// Includes source line offsets for span remapping.
#[cfg(feature = "native-project")]
pub fn located_comments(text: &str) -> HashMap<String, DocComment> {
    let mut out = HashMap::new();
    let mut pending: Vec<(u32, u32, &str)> = Vec::new();
    let mut adjacent = false;
    let rec_members = rec_member_offsets(text);
    for (offset, line) in source_lines(text) {
        let trimmed = line.trim_start();
        if let Some(doc) = trimmed.strip_prefix("///") {
            let leading = line.len() - trimmed.len();
            let space = usize::from(doc.starts_with(' '));
            let content = &doc[space..];
            let start = u32::try_from(offset + leading + 3 + space).unwrap_or(u32::MAX);
            let end = start.saturating_add(u32::try_from(content.len()).unwrap_or(u32::MAX));
            pending.push((start, end, content));
            adjacent = true;
            continue;
        }
        if trimmed.starts_with('@') {
            continue;
        }
        let line = declaration_line(line, offset, &rec_members);
        let name = declared(line).or_else(|| variant(line));
        if !pending.is_empty()
            && let Some(name) = name.or_else(|| adjacent.then(|| defined(line)).flatten())
        {
            out.entry(name)
                .or_insert_with(|| build_doc_comment(&pending));
        }
        adjacent = false;
        if !line.trim().is_empty() {
            pending.clear();
        }
    }
    out
}

/// The `///` comment right above each top-level declaration or recursive
/// group member, and above each constructor on its own line, by name.
pub fn comments(text: &str) -> HashMap<String, String> {
    let mut out = HashMap::new();
    let mut pending: Vec<&str> = Vec::new();
    let mut adjacent = false;
    let rec_members = rec_member_offsets(text);
    for (offset, line) in source_lines(text) {
        if let Some(doc) = line.trim_start().strip_prefix("///") {
            pending.push(doc.strip_prefix(' ').unwrap_or(doc));
            adjacent = true;
            continue;
        }
        if line.trim_start().starts_with('@') {
            continue;
        }
        let line = declaration_line(line, offset, &rec_members);
        let name = declared(line).or_else(|| variant(line));
        if !pending.is_empty()
            && let Some(name) = name.or_else(|| adjacent.then(|| defined(line)).flatten())
        {
            out.entry(name).or_insert_with(|| pending.join("\n"));
        }
        adjacent = false;
        if !line.trim().is_empty() {
            pending.clear();
        }
    }
    out
}

fn source_lines(text: &str) -> impl Iterator<Item = (usize, &str)> {
    let mut offset = 0;
    text.split_inclusive('\n').map(move |raw| {
        let start = offset;
        offset += raw.len();
        let line = raw
            .strip_suffix('\n')
            .map_or(raw, |line| line.strip_suffix('\r').unwrap_or(line));
        (start, line)
    })
}

fn rec_member_offsets(text: &str) -> HashSet<usize> {
    if !text.lines().any(|line| {
        let trimmed = line.trim_start();
        ["rec", "foreign"].into_iter().any(|kw| {
            trimmed.strip_prefix(kw).is_some_and(|rest| {
                rest.chars()
                    .next()
                    .is_none_or(|ch| !ch.is_ascii_alphanumeric() && ch != '_')
            })
        })
    }) {
        return HashSet::new();
    }

    // The parser distinguishes a group's direct members from declarations inside their bodies.
    let parsed = parse(text, FileId::new(0));
    parsed
        .tree
        .nodes()
        .filter(|node| matches!(node.kind, K::RecGroup | K::ForeignGroup))
        .flat_map(Node::nodes)
        .filter(|node| node.kind == K::Members)
        .flat_map(Node::nodes)
        .map(|member| member.range().0 as usize)
        .collect()
}

fn declaration_line<'a>(line: &'a str, offset: usize, rec_members: &HashSet<usize>) -> &'a str {
    let trimmed = line.trim_start();
    if rec_members.contains(&(offset + line.len() - trimmed.len())) {
        trimmed
    } else {
        line
    }
}

/// The value a top-level `let [rec] name …` defines.
fn defined(line: &str) -> Option<String> {
    let mut words = line.strip_prefix("let ")?.split_whitespace();
    let name = words
        .next()
        .filter(|w| *w != "rec")
        .or_else(|| words.next())?;
    Some(name.to_owned())
}

/// The `///` documentation immediately before the module header, with source
/// line offsets for span remapping.
#[cfg(feature = "native-project")]
pub fn located_module_comment(text: &str) -> Option<DocComment> {
    let mut pending: Vec<(u32, u32, &str)> = Vec::new();
    let mut offset = 0usize;
    for raw in text.split_inclusive('\n') {
        let line = raw
            .strip_suffix('\n')
            .map_or(raw, |l| l.strip_suffix('\r').unwrap_or(l));
        if line.starts_with("module ") || line.starts_with("private module ") {
            return (!pending.is_empty()).then(|| build_doc_comment(&pending));
        }
        if let Some(doc) = line.strip_prefix("///") {
            let space = usize::from(doc.starts_with(' '));
            let content = &doc[space..];
            let start = u32::try_from(offset + 3 + space).unwrap_or(u32::MAX);
            let end = start.saturating_add(u32::try_from(content.len()).unwrap_or(u32::MAX));
            pending.push((start, end, content));
        } else if !line.trim().is_empty() && !line.trim_start().starts_with('@') {
            pending.clear();
        }
        offset += raw.len();
    }
    None
}

/// The `///` documentation immediately before the module header.
pub fn module_comment(text: &str) -> Option<String> {
    let mut pending = Vec::new();
    for line in text.lines() {
        if line.starts_with("module ") || line.starts_with("private module ") {
            return (!pending.is_empty()).then(|| pending.join("\n"));
        }
        if let Some(doc) = line.strip_prefix("///") {
            pending.push(doc.strip_prefix(' ').unwrap_or(doc));
        } else if !line.trim().is_empty() && !line.trim_start().starts_with('@') {
            pending.clear();
        }
    }
    None
}

/// The constructor a line `| Name …` of a type declaration starts.
fn variant(line: &str) -> Option<String> {
    let rest = line.trim_start().strip_prefix('|')?.trim_start();
    let name: String = rest
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    name.starts_with(|c: char| c.is_ascii_uppercase())
        .then_some(name)
}

/// The name a top-level line declares: `name :`, `type [alias|error] N`,
/// `affine|linear type N`, `service|effect N`, `class [Super =>] N`,
/// `sql table N`, `kind N`.
fn declared(line: &str) -> Option<String> {
    if line.starts_with(' ') {
        return None;
    }
    let words: Vec<&str> = line.split_whitespace().collect();
    if words.starts_with(&["type", "module"]) {
        return words
            .get(2)
            .map(|name| name.trim_end_matches('=').to_owned());
    }
    if words.get(1) == Some(&":") {
        return Some(words[0].to_owned());
    }
    if matches!(words.first(), Some(&"pure" | &"effect")) && words.get(2) == Some(&":") {
        return Some(words[1].to_owned());
    }
    if words.first() == Some(&"class")
        && let Some(arrow) = words.iter().position(|w| *w == "=>")
        && let Some(name) = words.get(arrow + 1)
    {
        return Some(
            name.trim_end_matches(|c: char| !c.is_alphanumeric() && c != '_')
                .to_owned(),
        );
    }
    let skip = [
        "type", "alias", "error", "opaque", "refined", "unboxed", "untagged", "affine", "linear",
        "service", "effect", "class", "kind", "sql", "table",
    ];
    if !words.first().is_some_and(|f| skip.contains(f)) {
        return None;
    }
    let name = words
        .iter()
        .find(|w| !skip.contains(w) && **w != "let" && **w != "rec")?;
    Some(
        name.trim_end_matches(|c: char| !c.is_alphanumeric() && c != '_')
            .to_owned(),
    )
}
