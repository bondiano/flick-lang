//! `///` documentation comment extraction with source byte ranges for span
//! remapping back into `.fl` files.

use std::collections::{HashMap, HashSet};
use std::ptr;

use crate::source::FileId;
use crate::syntax::cst::{Element, Node};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::parse;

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

/// The `///` comment right above `child` among the children of `parent`,
/// where the parser keeps the comments before a node.
pub fn leading_doc(parent: &Node, child: &Node, text: &str) -> Option<String> {
    let at = parent
        .children
        .iter()
        .position(|c| matches!(c, Element::Node(n) if ptr::eq(n, child)))?;
    let mut lines = Vec::new();
    for element in parent.children[..at].iter().rev() {
        match element {
            Element::Token(t) if t.kind == K::DocComment => {
                let doc = t
                    .text(text)
                    .trim_end()
                    .strip_prefix("///")
                    .unwrap_or_default();
                lines.push(doc.strip_prefix(' ').unwrap_or(doc));
            }
            Element::Token(t) if t.kind.is_trivia() && !t.kind.is_comment() => {}
            _ => break,
        }
    }
    lines.reverse();
    (!lines.is_empty()).then(|| lines.join("\n"))
}

/// The name a top-level line declares: `name :`, `type [alias|error] N`,
/// `service N`, `class … N`, `sql table N`, `kind N`.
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
    let skip = [
        "type", "alias", "error", "opaque", "refined", "unboxed", "untagged", "service", "class",
        "kind", "sql", "table",
    ];
    if words.get(1) == Some(&":") {
        return Some(words[0].to_owned());
    }
    if matches!(words.first(), Some(&"pure" | &"effect")) && words.get(2) == Some(&":") {
        return Some(words[1].to_owned());
    }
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

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(feature = "native-project")]
    use crate::markdown;

    const REC_GROUP_DOCS: &str = r"module Example exposing (..)

let wrapper =
  /// A local binding.
  even : Int -> Bool
  let even _ = false
  even

rec/* recursive pair */{
  /// True for an even input.
  even : Int -> Bool
  let even n = if n == 0 then true else odd (n - 1)

  /// True for an odd input.
  odd : Int -> Bool
  let odd n = if n == 0 then false else even (n - 1)
}
";

    #[test]
    fn comments_include_top_level_rec_members_and_exclude_locals() {
        let docs = comments(REC_GROUP_DOCS);
        assert_eq!(docs.len(), 2);
        assert_eq!(docs["even"], "True for an even input.");
        assert_eq!(docs["odd"], "True for an odd input.");
    }

    #[cfg(feature = "native-project")]
    #[test]
    fn located_rec_member_comments_point_to_the_original_text() {
        let docs = located_comments(REC_GROUP_DOCS);
        assert_eq!(docs.len(), 2);
        assert_eq!(docs["even"].text, "True for an even input.");
        let odd = &docs["odd"];
        assert_eq!(odd.text, "True for an odd input.");
        let (start, end) = odd.source_span(0, 4).expect("mapped source span");
        assert_eq!(&REC_GROUP_DOCS[start as usize..end as usize], "True");
    }

    #[test]
    fn comments_belong_to_the_declaration_below() {
        let docs = comments(
            "/// Adds.\n/// Twice.\nadd : Float -> Float\n\n/// A user.\ntype alias User = {}\n/// lost\n\nlet x = 1\n",
        );
        assert_eq!(docs.get("add").map(String::as_str), Some("Adds.\nTwice."));
        assert_eq!(docs.get("User").map(String::as_str), Some("A user."));
        assert!(!docs.contains_key("x"));
        let docs = comments("/// Made.\nlet rec made = 1\n");
        assert_eq!(docs.get("made").map(String::as_str), Some("Made."));
        let docs = comments("/// Contract.\ntype module HashKey =\n  type Key\n");
        assert_eq!(docs.get("HashKey").map(String::as_str), Some("Contract."));
    }

    #[cfg(feature = "native-project")]
    #[test]
    fn located_comments_map_markdown_and_hidden_lines_back_to_source() {
        let source = "\
/// Module doc.
///
/// ```flick
/// # let hidden = 1
/// let bad : String = hidden
/// ```
module Lib.Api exposing (answer)

/// Example with CRLF.\r\n/// ```flick\r\n/// let x : String = 1\r\n/// ```\r\nanswer : Int\r\nlet answer = 42\r\n";

        let mod_doc = located_module_comment(source).expect("module doc");
        let blocks = markdown::blocks(&mod_doc.text);
        assert_eq!(blocks.len(), 1);
        let block = &blocks[0];
        // "hidden" on line 2 of block.text ("let hidden = 1\nlet bad : String = hidden\n")
        let needle = "hidden";
        let at = block.text.rfind(needle).expect("needle");
        let page_start = u32::try_from(block.page_offset(at)).expect("u32 offset");
        let page_end = u32::try_from(block.page_offset(at + needle.len())).expect("u32 offset");
        let (src_start, src_end) = mod_doc
            .source_span(page_start, page_end)
            .expect("source span");
        assert_eq!(&source[src_start as usize..src_end as usize], "hidden");
        // Verify it points at the second occurrence (on `let bad : String = hidden`), not `# let hidden`
        assert!(
            source[..src_start as usize].ends_with("/// let bad : String = "),
            "{:?}",
            &source[..src_start as usize]
        );

        let decl_docs = located_comments(source);
        let ans_doc = decl_docs.get("answer").expect("answer doc");
        let ans_blocks = markdown::blocks(&ans_doc.text);
        assert_eq!(ans_blocks.len(), 1);
        let ans_block = &ans_blocks[0];
        let one = ans_block.text.find('1').expect("1");
        let p_start = u32::try_from(ans_block.page_offset(one)).expect("u32 offset");
        let p_end = u32::try_from(ans_block.page_offset(one + 1)).expect("u32 offset");
        let (s_start, s_end) = ans_doc.source_span(p_start, p_end).expect("crlf span");
        assert_eq!(&source[s_start as usize..s_end as usize], "1");

        // Block range end at closing fence stays on the last code line, not the closing ```
        let range = ans_block.range();
        let (b_start, b_end) = ans_doc
            .source_span(
                u32::try_from(range.start).expect("u32 start"),
                u32::try_from(range.end).expect("u32 end"),
            )
            .expect("block range");
        assert_eq!(
            &source[b_start as usize..b_end as usize],
            "let x : String = 1"
        );
        assert_eq!(
            module_comment(source).as_deref(),
            Some(mod_doc.text.as_str())
        );
        let plain = comments(source);
        assert_eq!(plain.len(), decl_docs.len());
        for (name, doc) in &decl_docs {
            assert_eq!(plain.get(name), Some(&doc.text), "{name}");
        }
    }
}
