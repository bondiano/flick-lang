//! Gleam-style `// => expected` doctest assertion parser and overlay
//! transformer with per-line source byte-range tracking.

use std::mem;

pub(super) struct TransformedOverlay {
    pub(super) source: String,
    /// Maps each 0-based line of `source` back to a byte range `(start, end)`
    /// inside `block.text`. `None` indicates synthetic wrapper boilerplate.
    pub(super) line_ranges: Vec<Option<(usize, usize)>>,
    /// Byte length of a simple synthetic prefix (used for non-rewritten blocks).
    pub(super) prefix_len: usize,
    /// Whether this overlay was generated from `// => expected` assertions.
    pub(super) synthesized_assertions: bool,
}

/// Checks whether a `Mode::Check` snippet uses Gleam-style `// => expected`
/// assertions and does not already define a `module` header or `main`.
pub(super) fn has_assertion_comments(text: &str) -> bool {
    let has_module = text
        .lines()
        .any(|line| line.starts_with("module ") || line.starts_with("private module "));
    let has_main = text.lines().any(|line| {
        let trimmed = line.trim_start();
        trimmed.starts_with("let main") || trimmed.starts_with("main :")
    });
    if has_module || has_main {
        return false;
    }
    text.lines().any(|line| find_arrow_comment(line).is_some())
}

/// Finds the byte index of `// =>` in `line` outside string and char literals.
fn find_arrow_comment(line: &str) -> Option<usize> {
    let bytes = line.as_bytes();
    let mut i = 0;
    let mut in_string = false;
    let mut in_char = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_string {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            i += 1;
            continue;
        }
        if in_char {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'\'' {
                in_char = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_string = true;
            i += 1;
            continue;
        }
        if b == b'\'' {
            in_char = true;
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            let rest = line[i + 2..].trim_start();
            if rest.starts_with("=>") {
                return Some(i);
            }
            return None;
        }
        i += 1;
    }
    None
}

fn escape_flick_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for ch in text.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn is_top_level_decl_start(line: &str) -> bool {
    let prefixes = [
        "type ",
        "opaque ",
        "affine ",
        "linear ",
        "unboxed ",
        "untagged ",
        "refined ",
        "class ",
        "service ",
        "effect ",
        "instance ",
        "kind ",
        "foreign ",
    ];
    prefixes.iter().any(|p| line.starts_with(p))
}

fn is_binding_or_sig_start(line: &str) -> bool {
    if line.starts_with("let ") || line.starts_with("let! ") || line.starts_with("rec ") {
        return true;
    }
    let mut words = line.split_whitespace();
    matches!((words.next(), words.next()), (Some(_), Some(":")))
}

enum DoctestBodyItem {
    RawLine(String, usize, usize),
    Assertion {
        expr_lines: Vec<(String, usize, usize)>,
        expected: String,
        arrow_start: usize,
        arrow_end: usize,
    },
    EvalExpr(Vec<(String, usize, usize)>),
}

struct ParsedDoctest {
    has_defect_import: bool,
    imports: Vec<(String, usize, usize)>,
    top_decls: Vec<(String, usize, usize)>,
    body_items: Vec<DoctestBodyItem>,
}

fn parse_doctest_snippet(text: &str) -> ParsedDoctest {
    let mut imports = Vec::new();
    let mut top_decls = Vec::new();
    let mut body_items = Vec::new();
    let mut has_defect_import = false;
    let mut in_top_decl = false;
    let mut in_binding = false;
    let mut expr_buf: Vec<(String, usize, usize)> = Vec::new();

    let flush_expr = |expr_buf: &mut Vec<(String, usize, usize)>,
                      body_items: &mut Vec<DoctestBodyItem>| {
        if !expr_buf.is_empty() {
            body_items.push(DoctestBodyItem::EvalExpr(mem::take(expr_buf)));
        }
    };

    let mut offset = 0usize;
    for raw in text.split_inclusive('\n') {
        let line = raw
            .strip_suffix('\n')
            .map_or(raw, |l| l.strip_suffix('\r').unwrap_or(l));
        let start = offset;
        let end = offset + line.len();
        offset += raw.len();

        let trimmed = line.trim();
        if trimmed.is_empty() {
            in_top_decl = false;
            in_binding = false;
            flush_expr(&mut expr_buf, &mut body_items);
            continue;
        }
        if line.starts_with("import ") {
            in_top_decl = false;
            in_binding = false;
            flush_expr(&mut expr_buf, &mut body_items);
            if line.trim() == "import Flick.Defect" || line.starts_with("import Flick.Defect ") {
                has_defect_import = true;
            }
            imports.push((line.to_owned(), start, end));
            continue;
        }
        if in_top_decl && line.starts_with(' ') {
            top_decls.push((line.to_owned(), start, end));
            continue;
        }
        in_top_decl = false;

        if is_top_level_decl_start(line) {
            in_binding = false;
            flush_expr(&mut expr_buf, &mut body_items);
            in_top_decl = true;
            top_decls.push((line.to_owned(), start, end));
            continue;
        }
        if let Some(arrow_pos) = find_arrow_comment(line) {
            in_binding = false;
            let before = line[..arrow_pos].trim_end();
            let after_slashes = line[arrow_pos + 2..].trim_start();
            let expected = after_slashes
                .strip_prefix("=>")
                .unwrap_or(after_slashes)
                .trim()
                .to_owned();
            if !before.is_empty() {
                expr_buf.push((before.to_owned(), start, start + before.len()));
            }
            if !expr_buf.is_empty() && !expected.is_empty() {
                body_items.push(DoctestBodyItem::Assertion {
                    expr_lines: mem::take(&mut expr_buf),
                    expected,
                    arrow_start: start + arrow_pos,
                    arrow_end: end,
                });
            }
            continue;
        }
        if trimmed.starts_with("//") {
            continue;
        }
        if in_binding && line.starts_with(' ') {
            body_items.push(DoctestBodyItem::RawLine(line.to_owned(), start, end));
            continue;
        }
        in_binding = false;
        if !line.starts_with(' ') && is_binding_or_sig_start(line) {
            flush_expr(&mut expr_buf, &mut body_items);
            in_binding = true;
            body_items.push(DoctestBodyItem::RawLine(line.to_owned(), start, end));
            continue;
        }
        expr_buf.push((line.to_owned(), start, end));
    }

    flush_expr(&mut expr_buf, &mut body_items);
    ParsedDoctest {
        has_defect_import,
        imports,
        top_decls,
        body_items,
    }
}

/// Transforms a `// => expected` example snippet into a module body (without
/// the `module ...` header) exporting `main : Unit -> Unit`, preserving a
/// per-line source offset map for exact diagnostic remapping.
pub(super) fn transform_doctest_assertions(text: &str) -> TransformedOverlay {
    let parsed = parse_doctest_snippet(text);
    let mut source = String::new();
    let mut line_ranges: Vec<Option<(usize, usize)>> = Vec::new();

    let push_line = |source: &mut String,
                     line_ranges: &mut Vec<Option<(usize, usize)>>,
                     line: &str,
                     mapped: Option<(usize, usize)>| {
        source.push_str(line);
        source.push('\n');
        line_ranges.push(mapped);
    };

    if !parsed.has_defect_import {
        push_line(&mut source, &mut line_ranges, "import Flick.Defect", None);
    }
    for (line, start, end) in parsed.imports {
        push_line(&mut source, &mut line_ranges, &line, Some((start, end)));
    }
    for (line, start, end) in parsed.top_decls {
        push_line(&mut source, &mut line_ranges, &line, Some((start, end)));
    }

    push_line(&mut source, &mut line_ranges, "main : Unit -> Unit", None);
    push_line(&mut source, &mut line_ranges, "let main () =", None);

    let mut assertion_idx = 0usize;
    for item in parsed.body_items {
        match item {
            DoctestBodyItem::RawLine(line, start, end) => {
                push_line(
                    &mut source,
                    &mut line_ranges,
                    &format!("  {line}"),
                    Some((start, end)),
                );
            }
            DoctestBodyItem::EvalExpr(lines) => {
                push_line(&mut source, &mut line_ranges, "  let _ = (", None);
                for (line, start, end) in lines {
                    push_line(
                        &mut source,
                        &mut line_ranges,
                        &format!("    {line}"),
                        Some((start, end)),
                    );
                }
                push_line(&mut source, &mut line_ranges, "  )", None);
            }
            DoctestBodyItem::Assertion {
                expr_lines,
                expected,
                arrow_start,
                arrow_end,
            } => {
                let n = assertion_idx;
                assertion_idx += 1;
                push_line(
                    &mut source,
                    &mut line_ranges,
                    &format!("  let _doc_actual_{n} = ("),
                    None,
                );
                for (line, start, end) in expr_lines {
                    push_line(
                        &mut source,
                        &mut line_ranges,
                        &format!("    {line}"),
                        Some((start, end)),
                    );
                }
                push_line(&mut source, &mut line_ranges, "  )", None);
                push_line(
                    &mut source,
                    &mut line_ranges,
                    &format!("  let _doc_expected_{n} = ({expected})"),
                    Some((arrow_start, arrow_end)),
                );
                let escaped = escape_flick_string(&expected);
                push_line(
                    &mut source,
                    &mut line_ranges,
                    &format!(
                        "  let _ = if _doc_actual_{n} == _doc_expected_{n} then () else Flick.Defect.defect \"doctest assertion failed: expected `{escaped}`\""
                    ),
                    Some((arrow_start, arrow_end)),
                );
            }
        }
    }

    push_line(&mut source, &mut line_ranges, "  ()", None);

    TransformedOverlay {
        source,
        line_ranges,
        prefix_len: 0,
        synthesized_assertions: true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_arrow_comment_outside_strings() {
        assert_eq!(find_arrow_comment("List.length [1, 2] // => 2"), Some(19));
        assert_eq!(find_arrow_comment("// => [2, 4]"), Some(0));
        assert_eq!(find_arrow_comment("let s = \"// => not a comment\""), None);
        assert_eq!(find_arrow_comment("\"// =>\" // => \"// =>\""), Some(8));
    }

    #[test]
    fn transforms_gleam_style_assertions_preserving_imports_and_multiline_pipes() {
        let snippet = "\
import HashMap

let m = HashMap.from_list [(\"a\", 1)]
m
  |> HashMap.get \"a\"
// => Some 1

HashMap.size m // => 1
";
        assert!(has_assertion_comments(snippet));
        let transformed = transform_doctest_assertions(snippet);
        assert!(transformed.synthesized_assertions);
        assert!(transformed.source.contains("import Flick.Defect\n"));
        assert!(transformed.source.contains("import HashMap\n"));
        assert!(transformed.source.contains("let _doc_actual_0 = ("));
        assert!(
            transformed
                .source
                .contains("let _doc_expected_0 = (Some 1)")
        );
        assert!(transformed.source.contains("let _doc_actual_1 = ("));
        assert!(transformed.source.contains("let _doc_expected_1 = (1)"));
    }
}
