//! Built-in zero-dependency ANSI syntax highlighter for REPL code views
//! (`:js`, `:go`, `:lua`, `:ir`, `:bc`).
//!
//! Emits ANSI escape sequences only when `color` is `true` (TTY / `--color always`).
//! When `color` is `false`, returns the input text verbatim with zero escapes.

use super::view::CodeViewKind;

const RESET: &str = "\x1b[0m";
const DIM: &str = "\x1b[2m";
const KEYWORD: &str = "\x1b[1;34m";
const STRING: &str = "\x1b[32m";
const NUMBER: &str = "\x1b[33m";
const COMMENT: &str = "\x1b[2;37m";
const REGISTER: &str = "\x1b[36m";
const ANNOTATION: &str = "\x1b[1;35m";

const JS_KEYWORDS: &[&str] = &[
    "async",
    "await",
    "break",
    "case",
    "catch",
    "class",
    "const",
    "continue",
    "default",
    "delete",
    "do",
    "else",
    "export",
    "extends",
    "false",
    "finally",
    "for",
    "from",
    "function",
    "if",
    "import",
    "in",
    "instanceof",
    "let",
    "new",
    "null",
    "of",
    "return",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "undefined",
    "var",
    "void",
    "while",
    "yield",
];

const GO_KEYWORDS: &[&str] = &[
    "any",
    "bool",
    "break",
    "byte",
    "case",
    "chan",
    "const",
    "continue",
    "default",
    "defer",
    "else",
    "error",
    "fallthrough",
    "false",
    "float32",
    "float64",
    "for",
    "func",
    "go",
    "goto",
    "if",
    "import",
    "int",
    "int8",
    "int16",
    "int32",
    "int64",
    "interface",
    "map",
    "nil",
    "package",
    "range",
    "return",
    "rune",
    "select",
    "string",
    "struct",
    "switch",
    "true",
    "type",
    "uint",
    "uint8",
    "uint16",
    "uint32",
    "uint64",
    "var",
];

const LUA_KEYWORDS: &[&str] = &[
    "and", "break", "do", "else", "elseif", "end", "false", "for", "function", "goto", "if", "in",
    "local", "nil", "not", "or", "repeat", "return", "then", "true", "until", "while",
];

const IR_KEYWORDS: &[&str] = &[
    "constructor",
    "default",
    "derived",
    "effect",
    "else",
    "exit",
    "export",
    "false",
    "fn",
    "foreign",
    "fun",
    "handle",
    "if",
    "in",
    "inline",
    "instance",
    "let",
    "lift",
    "loop",
    "match",
    "module",
    "perform",
    "pure",
    "return",
    "service",
    "super",
    "sync",
    "then",
    "true",
    "try",
    "with",
];

const BC_KEYWORDS: &[&str] = &[
    "apply",
    "arena_alloc",
    "arena_get",
    "arena_make",
    "async_op",
    "await",
    "bigint",
    "bin",
    "box",
    "bracket",
    "branch",
    "call",
    "cli",
    "closure",
    "cmp_branch",
    "compute",
    "construct",
    "dict",
    "die",
    "drop",
    "drop_reuse",
    "dup",
    "else",
    "field",
    "fn",
    "fn_boundary",
    "from_result",
    "gen_lazy",
    "gen_strict",
    "global",
    "handle",
    "host_prim",
    "host_service",
    "label",
    "layer_merge",
    "layer_op",
    "layer_run",
    "layer_succeed",
    "lazy_force",
    "lazy_make",
    "lit",
    "loop",
    "loop_continue",
    "loop_exit",
    "match",
    "match_branch",
    "match_fail",
    "match_flag",
    "method",
    "neg",
    "not",
    "perform",
    "prim",
    "project",
    "project_owned",
    "raise",
    "read_cell",
    "record",
    "recovery",
    "ref_get",
    "ref_make",
    "ref_modify",
    "ref_same",
    "ref_set",
    "rethrow",
    "return",
    "return_unit",
    "reuse",
    "reuse_record",
    "scope_add_close",
    "scope_add_finalizer",
    "scope_current",
    "scope_run",
    "seq_next",
    "seq_of_list",
    "seq_open",
    "seq_to_list",
    "service_tag",
    "str",
    "str_pred",
    "structure",
    "tail_apply",
    "tail_call",
    "task",
    "try",
    "unbox_borrow",
    "unbox_consume",
    "unwrap_option",
    "update",
    "update_cell",
    "var_get",
    "var_make",
    "var_set",
    "within",
    "write_cell",
    "yield",
];

/// Highlights `text` for `kind` using ANSI colors when `color` is `true`.
/// Returns `text` unchanged (zero ANSI escapes) when `color` is `false`.
#[must_use]
pub(super) fn highlight(kind: CodeViewKind, text: &str, color: bool) -> String {
    if !color {
        return text.to_owned();
    }
    let mut out = String::with_capacity(text.len() + text.len() / 4);
    for (idx, line) in text.lines().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        highlight_line(kind, line, &mut out);
    }
    out
}

fn highlight_line(kind: CodeViewKind, line: &str, out: &mut String) {
    if line.starts_with('…') {
        push_colored(out, DIM, line);
        return;
    }
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if let Some(comment) = line_comment_start(kind, &line[i..]) {
            if kind == CodeViewKind::Bytecode
                && (comment.contains("[fused:") || comment.contains("[native-region:"))
            {
                push_colored(out, ANNOTATION, comment);
            } else {
                push_colored(out, COMMENT, comment);
            }
            return;
        }
        let b = bytes[i];
        if b == b'"' || b == b'\'' || (kind == CodeViewKind::Js && b == b'`') {
            let end = scan_string(bytes, i, b);
            push_colored(out, STRING, &line[i..end]);
            i = end;
        } else if b.is_ascii_digit() {
            let end = scan_number(bytes, i);
            push_colored(out, NUMBER, &line[i..end]);
            i = end;
        } else if b.is_ascii_alphabetic() || b == b'_' {
            let end = scan_ident(bytes, i);
            let word = &line[i..end];
            if kind == CodeViewKind::Bytecode && is_bc_register_or_fn(word) {
                push_colored(out, REGISTER, word);
            } else if keywords_for(kind).contains(&word) {
                push_colored(out, KEYWORD, word);
            } else {
                out.push_str(word);
            }
            i = end;
        } else {
            let ch = line[i..].chars().next().expect("valid UTF-8 char");
            out.push(ch);
            i += ch.len_utf8();
        }
    }
}

fn line_comment_start(kind: CodeViewKind, rest: &str) -> Option<&str> {
    match kind {
        CodeViewKind::Js | CodeViewKind::Go if rest.starts_with("//") => Some(rest),
        CodeViewKind::Lua if rest.starts_with("--") => Some(rest),
        CodeViewKind::Bytecode | CodeViewKind::Ir if rest.starts_with(';') => Some(rest),
        _ => None,
    }
}

fn keywords_for(kind: CodeViewKind) -> &'static [&'static str] {
    match kind {
        CodeViewKind::Js => JS_KEYWORDS,
        CodeViewKind::Go => GO_KEYWORDS,
        CodeViewKind::Lua => LUA_KEYWORDS,
        CodeViewKind::Ir => IR_KEYWORDS,
        CodeViewKind::Bytecode => BC_KEYWORDS,
    }
}

fn is_bc_register_or_fn(word: &str) -> bool {
    let bytes = word.as_bytes();
    bytes.len() >= 2 && matches!(bytes[0], b'r' | b'f') && bytes[1..].iter().all(u8::is_ascii_digit)
}

fn scan_string(bytes: &[u8], start: usize, quote: u8) -> usize {
    let mut i = start + 1;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            i += 2;
            continue;
        }
        if bytes[i] == quote {
            return i + 1;
        }
        i += 1;
    }
    bytes.len()
}

fn scan_number(bytes: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < bytes.len()
        && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'.' || bytes[i] == b'_')
    {
        i += 1;
    }
    i
}

fn scan_ident(bytes: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        i += 1;
    }
    i
}

fn push_colored(out: &mut String, color: &str, text: &str) {
    out.push_str(color);
    out.push_str(text);
    out.push_str(RESET);
}
