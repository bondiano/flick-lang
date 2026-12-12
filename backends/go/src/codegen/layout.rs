//! The layout of the Go code: documents for calls, composite literals,
//! blocks and closures, and printing a file as gofmt indents, with tabs.
//!
//! A statement is kept with the newline before it, so that a `//line`
//! directive can bring its own newline at column 0, where Go reads it.

use std::borrow::Borrow;
use std::cell::RefCell;
use std::fmt::{self, Write};
use std::iter;

use flick_pretty::{
    Document, DocumentArena, Documentable, Indentation, NextBreakFitsMode, Position, docvec,
};

use super::go_type::GoType;
use super::shape::Types;
use crate::inline::used_outer_locals;

/// The columns of one level of nesting, written as a tab.
pub(super) const INDENT: usize = 4;
/// The width the printer keeps lines to where it can.
const WIDTH: usize = 100;

/// A Go expression, whether it is atomic (a name or a literal whose evaluation
/// can move later without anyone noticing), and whether Go permits it as a
/// standalone expression statement (`f(...)`, never a type conversion or built-in
/// `len`/`append`/`make`).
#[derive(Debug, Clone, Copy)]
pub(super) struct Code<'a> {
    pub(super) doc: Document<'a>,
    pub(super) atomic: bool,
    pub(super) call_stmt: bool,
}

impl<'a> Code<'a> {
    /// The code `text` of a name or a literal, copied into the arena.
    pub(super) fn leaf(a: &'a DocumentArena<'a>, text: &str) -> Self {
        Code {
            doc: a.text(a.alloc_str(text)),
            atomic: atomic(text),
            call_stmt: false,
        }
    }

    /// A Go function or method call valid in statement position.
    pub(super) fn call(doc: Document<'a>) -> Self {
        Code {
            doc,
            atomic: false,
            call_stmt: true,
        }
    }
}

/// Code built of parts is neither atomic nor assumed to be a call statement.
impl<'a> From<Document<'a>> for Code<'a> {
    fn from(doc: Document<'a>) -> Self {
        Code {
            doc,
            atomic: false,
            call_stmt: false,
        }
    }
}

/// An item in a block's statement buffer: an emitted statement/directive or a
/// candidate `_ = ident` guard kept only if `ident` has zero reads in the block.
#[derive(Debug, Clone, Copy)]
pub(super) enum StmtItem<'a> {
    Doc(Document<'a>),
    Guard(&'a str),
}

impl<'a> From<Document<'a>> for StmtItem<'a> {
    fn from(doc: Document<'a>) -> Self {
        StmtItem::Doc(doc)
    }
}

impl<'a> Documentable<'a> for Code<'a> {
    fn to_doc(self, _: &'a DocumentArena<'a>) -> Document<'a> {
        self.doc
    }
}

/// Whether moving the evaluation of `go` later is unobservable: a name or
/// a literal.
fn atomic(go: &str) -> bool {
    let name = go
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && go
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.');
    name || go.starts_with('"') && !go[1..].contains('"')
        || go.starts_with("int32(")
        || go.starts_with("float64(")
}

/// `open`, the items separated by commas, then `close`: on one line when
/// they fit, else one per line with the trailing comma Go then requires.
/// Only the last item may hug `close`, as a closure does: the others are
/// measured in full.
pub(super) fn list<'a>(
    a: &'a DocumentArena<'a>,
    open: impl Documentable<'a>,
    items: impl IntoIterator<Item = Document<'a>>,
    close: &'a str,
) -> Document<'a> {
    let mut items = items.into_iter().peekable();
    if items.peek().is_none() {
        return docvec![a, open, close];
    }
    let items = iter::from_fn(|| {
        let item = items.next()?;
        Some(if items.peek().is_some() {
            item.next_break_fits(a, NextBreakFitsMode::Disabled)
        } else {
            item
        })
    });
    let items = a.join(items, a.break_(",", ", "));
    // a closure hugging the parentheses keeps its body at the call's indentation
    let items = docvec![a, a.break_("", ""), items].nest_if_broken(a, INDENT);
    docvec![a, open, items, a.break_(",", ""), close].group(a)
}

/// The call of `f` with `args`.
pub(super) fn call<'a>(
    a: &'a DocumentArena<'a>,
    f: impl Documentable<'a>,
    args: impl IntoIterator<Item = Document<'a>>,
) -> Document<'a> {
    list(a, docvec![a, f, "("], args, ")")
}

/// A statement, on a line of its own.
pub(super) fn statement<'a>(a: &'a DocumentArena<'a>, stmt: impl Documentable<'a>) -> Document<'a> {
    docvec![a, a.line(), stmt]
}

/// A `//line` directive: Go names what follows by `path` and `line`.
pub(super) fn directive<'a>(a: &'a DocumentArena<'a>, path: &'a str, line: u32) -> Document<'a> {
    docvec![a, a.line(), "//line ", path, ":", line].set_nesting(a, 0)
}

fn raw_block_doc<'a>(
    a: &'a DocumentArena<'a>,
    stmts: impl IntoIterator<Item = Document<'a>>,
) -> Document<'a> {
    let mut stmts = stmts.into_iter().peekable();
    if stmts.peek().is_none() {
        return a.text("{}");
    }
    docvec![a, "{", a.concat(stmts).nest(a, INDENT), a.line(), "}"]
}

/// Resolves deferred `StmtItem::Guard` entries against actual Go reads in the
/// lexical block, emitting `_ = ident` only when `ident` has zero reads.
pub(super) fn finish_stmts<'a, I>(
    a: &'a DocumentArena<'a>,
    stmts: impl IntoIterator<Item = I>,
) -> Vec<Document<'a>>
where
    I: Into<StmtItem<'a>>,
{
    let items: Vec<StmtItem<'a>> = stmts.into_iter().map(Into::into).collect();
    if !items.iter().any(|item| matches!(item, StmtItem::Guard(_))) {
        return items
            .into_iter()
            .filter_map(|item| match item {
                StmtItem::Doc(doc) => Some(doc),
                StmtItem::Guard(_) => None,
            })
            .collect();
    }
    let docs_only: Vec<Document<'a>> = items
        .iter()
        .filter_map(|item| match item {
            StmtItem::Doc(doc) => Some(*doc),
            StmtItem::Guard(_) => None,
        })
        .collect();
    let probe = raw_block_doc(a, docs_only).to_pretty_string(usize::MAX / 2);
    let used = used_outer_locals(&probe);
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        match item {
            StmtItem::Doc(doc) => out.push(doc),
            StmtItem::Guard(ident) => {
                if !used.contains(ident) {
                    out.push(statement(a, docvec![a, "_ = ", ident]));
                }
            }
        }
    }
    out
}

/// A block of statements, each on its own line.
pub(super) fn block<'a, I>(
    a: &'a DocumentArena<'a>,
    stmts: impl IntoIterator<Item = I>,
) -> Document<'a>
where
    I: Into<StmtItem<'a>>,
{
    raw_block_doc(a, finish_stmts(a, stmts))
}

/// A block of the one statement `stmt`.
pub(super) fn single<'a>(a: &'a DocumentArena<'a>, stmt: impl Documentable<'a>) -> Document<'a> {
    raw_block_doc(a, [statement(a, stmt)])
}

/// `if test { then } else { other }`, of a test that is a Go `bool`.
pub(super) fn if_else<'a, I1, I2>(
    a: &'a DocumentArena<'a>,
    test: Document<'a>,
    then: impl IntoIterator<Item = I1>,
    other: impl IntoIterator<Item = I2>,
) -> Document<'a>
where
    I1: Into<StmtItem<'a>>,
    I2: Into<StmtItem<'a>>,
{
    docvec![
        a,
        "if ",
        test,
        " ",
        block(a, then),
        " else ",
        block(a, other)
    ]
}

/// `{ s1; s2 }`, or the statements on lines of their own when they do not
/// fit. The statements carry no newline of their own.
pub(super) fn inline<'a>(
    a: &'a DocumentArena<'a>,
    stmts: impl IntoIterator<Item = Document<'a>>,
) -> Document<'a> {
    let stmts = a.join(stmts, a.break_("", "; "));
    let body = docvec![a, a.break_("", " "), stmts].nest(a, INDENT);
    docvec![a, "{", body, a.break_("", " "), "}"].group(a)
}

/// The function literal `head { stmts }` of an `inline` body. As the last
/// argument of a call it hugs the parentheses: the call stays on its line
/// and only the body breaks.
pub(super) fn closure<'a>(
    a: &'a DocumentArena<'a>,
    head: impl Documentable<'a>,
    stmts: impl IntoIterator<Item = Document<'a>>,
) -> Document<'a> {
    docvec![a, head, " ", inline(a, stmts)].next_break_fits(a, NextBreakFitsMode::Enabled)
}

/// Conditions joined by `&&`, the line broken after each operator when
/// they do not fit; the conditions after the first are indented.
pub(super) fn conjunction<'a>(a: &'a DocumentArena<'a>, conds: Vec<Document<'a>>) -> Document<'a> {
    let mut conds = conds.into_iter();
    let first = conds.next().unwrap_or(a.empty());
    let rest = a.concat(conds.map(|cond| docvec![a, " &&", a.break_("", " "), cond]));
    docvec![a, first, rest.nest(a, INDENT)].group(a)
}

/// The parameter list of a Go function taking the hidden fiber, then
/// `names`, each a `Value`, independently of its language stages.
pub(super) fn signature<S: Borrow<str>>(names: &[S]) -> String {
    let params = param_list(names);
    if params.is_empty() {
        "fb *flickrt.Fiber".to_owned()
    } else {
        format!("fb *flickrt.Fiber, {params}")
    }
}

/// The parameter list of a Go function taking the hidden fiber, `dicts`
/// dictionaries, then parameters of `types`: each of the Go type it has
/// there, a `Value` when it has none.
pub(super) fn typed_signature(names: &[&str], dicts: usize, types: &Types) -> String {
    typed_signature_with_fiber(names, dicts, types, true)
}

/// Like [`typed_signature`], optionally omitting `fb *flickrt.Fiber` when
/// `takes_fiber` is `false`.
pub(super) fn typed_signature_with_fiber(
    names: &[&str],
    dicts: usize,
    types: &Types,
    takes_fiber: bool,
) -> String {
    if types.nullary {
        return if takes_fiber {
            signature(&names[..dicts])
        } else {
            param_list(&names[..dicts])
        };
    }
    if !types.any() {
        return if takes_fiber {
            signature(names)
        } else {
            param_list(names)
        };
    }
    let mut parts = Vec::with_capacity(usize::from(takes_fiber) + names.len());
    if takes_fiber {
        parts.push("fb *flickrt.Fiber".to_owned());
    }
    for (i, name) in names.iter().enumerate() {
        let ty = i
            .checked_sub(dicts)
            .and_then(|p| types.param(p))
            .map_or_else(|| "flickrt.Value".to_owned(), GoType::go_type);
        parts.push(format!("{name} {ty}"));
    }
    parts.join(", ")
}

/// The parameter list of Go function taking `names`, each a `Value`.
pub(super) fn param_list<S: Borrow<str>>(names: &[S]) -> String {
    if names.is_empty() {
        String::new()
    } else {
        format!("{} flickrt.Value", names.join(", "))
    }
}

/// The `//line` directive naming the Go file `file` again for what follows.
/// The number of the line after it is only known while printing: `print`
/// writes it at the cursor.
pub(super) fn named_again<'a>(a: &'a DocumentArena<'a>, file: String) -> Document<'a> {
    docvec![a, a.line(), "//line ", file, ":", a.cursor(0)]
}

/// The text of a Go file.
pub(super) fn print(doc: Document<'_>) -> String {
    let out = RefCell::new(String::new());
    // the cursors of `named_again`: the 1-based number of the next line
    let mut number = |_, at: Position| {
        let _ = write!(out.borrow_mut(), "{}", at.line + 2);
    };
    // writing into a `String` never fails
    let _ = doc.pretty_print_with(
        WIDTH,
        Indentation::Tabs { width: INDENT },
        &mut Shared(&out),
        &mut number,
    );
    out.into_inner()
}

/// The output `print` and its observer both write into.
struct Shared<'s>(&'s RefCell<String>);

impl Write for Shared<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0.borrow_mut().push_str(text);
        Ok(())
    }
}
