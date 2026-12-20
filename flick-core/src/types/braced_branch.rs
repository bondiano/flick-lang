//! A branch of an `if` in braces holds statements when it updates `let mut`
//! bindings or runs control flow, and acts as an unambiguous record literal
//! when it contains only record field entries and none of its labels resolve
//! to an in-scope `let mut` variable. Genuine ambiguity with `let mut`
//! bindings reports `FLICK-T074` with a safe fix that parenthesizes the record.

use std::ptr;

use super::Checker;
use super::mutation::Binding;
use super::records::braced_record_entry;
use super::ty::Type;
use crate::diagnostics::{Diagnostic, Edit, codes};
use crate::source::Span;
use crate::syntax::cst::{Element, Node};
use crate::syntax::kind::SyntaxKind as K;

/// How a braced `if` branch should be type-checked.
pub(super) enum BracedBranch {
    /// Ordinary statement block (or an already-parsed `RecordExpr` spread).
    Statements,
    /// Genuine ambiguity with an in-scope `let mut` variable: `FLICK-T074`
    /// has already been emitted.
    Ambiguous,
    /// Unambiguous record literal written directly in braces after `then`/`else`.
    RecordLiteral,
}

impl Checker<'_> {
    /// Classifies `block`, a branch of the `if` at `node`:
    /// - `{ ...r; ... }` is already parsed as `RecordExpr` inside `Block` and
    ///   passes through directly (`Statements`, no `FLICK-T074`).
    /// - In a valued `if ... then { ... } else ...`, a braced body made solely
    ///   of `label = expr` / punned `label` entries (not a single bare name)
    ///   is accepted as `RecordLiteral` when no left-hand label resolves to a
    ///   `let mut` binding and there is record evidence (non-`let` label,
    ///   self-assignment `x = x`, punned entry, expected record type, or
    ///   record sibling branch).
    /// - When a left-hand label resolves to `let mut` AND the body also shows
    ///   record evidence or expects a record, reports `FLICK-T074` with a safe
    ///   fix wrapping the braces in parentheses.
    #[inline(never)]
    pub(super) fn classify_braced_branch(
        &mut self,
        node: &Node,
        block: &Node,
        expected: &Type,
    ) -> BracedBranch {
        let Some((open, close)) = braces_around(node, block) else {
            return BracedBranch::Statements;
        };
        if !node.has_token(K::ElseKw) {
            return BracedBranch::Statements;
        }
        let stmts: Vec<&Node> = block.nodes().collect();
        if stmts.is_empty() {
            return if self.expects_record_type(expected)
                || self.sibling_branch_is_record(node, block)
            {
                BracedBranch::RecordLiteral
            } else {
                BracedBranch::Statements
            };
        }
        let mut mut_assigns = 0usize;
        let mut total_assigns = 0usize;
        let mut punned_count = 0usize;
        let mut field_evidence = false;
        let mut labels: Vec<&str> = Vec::with_capacity(stmts.len());
        for stmt in &stmts {
            let Some((label, value)) = braced_record_entry(stmt) else {
                return BracedBranch::Statements;
            };
            // A record cannot repeat a label, so `{ n = 1; n }` updates `n`
            // and then yields it.
            let label_text = label.text(self.text);
            if labels.contains(&label_text) {
                return BracedBranch::Statements;
            }
            labels.push(label_text);
            if stmt.kind == K::NameExpr {
                punned_count += 1;
                field_evidence = true;
                continue;
            }
            total_assigns += 1;
            let itself = || self.text_of(value) == label_text;
            match self.cx.locals.iter().rev().find(|l| l.name == label_text) {
                Some(local) if local.binding == Binding::Mut => mut_assigns += 1,
                Some(local) => field_evidence |= local.binding == Binding::Other || itself(),
                None => field_evidence = true,
            }
        }
        if total_assigns == 0 {
            // A single bare identifier `{ x }` in an `if` branch is a braced
            // expression block returning `x`, not a 1-field punned record.
            return if punned_count >= 2 {
                BracedBranch::RecordLiteral
            } else {
                BracedBranch::Statements
            };
        }
        let expects_record =
            self.expects_record_type(expected) || self.sibling_branch_is_record(node, block);
        if mut_assigns > 0 {
            if field_evidence || expects_record {
                self.emit_ambiguous_braced_record(open, close);
                return BracedBranch::Ambiguous;
            }
            return BracedBranch::Statements;
        }
        if field_evidence || expects_record {
            BracedBranch::RecordLiteral
        } else {
            BracedBranch::Statements
        }
    }

    /// Checks a braced `if` branch classified as an unambiguous record literal.
    pub(super) fn check_braced_record(&mut self, block: &Node, expected: &Type) {
        self.typing.braced_records.insert(block.range());
        let (target, _) = self.whnf_captured(expected);
        if self.check_storage_literal(block, &target) {
            return;
        }
        if let Type::Record(row) = &target {
            let actual = self.check_record(block, row, expected);
            let actual = self.storage_value(block, actual);
            self.note_value(block.range(), &actual);
            return;
        }
        let actual = self.record(block, None);
        let actual = self.storage_value(block, actual);
        self.note_value(block.range(), &actual);
        self.expect_storage_value(&actual, expected, self.span(block));
    }

    /// Checks one branch of a valued `if` expression, handling braced records,
    /// ambiguous `let mut` braces (`FLICK-T074`), and ordinary blocks.
    pub(super) fn check_if_branch(
        &mut self,
        if_node: &Node,
        branch: &Node,
        expected: &Type,
    ) -> bool {
        match self.classify_braced_branch(if_node, branch, expected) {
            BracedBranch::Ambiguous => false,
            BracedBranch::RecordLiteral => {
                self.check_braced_record(branch, expected);
                true
            }
            BracedBranch::Statements => {
                self.check(branch, expected);
                true
            }
        }
    }

    fn emit_ambiguous_braced_record(&mut self, open: u32, close: u32) {
        let at = |place: u32| Span::new(self.file, place, place);
        let edits = vec![
            Edit {
                span: at(open),
                replacement: "(".to_owned(),
            },
            Edit {
                span: at(close),
                replacement: ")".to_owned(),
            },
        ];
        let diagnostic = Diagnostic::error(
            codes::T074,
            "braces after `then` or `else` are ambiguous with `let mut` assignments here; put the record in parentheses",
            Span::new(self.file, open, close),
        );
        (self.diagnostics)
            .push(diagnostic.with_safe_fix(|| ("put the record in parentheses", edits)));
    }

    fn expects_record_type(&self, expected: &Type) -> bool {
        let bare = self.whnf(expected);
        matches!(bare, Type::Record(_)) || self.storage_shape(&bare).is_some()
    }

    fn sibling_branch_is_record(&self, if_node: &Node, current: &Node) -> bool {
        if_node
            .nodes()
            .skip(1)
            .filter(|branch| !ptr::eq(*branch, current))
            .any(|branch| self.branch_is_explicit_record(branch))
    }

    fn branch_is_explicit_record(&self, node: &Node) -> bool {
        match node.kind {
            K::RecordExpr => true,
            K::ParenExpr => node
                .nodes()
                .next()
                .is_some_and(|inner| self.branch_is_explicit_record(inner)),
            K::Block => {
                if self.typing.braced_records.contains(&node.range()) {
                    return true;
                }
                let mut stmts = node.nodes();
                match (stmts.next(), stmts.next()) {
                    (Some(one), None) => self.branch_is_explicit_record(one),
                    _ => false,
                }
            }
            K::IfExpr => node
                .nodes()
                .skip(1)
                .any(|branch| self.branch_is_explicit_record(branch)),
            _ => false,
        }
    }

    /// Whether every statement of `block` assigns, none a `let mut`
    /// variable, and one a field: a name not in scope or, with `valued`, a
    /// name no `let` binds, or the name itself. Used by `result { … }`
    /// migration diagnostics.
    pub(super) fn assigns_fields(&self, block: &Node, valued: bool) -> bool {
        let mut field = false;
        for statement in block.nodes() {
            let target = (statement.kind == K::AssignStmt && statement.has_token(K::Eq))
                .then(|| statement.nodes().next())
                .flatten();
            let token = target.and_then(|t| t.child_tokens().find(|t| t.kind == K::Ident));
            let Some(token) = token else {
                return false;
            };
            let name = token.text(self.text);
            let itself = || {
                statement
                    .nodes()
                    .nth(1)
                    .is_some_and(|value| self.text_of(value) == name)
            };
            match self.cx.locals.iter().rev().find(|l| l.name == name) {
                Some(local) if local.binding == Binding::Mut => return false,
                Some(local) => field |= valued && (local.binding == Binding::Other || itself()),
                None => field = true,
            }
        }
        field
    }
}

/// Where the `{` before `block` starts and the `}` after it ends, among
/// the children of `node`.
fn braces_around(node: &Node, block: &Node) -> Option<(u32, u32)> {
    let index = node
        .children
        .iter()
        .position(|child| matches!(child, Element::Node(n) if ptr::eq(n, block)))?;
    let token = |element: &Element| match element {
        Element::Token(t) if !t.kind.is_trivia() => Some(*t),
        _ => None,
    };
    let open = node.children[..index].iter().rev().find_map(token)?;
    let close = node.children[index + 1..].iter().find_map(token)?;
    (open.kind == K::LBrace && close.kind == K::RBrace).then_some((open.start, close.end))
}

#[cfg(test)]
mod tests {
    use crate::diagnostics::{Diagnostic, Severity, codes};
    use crate::source::SourceMap;
    use crate::types::lint_tests::assert_fix;

    fn errors(src: &str) -> Vec<Diagnostic> {
        let mut sources = SourceMap::default();
        let file = sources.add("Probe.fl", src.to_owned());
        crate::check(&sources, file)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .collect()
    }

    #[test]
    fn unambiguous_records_in_if_branches_check_without_parentheses() {
        let src = "module App.IfRecords exposing (..)\n\
            type alias Item = { title : String; done : Bool }\n\
            finish : Item -> Item\n\
            let finish item = if item.done then item else { ...item; done = true }\n\
            first : Bool -> { id : Int; name : String }\n\
            let first yes = if yes then { id = 1; name = \"Ada\" } else { id = 2; name = \"Bo\" }\n\
            named : Int -> String -> Bool -> { id : Int; name : String }\n\
            let named id name yes = if yes then { id = id; name = name } else { id = 0; name = \"\" }\n\
            punned : Int -> String -> Bool -> { id : Int; name : String }\n\
            let punned id name yes = if yes then { id; name } else { id = 0; name = \"\" }\n";
        let errs = errors(src);
        assert!(errs.is_empty(), "{errs:#?}");
    }

    #[test]
    fn braced_mut_assignment_blocks_still_work() {
        let src = r#"module App.MutBlock exposing (..)
ordered : Int -> Int -> (Int, Int)
let ordered a b =
  let mut low = a
  let mut high = b
  if low > high then {
    low = b
    high = a
  }
  (low, high)

signed : Int -> (String, Int)
let signed n =
  let mut sign = "+"
  let mut size = n
  if n < 0 then {
    sign = "-"
    size = 0 - n
  } else {
    sign = "+"
    size = n
  }
  (sign, size)
"#;
        let errs = errors(src);
        assert!(errs.is_empty(), "{errs:#?}");
    }

    #[test]
    fn a_branch_that_updates_a_variable_and_then_names_it_is_a_block() {
        let src = r"module App.UpdateThenYield exposing (..)
pick : Bool -> Int
let pick flag =
  let mut n = 0
  let chosen = if flag then { n = 1; n } else { n = 2; n }
  chosen
";
        let errs = errors(src);
        assert!(errs.is_empty(), "{errs:#?}");
    }

    #[test]
    fn single_bare_ident_in_braces_stays_an_expression_block() {
        let src = r"module App.SingleExpr exposing (..)
pick : Bool -> Int -> Int -> Int
let pick ok a b = if ok then { a } else { b }
";
        let errs = errors(src);
        assert!(errs.is_empty(), "{errs:#?}");
    }

    /// Ambiguous braces where a label is an in-scope `let mut` variable still
    /// emit `FLICK-T074` and fix by adding parentheses.
    #[test]
    fn ambiguous_mut_record_in_if_branch_is_put_in_parentheses() {
        let header = "pick : Bool -> { id : Int; name : String }\nlet pick yes =\n  let mut id = 0\n  ignore id\n";
        assert_fix(
            &format!(
                "{header}  if yes then {{ id = 1; name = \"Ada\" }} else ({{ id = 0; name = \"\" }})\n"
            ),
            "FLICK-T074",
            &format!(
                "{header}  if yes then ({{ id = 1; name = \"Ada\" }}) else ({{ id = 0; name = \"\" }})\n"
            ),
        );

        let all_mut_typed = r"module App.Ambig exposing (..)
pick : Bool -> { a : Int }
let pick yes =
  let mut a = 0
  ignore a
  if yes then { a = 1 } else ({ a = 2 })
";
        let errs = errors(all_mut_typed);
        assert!(errs.iter().any(|d| d.code == codes::T074), "{errs:#?}");
    }
}
