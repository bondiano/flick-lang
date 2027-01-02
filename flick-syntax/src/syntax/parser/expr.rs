//! Expressions and block statements.

use super::conditional::if_expr;
use super::control::{control_expr, defer_stmt, is_defer_head, while_ahead};
pub(super) use super::expr_blocks::{
    ArrowPatternMode, for_expr, pattern_arrow_ahead, starts_expr_at,
};
use super::expr_blocks::{at_and, do_expr};
use super::handlers::{catch_expr, match_expr, provide_expr, try_expr};
use super::use_stmt::{at_use, use_stmt};
use super::{Ctx, Done, K, Parser, accessor, decl, pack, pattern, plugin, sections};
use crate::diagnostics::codes;
use crate::syntax::heads::OPEN;

/// A statement of a block: `let`, a local signature, an assignment, `use`
/// or an expression.
pub(super) fn stmt(p: &mut Parser) {
    match p.current() {
        K::LetKw => decl::let_decl(p),
        K::Ident if at_use(p) => use_stmt(p),
        K::Ident if p.nth(1) == K::Colon => decl::signature(p),
        K::Ident if p.nth(1).is_assign_op() => assign_stmt(p),
        _ => {
            if let Some(target) = expr(p)
                && p.current().is_assign_op()
                && matches!(p.kind_of(target), Some(K::FieldExpr | K::IndexExpr))
            {
                let assignment = p.precede(target);
                p.bump();
                p.body(K::Block, stmt);
                p.complete(assignment, K::AssignStmt);
            }
        }
    }
}

/// `name = value`: the name is a `NameExpr`, as any use of it.
fn assign_stmt(p: &mut Parser) {
    let m = p.start();
    let name = p.start();
    p.bump();
    p.complete(name, K::NameExpr);
    p.bump();
    p.body(K::Block, stmt);
    p.complete(m, K::AssignStmt);
}

pub(super) fn expr(p: &mut Parser) -> Option<Done> {
    let lhs = expr_bp(p, 2)?;
    if p.at(K::CatchKw) {
        Some(catch_expr(p, lhs))
    } else {
        Some(lhs)
    }
}

/// Operand of a prefix operator: binds tighter than `*`, looser than `**`.
const PREFIX_OPERAND: u8 = 22;

/// A range binds looser than `++` and arithmetic, tighter than comparisons.
const RANGE: (u8, u8) = (13, 14);

fn is_comparison(kind: K) -> bool {
    matches!(kind, K::EqEq | K::NotEq | K::Lt | K::Le | K::Gt | K::Ge)
}

pub(super) fn expr_bp(p: &mut Parser, min_bp: u8) -> Option<Done> {
    if !p.enter() {
        return None;
    }
    let mut lhs = prefix(p);
    while let Some(done) = lhs {
        let op = p.current();
        if op == K::LArrow {
            let m = p.precede(done);
            let span = p.here_span();
            p.error_at(
                codes::S013,
                span,
                "`<-` binds only in `do` and `for`: bind with `let`, or write `a < -1` for a comparison"
                    .into(),
            );
            p.bump();
            expr_bp(p, 2);
            lhs = Some(p.complete(m, K::Error));
            break;
        }
        if matches!(op, K::DotDot | K::DotDotLt) {
            if RANGE.0 < min_bp {
                break;
            }
            let m = p.precede(done);
            p.bump();
            // `a..` has no end; `a..<` needs one
            if op == K::DotDotLt || at_operand_start(p) {
                expr_bp(p, RANGE.1);
            }
            lhs = Some(p.complete(m, K::RangeExpr));
            if matches!(p.current(), K::DotDot | K::DotDotLt) {
                let span = p.here_span();
                p.error_at(
                    codes::S007,
                    span,
                    "ranges do not chain: a range is `a..b`, `a..<b` or `a..`".into(),
                );
            }
            continue;
        }
        let Some((left, right)) = op.binding_power() else {
            break;
        };
        if left < min_bp {
            break;
        }
        if p.nth(1) == K::RParen {
            sections::left(p, op);
            break;
        }
        let m = p.precede(done);
        p.bump();
        expr_bp(p, right);
        lhs = Some(p.complete(m, K::BinExpr));
        if is_comparison(op) && is_comparison(p.current()) {
            let span = p.here_span();
            p.error_at(
                codes::S007,
                span,
                "comparison operators do not chain; combine the comparisons with `&&`".into(),
            );
        }
    }
    p.leave();
    lhs
}

fn prefix(p: &mut Parser) -> Option<Done> {
    // `lazy e` binds as `await e` does; `lazy { … }` is a block, as `task`
    if p.at(K::LazyKw) && p.nth(1) != K::LBrace {
        let m = p.start();
        p.bump();
        sections::barrier(p, |p| expr_bp(p, PREFIX_OPERAND));
        return Some(p.complete(m, K::LazyExpr));
    }
    if matches!(
        p.current(),
        K::Minus | K::NotKw | K::AwaitKw | K::IgnoreKw | K::EchoKw
    ) {
        let m = p.start();
        let bare = p.at(K::EchoKw) || p.at(K::NotKw);
        p.bump();
        // a bare `echo` or `not`, as in `x |> echo` or `List.map not xs`, is a function
        if !bare || at_operand_start(p) {
            expr_bp(p, PREFIX_OPERAND);
        }
        return Some(p.complete(m, K::PrefixExpr));
    }
    match p.current() {
        K::Ident if p.at_word("pack") && pack::pack_ahead(p) => Some(pack::pack_expr(p)),
        K::Ident if p.at_word("unpack") && pack::unpack_ahead(p) => Some(pack::unpack_expr(p)),
        K::Ident if is_defer_head(p) => Some(defer_stmt(p)),
        K::Ident if !p.flags.no_brace && p.at_word("loop") && p.nth(1) == K::LBrace => {
            Some(control_expr(p))
        }
        K::Ident if p.at_word("while") && while_ahead(p) => Some(control_expr(p)),
        K::Label | K::BreakKw | K::ContinueKw => Some(control_expr(p)),
        K::FunKw | K::Backslash => Some(fun_expr(p)),
        K::MatchKw => Some(match_expr(p)),
        K::TryKw => Some(try_expr(p)),
        K::IfKw => Some(if_expr(p)),
        K::Bang => {
            let span = p.here_span();
            p.error_at(
                codes::S010,
                span,
                "Flick uses `not` instead of `!` for boolean negation".into(),
            );
            let m = p.start();
            p.bump();
            if at_operand_start(p) {
                expr_bp(p, PREFIX_OPERAND);
            }
            Some(p.complete(m, K::Error))
        }
        K::Lt if is_jsx(p) => Some(not_in_v1(
            p,
            "Flick has no JSX `<…>`: build UI with `ui { … }` or `Ui` functions",
        )),
        _ => app(p),
    }
}

/// Whether the next token can start the operand of a prefix operator.
pub(super) fn at_operand_start(p: &Parser) -> bool {
    at_arg_start(p)
        || matches!(
            p.current(),
            K::Label
                | K::Minus
                | K::NotKw
                | K::AwaitKw
                | K::LazyKw
                | K::IgnoreKw
                | K::EchoKw
                | K::FunKw
                | K::Backslash
                | K::MatchKw
                | K::TryKw
                | K::IfKw
                | K::DoKw
                | K::ForKw
        )
}

fn is_jsx(p: &Parser) -> bool {
    let next = p.toks[p.pos + 1];
    matches!(next.kind, K::Ident | K::Con | K::Gt) && next.start == p.raw().end
}

/// Reports a construct from other ML languages that Flick does not have, and
/// skips the statement.
fn not_in_v1(p: &mut Parser, message: &str) -> Done {
    let span = p.here_span();
    p.error_at(codes::S010, span, message.into());
    let m = p.start();
    while p.sep().is_none() && !(p.raw().kind.is_closer() && p.in_brackets()) {
        p.bump();
    }
    p.complete(m, K::Error)
}

fn app(p: &mut Parser) -> Option<Done> {
    let head = postfix(p)?;
    let more = |p: &Parser| at_arg_start(p) && !p.missing_record_separator();
    if !more(p) && !at_children(p) {
        return Some(head);
    }
    let m = p.precede(head);
    let mut has_hole = false;
    let mut placeholder = None;
    while more(p) && !at_children(p) {
        if p.at(K::Placeholder) {
            placeholder.get_or_insert(p.here_span());
        }
        argument(p, &mut has_hole);
    }
    if has_hole && let Some(span) = placeholder {
        let message =
            "an application with a `_` hole cannot also take a numbered placeholder: number both";
        p.error_at(codes::S024, span, message.into());
        sections::spoil(p);
    }
    if at_children(p) {
        children(p);
    }
    Some(p.complete(m, K::AppExpr))
}

/// Whether the lines of a call's children start here: where a block asks for
/// them, a line that goes on with the call and starts an expression. Inside
/// brackets a line break means nothing, as everywhere.
fn at_children(p: &Parser) -> bool {
    p.line_children
        && p.raw().line_start
        && !matches!(p.ctx.last(), Some((Ctx::Bracket, _, _)))
        && p.current() != K::Minus
        && at_operand_start(p)
}

/// The lines under a call, each an expression of its own: a block at the
/// column of the first, whose deeper lines are the children of a line.
fn children(p: &mut Parser) {
    let m = p.start();
    p.push_aligned_here();
    p.items(
        |p| {
            expr(p);
        },
        false,
        |_| false,
    );
    p.pop();
    p.complete(m, K::Children);
}

pub(super) fn at_arg_start(p: &Parser) -> bool {
    match p.current() {
        K::Ident => !at_and(p),
        K::Con
        | K::Number
        | K::BigInt
        | K::String
        | K::StringStart
        | K::TrueKw
        | K::FalseKw
        | K::LParen
        | K::LBracket
        | K::TaskKw
        | K::TodoKw
        | K::ScopeKw
        | K::MutKw
        | K::ProvideKw
        | K::Underscore
        | K::Placeholder
        // a bare `not`, the function: `List.map not xs`
        | K::NotKw
        // an accessor, even a dot alone
        | K::Dot => true,
        K::LazyKw => p.nth(1) == K::LBrace,
        K::LBrace => !p.flags.no_brace,
        _ => false,
    }
}

/// An argument of an application, where `server` is a name (`f server x`) and
/// `_` captures one argument (`f a _ c` means `fun h -> f a h c`).
fn argument(p: &mut Parser, has_hole: &mut bool) -> Option<Done> {
    if p.at(K::Underscore) {
        return super::holes::argument(p, has_hole);
    }
    // an argument `not` is the function, never `not` applied to what follows
    if p.at(K::NotKw) {
        let m = p.start();
        p.bump();
        return Some(p.complete(m, K::PrefixExpr));
    }
    if !p.at_word("server") {
        return postfix(p);
    }
    let m = p.start();
    p.bump();
    let name = p.complete(m, K::NameExpr);
    accessor::accesses(p, name)
}

/// An atom followed by `.field` accesses and `?`, written without spaces.
pub(super) fn postfix(p: &mut Parser) -> Option<Done> {
    let lhs = atom(p)?;
    accessor::accesses(p, lhs)
}

/// Whether `.Name` or `.name` directly continues a qualified path.
pub(super) fn path_continues(p: &Parser) -> bool {
    let dot = p.raw();
    let next = p.toks[(p.pos + 1).min(p.toks.len() - 1)];
    dot.kind == K::Dot
        && p.adjacent()
        && matches!(next.kind, K::Con | K::Ident | K::AwaitKw)
        && next.start == dot.end
}

/// `Con(.Con)*(.name)?` as tokens of the current node.
pub(super) fn con_path(p: &mut Parser) {
    if !p.expect(K::Con) {
        return;
    }
    while path_continues(p) {
        p.bump();
        if p.raw().kind != K::Con {
            p.bump_as(K::Ident);
            break;
        }
        p.bump();
    }
}

/// `todo` and the string that says what it stands for.
fn todo(p: &mut Parser) -> K {
    p.bump();
    if p.current() == K::StringStart {
        // the message is known when the program is built
        let start = p.raw();
        let span = p.span(start.start, start.end);
        p.error_at(
            codes::S005,
            span,
            "the message of `todo` is a string without `\\{…}`".into(),
        );
        let m = p.start();
        let kind = interpolation(p);
        p.complete(m, kind);
    } else {
        p.eat(K::String);
    }
    K::TodoExpr
}

pub(super) fn atom(p: &mut Parser) -> Option<Done> {
    let m = p.start();
    let kind = match p.current() {
        K::Ident if !p.flags.no_brace && p.at_word("result") && p.nth(1) == K::LBrace => {
            p.bump_as(K::ResultKw);
            p.braces(K::Block, stmt, |_| false);
            K::ResultExpr
        }
        K::Ident if plugin::at_block(p) => sections::barrier(p, plugin::block),
        K::Ident if p.at_word(OPEN) => sections::barrier(p, plugin::opened),
        K::Ident => {
            p.bump();
            K::NameExpr
        }
        K::Con => {
            con_path(p);
            K::NameExpr
        }
        K::Dot => accessor::accessor(p),
        K::Number | K::BigInt | K::String | K::TrueKw | K::FalseKw => {
            p.bump();
            K::Literal
        }
        K::StringStart => interpolation(p),
        K::TodoKw => todo(p),
        K::Underscore => super::holes::anonymous(p),
        K::Placeholder => super::holes::placeholder(p),
        K::LParen => sections::paren(p),
        K::LBracket => {
            p.delimited(K::RBracket, |p| {
                expr(p);
            });
            K::ListExpr
        }
        K::LBrace if !p.flags.no_brace => record(p),
        K::DoKw => do_expr(p),
        K::ForKw => for_expr(p),
        K::TaskKw => {
            p.bump();
            sections::barrier(p, |p| p.braces(K::Block, stmt, |_| false));
            K::TaskExpr
        }
        K::LazyKw => {
            p.bump();
            sections::barrier(p, |p| p.braces(K::Block, stmt, |_| false));
            K::LazyExpr
        }
        kw @ (K::ScopeKw | K::MutKw) => {
            p.bump();
            if !p.eat(K::Ident) && kw == K::MutKw && !p.at(K::LBrace) && p.nth(1) == K::LBrace {
                p.error_expected("a lowercase region name or `{`");
                p.bump();
            }
            sections::barrier(p, |p| p.braces(K::Block, stmt, |_| false));
            if kw == K::MutKw {
                K::MutExpr
            } else {
                K::ScopeExpr
            }
        }
        K::ProvideKw => {
            provide_expr(p);
            K::ProvideExpr
        }
        _ => {
            p.error_expected("an expression");
            p.complete(m, K::Error);
            return None;
        }
    };
    Some(p.complete(m, kind))
}

/// `"text \{e} text"`: the parts of the string around expressions, each
/// in a hole on the line of the string.
fn interpolation(p: &mut Parser) -> K {
    let mut opener = p.raw();
    p.bump();
    p.push(super::Ctx::Bracket);
    loop {
        expr(p);
        match p.raw().kind {
            K::StringMid => {
                opener = p.raw();
                p.bump();
            }
            K::StringEnd => {
                p.bump();
                break;
            }
            _ => {
                let span = p.span(opener.end - 2, opener.end);
                p.error_at(
                    codes::S004,
                    span,
                    "unterminated `\\{`: missing `}` on the line of the string".into(),
                );
                break;
            }
        }
    }
    p.pop();
    K::InterpExpr
}

pub(super) fn head_without_braces(p: &mut Parser, head: fn(&mut Parser)) {
    let saved = p.flags.no_brace;
    p.flags.no_brace = true;
    head(p);
    p.flags.no_brace = saved;
}

/// `{ f = v; ...base; … }`; returns the node kind.
fn record(p: &mut Parser) -> K {
    let opener = p.raw();
    p.bump();
    if p.raw().kind == K::RBrace {
        p.bump();
        return K::RecordExpr;
    }
    p.push_aligned_here();
    p.flags.record_field = Some(|p| p.at(K::Ident) && p.nth(1) == K::Eq);
    p.items(record_entry, true, Parser::at_aligned_catch);
    p.pop();
    p.expect_closer(K::RBrace, opener);
    K::RecordExpr
}

fn record_entry(p: &mut Parser) {
    if p.at(K::DotDotDot) {
        let m = p.start();
        p.bump();
        expr(p);
        p.complete(m, K::RecordSpread);
    } else {
        record_field(p);
    }
}

fn record_field(p: &mut Parser) {
    let m = p.start();
    if p.at_record_label() {
        if matches!(p.nth(1), K::Eq | K::Dot) {
            p.bump_as(K::Ident);
            record_field_tail(p);
        } else {
            let tok = p.raw();
            let message = if tok.kind == K::CatchKw {
                "`catch` is a reserved keyword and cannot be punned in `{ catch }`: write `{ catch = handler }`"
                    .to_owned()
            } else {
                let word = p.text_of(tok);
                format!(
                    "`{word}` is a reserved keyword and cannot be punned in a record; write `{word} = value`"
                )
            };
            p.error_at(codes::S007, p.span(tok.start, tok.end), message);
            p.bump();
        }
    } else if p.at(K::Ident) && !matches!(p.nth(1), K::Eq | K::Dot) {
        // Punned record field `{ name }`: the identifier is both the label
        // and the bare value reference of the same name.
        let name = p.start();
        p.bump();
        p.complete(name, K::NameExpr);
    } else if matches!(p.current(), K::Ident | K::Con) {
        p.bump();
        record_field_tail(p);
    } else {
        p.error_expected("a record field name");
        if p.eat(K::Eq) {
            p.body(K::Block, stmt);
        }
    }
    p.complete(m, K::RecordField);
}

fn record_field_tail(p: &mut Parser) {
    while p.eat(K::Dot) {
        if p.at_record_label() {
            p.bump_as(K::Ident);
        } else if matches!(p.current(), K::Ident | K::Con) {
            p.bump();
        } else {
            p.error_expected("a field name");
            break;
        }
    }
    if p.expect(K::Eq) {
        p.body(K::Block, stmt);
    }
}

fn fun_expr(p: &mut Parser) -> Done {
    let m = p.start();
    p.bump();
    if p.at(K::Pipe) {
        sections::barrier(p, super::handlers::fun_arms);
        return p.complete(m, K::ClauseFunExpr);
    }
    if !pattern::at_atom_start(p) {
        p.error_expected("a parameter");
    }
    while pattern::at_atom_start(p) {
        pattern::atom_pattern(p);
    }
    if p.expect(K::Arrow) {
        sections::barrier(p, |p| p.body(K::Block, stmt));
    }
    p.complete(m, K::FunExpr)
}
