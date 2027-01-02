//! A clause `on`: where a rule stands, what it takes, where it leads and what
//! it asks for.

use flick_plugin::{Compiler, Span, Token, TokenKind};

use super::{Ask, Names, Next, Outcome, Rule, no_clause};
use crate::part::{Case, Part, Read, known, refuse};

/// The rule of a clause `on`; one in the braces of the state `within` may
/// leave out the name of that state.
pub fn rule(
    part: Part<'_>,
    within: Option<&Case>,
    names: &Names<'_>,
    compiler: &mut dyn Compiler,
) -> Read<Rule> {
    let (head, _) = part.split(|_, t| matches!(part.text(t), "when" | "->"));
    let is_first = |cases: &[&Case]| {
        let first = head.tokens.first().map(|t| part.text(*t));
        (cases.iter()).any(|case| Some(part.text(case.name)) == first)
    };
    let (source, from) = part.split_at("+");
    let of_state = within.filter(|_| head.split_at("+").1.tokens.is_empty());
    let from = match (of_state, from.after("+")) {
        _ if head.split_at("+").1.tokens.is_empty() && is_first(&names.states) => {
            return refuse(no_clause("always"), head.here());
        }
        (Some(_), _) => part,
        (None, Some(from)) => from,
        (None, None) => return refuse("expected `state + event` after `on`", source.here()),
    };
    let (condition, from) = from.split_at("->");
    let arrow = from.here().start;
    let Some(outcome) = from.after("->") else {
        return refuse("expected `->` and what the rule does", condition.here());
    };
    let (input, guard) = condition.split_at("when");
    let mut pattern = |part: Part<'_>, cases: &[&Case], what: &str| -> Read<(Token, Span)> {
        let (name, _) = part.con(&format!("the {what} of the rule"))?;
        known(part.block, cases, name, what)?;
        let what = "the pattern of the rule";
        let pattern = part.parsed(what, |start, end| compiler.parse_pat(start, end))?;
        Ok((name, pattern))
    };
    let (phase, source) = match of_state {
        Some(state) => (state.name, None),
        None => pattern(source, &names.states, "state").map(|(name, at)| (name, Some(at)))?,
    };
    let input = pattern(input, &names.inputs, "event")?;
    let guard = match guard.after("when") {
        Some(guard) => Some(guard.expr("the condition of the rule", compiler)?),
        None => None,
    };
    let outcome = if let Some(reason) = outcome.after("reject") {
        let what = "a reason after `reject`: only `otherwise` rejects without one";
        Outcome::Reject(reason.expr(what, compiler)?)
    } else {
        accepted(outcome, names, compiler)?
    };
    Ok(Rule {
        whole: part.whole(),
        phase,
        pattern: source,
        input,
        guard,
        arrow,
        outcome,
    })
}

fn accepted(part: Part<'_>, names: &Names<'_>, compiler: &mut dyn Compiler) -> Read<Outcome> {
    let told = !names.internal.is_empty();
    let (next, from) = part.split(|i, _| is_ask(part, i, told));
    let next = match (next.after("stay"), next.after("reenter")) {
        (Some(rest), _) if rest.tokens.is_empty() => Next::Stay(Vec::new()),
        (Some(rest), _) => match rest.braced() {
            Some(inner) => Next::Stay(inner.updates(compiler)?),
            None => {
                return refuse(
                    "expected the changed data in braces after `stay`",
                    rest.here(),
                );
            }
        },
        (_, Some(rest)) => Next::Again(rest.target(&names.states, compiler)?),
        _ => Next::Phase(next.target(&names.states, compiler)?),
    };
    let asks = asks(from, names, compiler)?;
    Ok(Outcome::Accept { next, asks })
}

/// Whether the word at `i` starts one more thing that a rule asks for. In a
/// machine that has not `told` of internal events, `raise` may be a name of the
/// user's: it is the word only before a constructor.
pub fn is_ask(part: Part<'_>, i: usize, told: bool) -> bool {
    match part.text(part.tokens[i]) {
        "emit" => true,
        "raise" => told || (part.tokens.get(i + 1)).is_some_and(|t| t.kind == TokenKind::Con),
        _ => false,
    }
}

/// `emit Start raise Loaded`.
pub fn asks(mut part: Part<'_>, names: &Names<'_>, compiler: &mut dyn Compiler) -> Read<Vec<Ask>> {
    let mut asks = Vec::new();
    loop {
        let at = part.here().start;
        let (tells, rest) = match (part.after("emit"), part.after("raise")) {
            (Some(rest), _) => (false, rest),
            (_, Some(rest)) => (true, rest),
            _ => return Ok(asks),
        };
        let told = !names.internal.is_empty();
        let (value, more) = rest.split(|i, _| is_ask(rest, i, told));
        let raised = if tells {
            let (event, _) = value.con("an internal event after `raise`")?;
            known(part.block, &names.internal, event, "internal event")?;
            Some(event)
        } else {
            None
        };
        let what = if tells {
            "an internal event after `raise`"
        } else {
            "a command after `emit`"
        };
        let value = value.expr(what, compiler)?;
        asks.push(Ask { at, value, raised });
        part = more;
    }
}
