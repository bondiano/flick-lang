//! What must hold of every run of a machine, as `phase Uncertain leads_to
//! (phase Sealed or phase Published)`, and which actions no run puts off for
//! ever, as `fairness weak Deliver`.

use flick_plugin::{Compiler, Span, Token, TokenKind};

use super::{Clause, Phase, Value, condition, model, named, phase};
use crate::part::{Part, Read, refuse};

pub enum Formula {
    /// `always P`, of every state.
    Always(Side),
    /// `eventually Q`, of some state of every run.
    Eventually(Side),
    /// `P leads_to Q`: after each state of the one comes one of the other.
    LeadsTo(Side, Side),
}

impl Formula {
    /// The word of the form, and its sides.
    pub fn sides(&self) -> (&'static str, Vec<&Side>) {
        match self {
            Formula::Always(side) => ("always", vec![side]),
            Formula::Eventually(side) => ("eventually", vec![side]),
            Formula::LeadsTo(from, to) => ("leads_to", vec![from, to]),
        }
    }
}

/// What a state is like, in one of the ways that `or` joins.
pub struct Side {
    pub whole: Span,
    pub ways: Vec<Way>,
}

pub enum Way {
    /// `phase Sealed`.
    Phase(Phase),
    /// A condition on what the machine shows, with the first `state` in it.
    Such(Span, Option<Span>),
    /// Those in parentheses.
    Any(Side),
}

/// The inputs that a `fairness` clause is of.
pub enum Action {
    /// `Deliver`, with patterns for its values.
    Such(Value),
    /// `Wire.deliver`: the choices of this kind that the model of a service
    /// has.
    Of {
        whole: Span,
        service: Span,
        kind: Token,
    },
}

impl Action {
    pub fn whole(&self) -> Span {
        match self {
            Action::Such(Value { whole, .. }) | Action::Of { whole, .. } => *whole,
        }
    }
}

const FORMS: &str = "expected `always P`, `eventually P` or `P leads_to Q`";
const NESTED: &str =
    "`always`, `eventually` and `leads_to` are of a whole run and do not stand in one another";

pub fn temporal(part: Part<'_>, compiler: &mut dyn Compiler) -> Read<Clause> {
    let (name, rest) = named(part, compiler)?;
    let Some(rest) = rest.after("=") else {
        return refuse("expected `=` and what holds of every run", rest.here());
    };
    let (first, second) = rest.split_at("leads_to");
    let formula = match second.after("leads_to") {
        Some(second) => Formula::LeadsTo(side(first, compiler)?, side(second, compiler)?),
        None => match (rest.after("always"), rest.after("eventually")) {
            (Some(of), _) => Formula::Always(side(of, compiler)?),
            (_, Some(of)) => Formula::Eventually(side(of, compiler)?),
            _ => return refuse(FORMS, rest.span().unwrap_or(rest.word)),
        },
    };
    Ok(Clause::Temporal { name, formula })
}

fn side(part: Part<'_>, compiler: &mut dyn Compiler) -> Read<Side> {
    let Some(whole) = part.span() else {
        return refuse(FORMS, part.here());
    };
    let mut ways = Vec::new();
    let mut rest = part;
    loop {
        // `Bool.or` is a name of the user's
        let tokens = rest.tokens;
        let field = |i: usize| i > 0 && part.text(tokens[i - 1]) == ".";
        let (one, more) = rest.split(|i, t| part.text(t) == "or" && !field(i));
        ways.push(way(one, compiler)?);
        match more.after("or") {
            Some(more) => rest = more,
            None => return Ok(Side { whole, ways }),
        }
    }
}

fn way(part: Part<'_>, compiler: &mut dyn Compiler) -> Read<Way> {
    let temporal = |t: Token| matches!(part.text(t), "always" | "eventually" | "leads_to");
    if let (
        _,
        Part {
            tokens: [at, ..], ..
        },
    ) = part.split(|_, t| temporal(t))
    {
        return refuse(NESTED, at.span);
    }
    if let [first, inner @ .., last] = part.tokens
        && part.text(*first) == "("
        && part.text(*last) == ")"
    {
        let inner = part.with(inner);
        // the user's own parentheses have none of these words
        let (_, own) = inner.split(|i, t| {
            let next = inner.tokens.get(i + 1).map(|t| t.kind);
            temporal(t)
                || part.text(t) == "or"
                || i == 0 && part.text(t) == "phase" && next == Some(TokenKind::Con)
        });
        if !own.tokens.is_empty() {
            return Ok(Way::Any(side(inner, compiler)?));
        }
    }
    if let Some(place) = part.after("phase")
        && let Some(first) = place.tokens.first()
        && first.kind == TokenKind::Con
    {
        let (name, rest) = place.atom();
        if let Some(rest) = rest.span() {
            let message = "expected `or`, `leads_to` or the end after the state: a condition with more in it says `state.phase == …`";
            return refuse(message, rest);
        }
        return Ok(Way::Phase(phase(name, "a state", compiler)?));
    }
    let (holds, state) = condition(part, "a condition on `state`", compiler)?;
    Ok(Way::Such(holds, state))
}

/// `weak Deliver`, `strong Deliver 1`, `weak Deliver _` or `weak Wire.deliver`.
pub fn fairness(part: Part<'_>, compiler: &mut dyn Compiler) -> Read<Clause> {
    let strong = part.after("strong");
    let Some(action) = strong.or_else(|| part.after("weak")) else {
        let message = "expected `weak` or `strong` and an action, as `fairness weak Deliver`";
        return refuse(message, part.here());
    };
    let what = "an action, as `Deliver`, or `Deliver _` with whatever value";
    let Some(whole) = action.span() else {
        return refuse(format!("expected {what}"), part.whole());
    };
    let named = (action.tokens.iter()).position(|t| t.kind == TokenKind::Ident);
    let (named, more) = action.tokens.split_at(named.map_or(0, |at| at + 1));
    if let [service @ .., _, kind] = named
        && model::path(action.with(named), TokenKind::Ident).is_some()
        && let Some(service) = action.with(service).span()
    {
        if let Some(more) = action.with(more).span() {
            let message =
                "the model of the service says which choices this is of, so no value follows";
            return refuse(message, more);
        }
        let action = Action::Of {
            whole,
            service,
            kind: *kind,
        };
        let strong = strong.is_some();
        return Ok(Clause::Fairness { strong, action });
    }
    let (first, mut rest) = (action.tokens[0], action.with(&action.tokens[1..]));
    let mut read = |part: Part<'_>| part.parsed(what, |start, end| compiler.parse_pat(start, end));
    if first.kind != TokenKind::Con {
        return refuse(format!("expected {what}"), first.span);
    }
    // `Client.Deliver` names its module itself
    let action = if rest.tokens.first().is_some_and(|t| rest.text(*t) == ".") {
        Value {
            whole: read(action)?,
            con: None,
            arguments: Vec::new(),
        }
    } else {
        let mut arguments = Vec::new();
        while !rest.tokens.is_empty() {
            let (argument, more) = rest.atom();
            arguments.push(read(argument)?);
            rest = more;
        }
        Value {
            whole,
            con: Some(first),
            arguments,
        }
    };
    Ok(Clause::Fairness {
        strong: strong.is_some(),
        action: Action::Such(action),
    })
}
