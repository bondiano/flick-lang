//! Reads calls of services and errors: a handler around the code answers a
//! call, and an error leaves the code up to the arm that takes it.

use std::mem;

use flick_ir::{Arm, Handler, OpClass, Span};

use super::{Env, Reader, with};
use crate::term::Term;

/// An operation that a handler answers, with the function of its arms.
pub(super) struct Operation<'a> {
    of: (&'a str, &'a str),
    class: OpClass,
    /// Whether it fails where it is called and not where its handler is.
    record: bool,
    /// How many dictionaries and arguments the function takes.
    inputs: (usize, usize),
    function: Term,
}

/// What one handler answers. One that only takes errors answers nothing.
pub(super) type Operations<'a> = Vec<Operation<'a>>;

/// Why code does not go on.
enum End {
    /// It fails, and the arms of the handler see the error.
    Error(Term),
    /// An arm ends it with the value of its handler.
    Value(Term),
}

/// An end on its way out. The first `handlers` of the handlers may take it:
/// what an arm does is outside its own handler.
pub(super) struct Left {
    end: End,
    handlers: usize,
}

/// Stands for the value of code that does not go on. Who takes the end drops
/// it, and a pure function leaves no end to its caller.
pub(super) fn gone(at: Span) -> Term {
    Term::unsupported("an error that nothing takes", at)
}

impl<'a> Reader<'a> {
    /// Ends the code with an error.
    pub(super) fn fail(&mut self, error: Term, at: Span) -> Term {
        self.leave(End::Error(error), self.handlers.len(), at)
    }

    fn leave(&mut self, end: End, handlers: usize, at: Span) -> Term {
        self.left = Some(Left { end, handlers });
        gone(at)
    }

    /// Reads code that may not run, whose end is not the end of the rest.
    pub(super) fn branch(&mut self, at: Span, read: impl FnOnce(&mut Self) -> Term) -> Term {
        if self.left.is_some() {
            return gone(at);
        }
        let around = mem::replace(&mut self.shared, self.functions.len());
        let term = read(self);
        self.shared = around;
        match self.left.take() {
            Some(_) => self.noted(Term::unsupported(
                "an error that only one branch raises",
                at,
            )),
            None => term,
        }
    }

    /// Remembers unknown code that has run.
    pub(super) fn noted(&mut self, term: Term) -> Term {
        if let (Term::Unsupported(why), None, None) = (&term, &self.left, &self.unknown) {
            self.unknown = Some(why.clone());
        }
        term
    }

    pub(super) fn handle(&mut self, handler: &'a Handler, env: &Env, at: Span) -> Term {
        let mut operations = Vec::new();
        for handled in &handler.effects {
            for arm in &handled.operations {
                let of = (&*handled.effect, &*arm.name);
                if operations
                    .iter()
                    .any(|known: &Operation<'_>| known.of == of)
                {
                    return Term::unsupported("a handler with two answers to one call", at);
                }
                operations.push(Operation {
                    of,
                    class: arm.class,
                    record: handled.record,
                    inputs: (arm.dicts, arm.arity),
                    function: self.expr(&arm.function, env),
                });
            }
        }
        let around = self.handlers.len();
        self.handlers.push(operations);
        let before = self.unknown.take();
        let value = self.expr(&handler.body, env);
        self.handlers.truncate(around);
        let unknown = self.unknown.clone();
        self.unknown = before.or_else(|| unknown.clone());
        if let (Some(unknown), true) = (unknown, self.left.is_some()) {
            self.left = None;
            return Term::Unsupported(unknown);
        }
        match self.left.take_if(|left| left.handlers > around) {
            None => match &handler.ret {
                Some(ret) => {
                    let ret = self.expr(ret, env);
                    self.apply(ret, value, at)
                }
                None => value,
            },
            Some(Left {
                end: End::Value(value),
                ..
            }) => value,
            Some(Left {
                end: End::Error(error),
                ..
            }) => match self.caught(&error, &handler.errors, env, at) {
                Some(value) => value,
                None => self.leave(End::Error(error), around, at),
            },
        }
    }

    /// What the arm for an error gives, if there is one.
    fn caught(&mut self, error: &Term, arms: &'a [Arm], env: &Env, at: Span) -> Option<Term> {
        for (i, arm) in arms.iter().enumerate() {
            let mut bound = Vec::new();
            let test = match self.pattern(&arm.pat, error, &mut bound) {
                Ok(test) => test,
                // the pattern asks about a value that a condition chooses
                Err(condition) => {
                    let test = self.settled(condition.clone());
                    if let Some(holds) = test.as_bool() {
                        let error = error.clone().branch(&condition, holds);
                        return self.caught(&error, &arms[i..], env, at);
                    }
                    let unknown = Term::unsupported("an error that one branch chooses", at);
                    return Some(unknown.after(&test));
                }
            };
            let env = with(env, bound);
            let test = self.guarded(test, arm.guard.as_ref(), &env, at);
            let test = self.settled(test);
            match test.as_bool() {
                Some(true) => return Some(self.expr(&arm.body, &env)),
                Some(false) => {}
                None => {
                    let unknown = Term::unsupported("an error that one branch chooses", at);
                    return Some(unknown.after(&test));
                }
            }
        }
        None
    }

    /// What a call of an operation gives.
    pub(super) fn perform(&mut self, of: (&str, &str), taken: Vec<Term>, at: Span) -> Term {
        let found = (self.handlers.iter().enumerate().rev()).find_map(|(i, operations)| {
            let answer = operations.iter().find(|operation| operation.of == of)?;
            Some((
                i,
                answer.class,
                answer.record,
                answer.inputs,
                answer.function.clone(),
            ))
        });
        let unknown = |why: &str| Term::unsupported(format!("`{}.{}`, {why}", of.0, of.1), at);
        let Some((i, class, record, inputs, function)) = found else {
            return unknown("which nothing here answers");
        };
        if inputs != (0, taken.len()) {
            return unknown("whose arm takes other arguments");
        }
        if class == OpClass::Control {
            return unknown("whose arm says how the code goes on");
        }
        // the arm asks the handlers around its own
        let inner = self.handlers.split_off(i);
        let value = (taken.into_iter()).fold(function, |f, value| self.apply(f, value, at));
        self.handlers.extend(inner);
        if let Some(Left {
            end: End::Error(_),
            handlers,
        }) = &mut self.left
            && record
            && *handlers == i
        {
            *handlers = self.handlers.len();
        }
        if class == OpClass::Abort && self.left.is_none() {
            return self.leave(End::Value(value), i + 1, at);
        }
        value
    }
}
