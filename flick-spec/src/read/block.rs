//! Reads a block: its locals, its local functions, and what runs for nothing.

use std::rc::Rc;

use flick_ir::{Expr, Pat, Stmt};

use super::{Bound, Code, Env, Reader, with};
use crate::term::Term;

impl<'a> Reader<'a> {
    pub(super) fn block(&mut self, stmts: &'a [Stmt], last: &'a Expr, env: &Env) -> Term {
        let mut env = Rc::clone(env);
        // what is computed whether or not the result needs it
        let mut used = Vec::new();
        for stmt in stmts {
            match stmt {
                Stmt::Let { pat, value, .. } => {
                    let term = self.expr(value, &env);
                    let mut bound = Vec::new();
                    if !self.binds(pat, &term, &mut bound) {
                        return Term::unsupported(
                            "a value one branch chooses, taken apart",
                            value.span,
                        );
                    }
                    env = with(&env, bound);
                    used.push(term);
                }
                Stmt::Fun {
                    name, dicts, value, ..
                } if dicts.is_empty() => {
                    let term = self.expr(value, &env);
                    self.knows_itself(name, &term);
                    env = with(&env, vec![(name.clone(), term)]);
                }
                Stmt::Fun { value, .. } => {
                    return Term::unsupported("a local function of a class", value.span);
                }
                Stmt::Var { value, .. } | Stmt::Assign(_, value) => {
                    return Term::unsupported("a variable that changes", value.span);
                }
                Stmt::Expr(value) => used.push(self.expr(value, &env)),
            }
        }
        (used.iter().rev()).fold(self.expr(last, &env), Term::after)
    }

    /// Gives a local function its own name, which its body may call.
    fn knows_itself(&mut self, name: &str, function: &Term) {
        if let Term::Function(id) = function
            && let known = &mut self.functions[*id]
            && let Code::Lambda(_, _, env) = &mut known.code
        {
            Rc::make_mut(env).insert(name.to_owned(), function.clone());
            let written = name.split('$').next().unwrap_or(name);
            known.name.get_or_insert_with(|| format!("`{written}`"));
        }
    }

    /// Whether `value` surely has the form of `pat`, with what it binds.
    pub(super) fn binds(&self, pat: &Pat, value: &Term, bound: &mut Bound) -> bool {
        (self.pattern(pat, value, bound)).is_ok_and(|test| test.as_bool() == Some(true))
    }
}
