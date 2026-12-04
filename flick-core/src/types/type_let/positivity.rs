//! Strict positivity of kinds. A kind that uses itself does so only where a
//! value of it is a part of the member, never what a part takes: not left of
//! an arrow, and under another kind only in a parameter that is itself
//! strictly positive. Each parameter of a kind records whether it occurs
//! only so; a kind of another module brings that from its interface.

use std::mem;

use crate::diagnostics::codes;
use crate::source::Span;
use crate::types::Checker;
use crate::types::env::{Form, TypeDef};
use crate::types::kinds::Kind;

/// A kind of the module as its declaration gives it.
pub(in crate::types) struct Declared {
    pub(super) name: String,
    pub(super) params: Vec<String>,
    /// The fields of all its members.
    pub(super) fields: Vec<(Span, Kind)>,
}

/// Why an occurrence is not strictly positive.
enum Bad {
    /// It is left of an arrow.
    Arrow,
    /// It is an argument of a kind whose parameter is not strictly positive.
    Param { kind: String, param: String },
    /// It is in an argument of a kind of its own recursion.
    Nested,
}

/// Whether each parameter of each declared kind is strictly positive.
type Flags = Vec<Vec<bool>>;

impl Checker<'_> {
    pub(super) fn positivity(&mut self, declared: &[Declared]) {
        let flags = self.strict_params(declared);
        for (d, strict) in declared.iter().zip(&flags) {
            if let Some(TypeDef {
                form: Form::Kind { params, .. },
                ..
            }) = self.env.type_def_mut(&d.name)
            {
                for (param, &s) in params.iter_mut().zip(strict) {
                    param.1 = s;
                }
            }
        }
        let module = self.env.module.clone();
        let module = module.as_str();
        let named = |j: usize| move |k: &Kind| is_named(k, module, &declared[j].name);
        let refs: Vec<Vec<usize>> = declared
            .iter()
            .map(|d| {
                (0..declared.len())
                    .filter(|&j| d.fields.iter().any(|(_, f)| mentions(f, &named(j))))
                    .collect()
            })
            .collect();
        for (i, d) in declared.iter().enumerate() {
            // the kinds that reach this one and that it reaches: none unless it is recursive
            let group: Vec<usize> = (0..declared.len())
                .filter(|&j| reaches(&refs, i, j) && reaches(&refs, j, i))
                .collect();
            let target = |k: &Kind| group.iter().any(|&j| named(j)(k));
            for (span, field) in &d.fields {
                let Err(bad) = self.strictly(field, &target, declared, &flags) else {
                    continue;
                };
                let culprit = group
                    .iter()
                    .map(|&j| &declared[j].name)
                    .find(|name| mentions(field, &|k| is_named(k, &self.env.module, name)))
                    .unwrap_or(&d.name);
                let who = if *culprit == d.name {
                    format!("`{culprit}`")
                } else {
                    format!("`{culprit}`, recursive with `{}`,", d.name)
                };
                let message = match bad {
                    Bad::Arrow => {
                        format!("{who} occurs left of an arrow in a field of `{}`", d.name)
                    }
                    Bad::Param { kind, param } => format!(
                        "{who} is an argument of `{kind}`, whose parameter `{param}` is not strictly positive"
                    ),
                    Bad::Nested => {
                        format!("{who} occurs in an argument of a kind of its own recursion")
                    }
                };
                self.error(
                    codes::T098,
                    *span,
                    format!(
                        "{message}: a recursive kind occurs only in strictly positive positions"
                    ),
                );
            }
        }
    }

    /// The greatest assignment that holds: a parameter is strictly positive
    /// until a field shows that it is not, which may show it of another.
    fn strict_params(&self, declared: &[Declared]) -> Flags {
        let mut flags: Flags = declared
            .iter()
            .map(|d| vec![true; d.params.len()])
            .collect();
        loop {
            let mut changed = false;
            for (i, d) in declared.iter().enumerate() {
                for (j, param) in d.params.iter().enumerate() {
                    let var = Kind::Var(param.clone());
                    let target = |k: &Kind| *k == var;
                    if flags[i][j]
                        && d.fields
                            .iter()
                            .any(|(_, f)| self.strictly(f, &target, declared, &flags).is_err())
                    {
                        flags[i][j] = false;
                        changed = true;
                    }
                }
            }
            if !changed {
                return flags;
            }
        }
    }

    /// Whether what `target` picks occurs in `kind` only strictly positively.
    fn strictly(
        &self,
        kind: &Kind,
        target: &dyn Fn(&Kind) -> bool,
        declared: &[Declared],
        flags: &Flags,
    ) -> Result<(), Bad> {
        if !mentions(kind, target) {
            return Ok(());
        }
        match kind {
            Kind::Arrow(param, _) | Kind::Fun(param, _) if mentions(param, target) => {
                Err(Bad::Arrow)
            }
            Kind::App(..) => {
                let (head, args) = kind.spine();
                if target(head) {
                    let nested = args.iter().any(|a| mentions(a, target));
                    return if nested { Err(Bad::Nested) } else { Ok(()) };
                }
                for (i, arg) in args.into_iter().enumerate() {
                    if !mentions(arg, target) {
                        continue;
                    }
                    let (strict, param) = self.param_flag(head, i, declared, flags);
                    if !strict {
                        return Err(Bad::Param {
                            kind: head.to_string(),
                            param,
                        });
                    }
                    self.strictly(arg, target, declared, flags)?;
                }
                Ok(())
            }
            other => other
                .parts()
                .into_iter()
                .try_for_each(|k| self.strictly(k, target, declared, flags)),
        }
    }

    /// Whether the parameter `i` of the declared kind `head` is strictly
    /// positive, and its name.
    fn param_flag(
        &self,
        head: &Kind,
        i: usize,
        declared: &[Declared],
        flags: &Flags,
    ) -> (bool, String) {
        let Kind::Named { module, name } = head else {
            return (false, String::new());
        };
        if *module == self.env.module
            && let Some(at) = declared.iter().position(|d| d.name == *name)
        {
            let param = declared[at].params.get(i).cloned().unwrap_or_default();
            return (flags[at].get(i).copied().unwrap_or(false), param);
        }
        match self.env.type_def(module, name) {
            Some(TypeDef {
                form: Form::Kind { params, .. },
                ..
            }) => params
                .get(i)
                .map_or((false, String::new()), |(p, strict)| (*strict, p.clone())),
            _ => (false, String::new()),
        }
    }
}

fn mentions(kind: &Kind, target: &dyn Fn(&Kind) -> bool) -> bool {
    target(kind) || kind.parts().into_iter().any(|k| mentions(k, target))
}

fn is_named(kind: &Kind, module: &str, name: &str) -> bool {
    matches!(kind, Kind::Named { module: m, name: n } if m == module && n == name)
}

/// Whether a path of one step or more leads from `from` to `to`.
fn reaches(refs: &[Vec<usize>], from: usize, to: usize) -> bool {
    let mut seen = vec![false; refs.len()];
    let mut stack = refs[from].clone();
    while let Some(next) = stack.pop() {
        if next == to {
            return true;
        }
        if !mem::replace(&mut seen[next], true) {
            stack.extend(&refs[next]);
        }
    }
    false
}
