//! A graph read from canonical CBOR, in the grammar of [`super::write`]. The
//! locals are named `$0`, `$1`, … from the outermost of their scope, and what a
//! term binds inside it `%0`, `%1`, … in the same way.

use std::rc::Rc;

use flick_ir::{Dict, Lit};

use super::shape::{fields, limit};
use super::{
    Application, Graph, MAX_EXPANDED, MAX_LOCALS, MAX_NODES, Malformed, Node, PROOF_DOMAIN,
    PROOF_LIMITS, PROOF_SCHEMA, Scope, Step,
};
use crate::canonical::address::ActionKey;
use crate::canonical::cbor::{CborValue, decode_frame};
use crate::logic::{Arm, Ctor, Def, Equation, Literal, Pat, Term, Ty};

type Read<T> = Result<T, Malformed>;

fn invalid<T>(why: &'static str) -> Read<T> {
    Err(Malformed::Invalid(why))
}

/// A row of a table with the number of its parts.
type Sized<T> = (T, usize);

struct Reader {
    profiles: Vec<(String, u32)>,
    types: Vec<Sized<Ty>>,
    terms: Vec<Sized<Term>>,
    /// How much more the steps may hold.
    left: usize,
}

pub(super) fn read(bytes: &[u8]) -> Read<Graph> {
    let frame = decode_frame(bytes, PROOF_DOMAIN, PROOF_SCHEMA, PROOF_LIMITS)?;
    let [claim, registry, profiles, types, terms, scopes, steps] = rows(&frame.payload)? else {
        return invalid("a proof has seven parts");
    };
    let claim = claim.decode_semantic_ref()?;
    let claim = ActionKey::try_from(claim);
    let (scopes, steps) = (rows(scopes)?, rows(steps)?);
    limit(steps.len(), MAX_NODES, "steps")?;
    limit(scopes.len(), MAX_NODES, "scopes")?;
    let mut reader = Reader {
        profiles: each(profiles, |row| {
            let [name, version] = rows(row)? else {
                return invalid("a profile is a name and a version");
            };
            Ok((text(name)?, number(version)?))
        })?,
        types: each(types, |row| Ok((ty(row)?, size(row))))?,
        terms: each(terms, |row| Ok((term(row, 0)?, size(row))))?,
        left: MAX_EXPANDED,
    };
    // the size of each scope with all that is around it, and its locals
    let mut held: Vec<(usize, usize)> = Vec::with_capacity(scopes.len());
    let mut out = Vec::with_capacity(scopes.len());
    for row in scopes {
        let (scope, own) = reader.scope(row, &held)?;
        held.push(own);
        out.push(scope);
    }
    let mut nodes = Vec::with_capacity(steps.len());
    for row in steps {
        let node = reader.step(row)?;
        let Some((held, _)) = held.get(node.scope) else {
            return invalid("a step is in no scope");
        };
        reader.spend(*held)?;
        nodes.push(node);
    }
    Ok(Graph {
        claim: claim.map_err(|_| Malformed::Invalid("the claim is the address of no claim"))?,
        registry: number(registry)?,
        scopes: out,
        nodes,
    })
}

impl Reader {
    fn spend(&mut self, size: usize) -> Read<()> {
        self.left = (self.left.checked_sub(size)).ok_or(Malformed::Limit("copies of its terms"))?;
        Ok(())
    }

    fn ty(&mut self, place: &CborValue) -> Read<Ty> {
        let (ty, size) = found(&self.types, place)?.clone();
        self.spend(size)?;
        Ok(ty)
    }

    fn term(&mut self, place: &CborValue) -> Read<Term> {
        let (term, size) = found(&self.terms, place)?.clone();
        self.spend(size)?;
        Ok(term)
    }

    fn equation(&mut self, parts: [&CborValue; 3]) -> Read<Equation> {
        let [ty, left, right] = parts;
        Ok(Equation {
            ty: self.ty(ty)?,
            left: self.term(left)?,
            right: self.term(right)?,
        })
    }

    /// A scope, and its size and number of locals with those around it.
    fn scope(&mut self, row: &CborValue, held: &[(usize, usize)]) -> Read<(Scope, (usize, usize))> {
        let before = self.left;
        let around = |outer: &CborValue| {
            let outer: usize = number(outer)?;
            let found = held.get(outer).copied();
            let (size, locals) = found.ok_or(Malformed::Invalid(
                "a scope is inside one that is not before it",
            ))?;
            Ok::<_, Malformed>((outer, size, locals))
        };
        let (scope, size, locals) = match rows(row)? {
            [types, facts] if held.is_empty() => {
                let types = each(types, |ty| self.ty(ty))?;
                let locals = types.len();
                let facts = each(facts, |fact| {
                    let [name, ty, left, right] = rows(fact)? else {
                        return invalid("a fact is a name and an equation");
                    };
                    Ok((text(name)?.into(), self.equation([ty, left, right])?))
                })?;
                let names = (0..).map(local);
                let locals_of = names.zip(types).collect();
                let given = Scope::Given {
                    locals: locals_of,
                    facts,
                };
                (given, 0, locals)
            }
            [outer, ty] => {
                let (outer, size, locals) = around(outer)?;
                let scope = Scope::Local {
                    outer,
                    name: local(locals),
                    ty: self.ty(ty)?,
                };
                (scope, size, locals + 1)
            }
            [outer, level, case] => {
                let (outer, size, locals) = around(outer)?;
                let case = pattern(case, &mut (locals..).map(local))?;
                let own = fields(&case)?.len();
                let scope = Scope::Case {
                    outer,
                    local: local(number(level)?),
                    case,
                };
                (scope, size, locals + own)
            }
            _ => return invalid("there is no such scope"),
        };
        limit(locals, MAX_LOCALS, "locals")?;
        let own = before - self.left + locals;
        Ok((scope, (size.saturating_add(own), locals)))
    }

    fn step(&mut self, row: &CborValue) -> Read<Node> {
        let [scope, profile, ty, left, right, kind] = rows(row)? else {
            return invalid("a step has six parts");
        };
        Ok(Node {
            scope: number(scope)?,
            profile: found(&self.profiles, profile)?.clone(),
            equation: self.equation([ty, left, right])?,
            step: self.kind(kind)?,
        })
    }

    fn kind(&mut self, row: &CborValue) -> Read<Step> {
        Ok(match tagged(row)? {
            (0, []) => Step::Compute,
            (1, [p]) => Step::Flip(number(p)?),
            (2, [p, q]) => Step::Chain([number(p)?, number(q)?]),
            (3, [context, p]) => match self.term(context)? {
                Term::Lam(hole, context) => {
                    Step::Under(hole, Rc::unwrap_or_clone(context), number(p)?)
                }
                _ => return invalid("a step is under a term that binds its place"),
            },
            (4, [p]) => Step::Pointwise(number(p)?),
            (5, arms) => Step::Cases(arms.iter().map(number).collect::<Read<_>>()?),
            (6, [fact]) => Step::Given(text(fact)?.into()),
            (7, [rule, version, types, values, premises]) => Step::Apply(Application {
                rule: text(rule)?,
                version: number(version)?,
                types: each(types, |row| {
                    let [name, ty] = rows(row)? else {
                        return invalid("a type argument is a name and a type");
                    };
                    Ok((text(name)?, self.ty(ty)?))
                })?,
                values: each(values, |row| {
                    let [name, value] = rows(row)? else {
                        return invalid("an argument is a name and a term");
                    };
                    Ok((text(name)?, self.term(value)?))
                })?,
                premises: each(premises, number)?,
            }),
            _ => return invalid("there is no such step"),
        })
    }
}

fn local(level: usize) -> Rc<str> {
    format!("${level}").into()
}

fn bound(depth: usize) -> Rc<str> {
    format!("%{depth}").into()
}

fn found<'a, T>(table: &'a [T], place: &CborValue) -> Read<&'a T> {
    let row = table.get(number::<usize>(place)?);
    row.ok_or(Malformed::Invalid("a table has no such row"))
}

fn rows(value: &CborValue) -> Read<&[CborValue]> {
    (value.as_array()).ok_or(Malformed::Invalid("expected a list"))
}

fn each<T>(value: &CborValue, read: impl FnMut(&CborValue) -> Read<T>) -> Read<Vec<T>> {
    rows(value)?.iter().map(read).collect()
}

fn tagged(value: &CborValue) -> Read<(u64, &[CborValue])> {
    let (kind, parts) = (rows(value)?.split_first()).ok_or(Malformed::Invalid("an empty row"))?;
    let kind = kind.as_u64();
    Ok((kind.ok_or(Malformed::Invalid("a row has no kind"))?, parts))
}

fn number<N: TryFrom<u64>>(value: &CborValue) -> Read<N> {
    let number = value.as_u64().and_then(|n| N::try_from(n).ok());
    number.ok_or(Malformed::Invalid("expected a number"))
}

fn text(value: &CborValue) -> Read<String> {
    let text = value.as_str().filter(|text| !text.is_empty());
    (text.map(str::to_owned)).ok_or(Malformed::Invalid("expected a name"))
}

/// How many parts a row has.
fn size(value: &CborValue) -> usize {
    let parts = value.as_array().unwrap_or_default();
    1 + parts.iter().map(size).sum::<usize>()
}

fn ty(row: &CborValue) -> Read<Ty> {
    Ok(match tagged(row)? {
        // the type check writes what it has to find out with such a name
        (0, [name]) => match text(name)? {
            name if name.starts_with('?') => return invalid("no type variable has such a name"),
            name => Ty::Rigid(name),
        },
        (1, []) => Ty::Bool,
        (2, []) => Ty::Int,
        (3, [module, name, args]) => Ty::Data {
            module: text(module)?,
            name: text(name)?,
            args: each(args, ty)?,
        },
        (4, [a, b]) => Ty::Fun(Box::new(ty(a)?), Box::new(ty(b)?)),
        _ => return invalid("there is no such type"),
    })
}

/// A term inside `depth` names.
fn term(row: &CborValue, depth: usize) -> Read<Term> {
    let inner = |row, depth| Ok::<_, Malformed>(Rc::new(term(row, depth)?));
    Ok(match tagged(row)? {
        (0, [level]) => Term::Var(local(number(level)?)),
        (1, [index]) => {
            let index: usize = number(index)?;
            let level = (0..depth).rev().nth(index);
            Term::Var(bound(level.ok_or(Malformed::Invalid(
                "a term uses a name that nothing around it binds",
            ))?))
        }
        (2, [l]) => Term::Lit(literal(l)?),
        (3, [body]) => Term::Lam(bound(depth), inner(body, depth + 1)?),
        (4, [f, a]) => Term::App(inner(f, depth)?, inner(a, depth)?),
        (5, [c]) => Term::Con(constructor(c)?),
        (6, [scrutinee, arms]) => {
            let arms = each(arms, |arm| {
                let [pat, body] = rows(arm)? else {
                    return invalid("an arm is a pattern and a term");
                };
                let mut depth = depth;
                let mut names = (depth..).map(bound).inspect(|_| depth += 1);
                let pat = pattern(pat, &mut names)?;
                drop(names);
                Ok(Arm {
                    pat,
                    body: term(body, depth)?,
                })
            })?;
            Term::Match(inner(scrutinee, depth)?, arms.into())
        }
        (7, [value, body]) => {
            Term::Let(bound(depth), inner(value, depth)?, inner(body, depth + 1)?)
        }
        (8, [module, name]) => Term::Def(Rc::new(Def::Value {
            module: text(module)?,
            name: text(name)?,
        })),
        (9, [dict, name]) => Term::Def(Rc::new(Def::Method {
            dict: dictionary(dict)?,
            name: text(name)?,
        })),
        _ => return invalid("there is no such term"),
    })
}

/// A pattern whose binders take the next `names`.
fn pattern(row: &CborValue, names: &mut dyn Iterator<Item = Rc<str>>) -> Read<Pat> {
    Ok(match tagged(row)? {
        (0, []) => Pat::Wild,
        (1, []) => Pat::Bind(names.next().ok_or(Malformed::Limit("names"))?),
        (2, [l]) => Pat::Lit(literal(l)?),
        (3, [c, parts]) => Pat::Con(
            constructor(c)?,
            each(parts, |field| pattern(field, &mut *names))?,
        ),
        _ => return invalid("there is no such pattern"),
    })
}

fn constructor(row: &CborValue) -> Read<Rc<Ctor>> {
    let [module, ty, name, arity] = rows(row)? else {
        return invalid("a constructor has four parts");
    };
    let arity = number(arity)?;
    limit(arity, MAX_LOCALS, "fields of a constructor")?;
    Ok(Rc::new(Ctor {
        module: text(module)?,
        ty: text(ty)?,
        name: text(name)?,
        arity,
    }))
}

fn literal(row: &CborValue) -> Read<Literal> {
    let any = |text: &CborValue| {
        let text = text.as_str().map(str::to_owned);
        text.ok_or(Malformed::Invalid("expected a text"))
    };
    Ok(Literal(match tagged(row)? {
        (0, [n]) => {
            let n = n.as_i64().and_then(|n| i32::try_from(n).ok());
            Lit::Int(n.ok_or(Malformed::Invalid("an `Int` has 32 bits"))?)
        }
        (1, [CborValue::Bool(b)]) => Lit::Bool(*b),
        (2, []) => Lit::Unit,
        (3, [bits]) => Lit::Float(f64::from_bits(number(bits)?)),
        (4, [text]) => Lit::String(any(text)?),
        (5, [digits]) => {
            let digits = Lit::BigInt(any(digits)?);
            // a term has its integers in decimal, and another base takes long to read
            let decimal = matches!(&digits, Lit::BigInt(n) if !n.contains(['x', 'o', 'b']));
            if !decimal || Literal::of(&digits).0 != digits {
                return invalid("an integer is written in decimal digits");
            }
            digits
        }
        _ => return invalid("there is no such literal"),
    }))
}

fn dictionary(row: &CborValue) -> Read<Dict> {
    Ok(match rows(row)? {
        [dict @ CborValue::Array(_), class] => Dict::Super {
            dict: Box::new(dictionary(dict)?),
            class: text(class)?,
        },
        [module, name] => Dict::Instance {
            module: text(module)?,
            name: text(name)?,
            args: Vec::new(),
        },
        _ => return invalid("there is no such dictionary"),
    })
}
