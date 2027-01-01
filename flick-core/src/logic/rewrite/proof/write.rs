//! The one form of a graph, in canonical CBOR.
//!
//! ```text
//! proof = [claim, registry, profiles, types, terms, scopes, steps]
//! profile = [name, version]
//! type = [0, name] | [1] | [2] | [3, module, name, [type, ...]] | [4, type, type]
//! term = [0, level] | [1, index] | [2, literal] | [3, term] | [4, term, term]
//!      | [5, constructor] | [6, term, [[pattern, term], ...]] | [7, term, term]
//!      | [8, module, name] | [9, dictionary, name]
//! pattern = [0] | [1] | [2, literal] | [3, constructor, [pattern, ...]]
//! literal = [0, int] | [1, bool] | [2] | [3, bits] | [4, text] | [5, digits]
//! constructor = [module, type, name, arity]
//! dictionary = [module, name] | [dictionary, superclass]
//! scopes = [[[t, ...], [[name, t, e, e], ...]], [outer, t] | [outer, level, pattern], ...]
//! step = [scope, profile, t, e, e, [kind, ...]]
//! kind = [0] | [1, step] | [2, step, step] | [3, e, step] | [4, step] | [5, step, ...]
//!      | [6, fact] | [7, rule, version, [[name, t], ...], [[name, e], ...], [step, ...]]
//! ```
//!
//! `t` and `e` are numbers of a type and of a term. A `level` counts the locals
//! of a scope from the outermost, an `index` the names bound inside the term
//! from the innermost. The steps are in the order of a walk from the last one
//! that visits what a step uses first, and every row stands where it is first
//! used. The cases of a step are in the order of the bytes of their patterns.

use std::collections::BTreeMap;
use std::rc::Rc;

use flick_ir::{Dict, Lit};

use super::shape::{check, level};
use super::{Graph, Malformed, PROOF_DOMAIN, PROOF_SCHEMA, Scope, Step};
use crate::canonical::cbor::{CborValue, encode_canonical, encode_frame};
use crate::logic::{Ctor, Def, Equation, Literal, Pat, Term, Ty};

type Row = Result<CborValue, Malformed>;

fn invalid<T>(why: &'static str) -> Result<T, Malformed> {
    Err(Malformed::Invalid(why))
}

fn number(n: usize) -> CborValue {
    CborValue::Unsigned(u64::try_from(n).unwrap_or(u64::MAX))
}

fn row(kind: u64, parts: impl IntoIterator<Item = CborValue>) -> CborValue {
    CborValue::Array(
        [CborValue::Unsigned(kind)]
            .into_iter()
            .chain(parts)
            .collect(),
    )
}

fn list(rows: impl Iterator<Item = Row>) -> Row {
    Ok(CborValue::Array(rows.collect::<Result<_, _>>()?))
}

/// Rows, each of them once.
#[derive(Default)]
struct Table {
    places: BTreeMap<Vec<u8>, usize>,
    rows: Vec<CborValue>,
}

impl Table {
    fn place(&mut self, row: CborValue) -> usize {
        let next = self.rows.len();
        let place = *(self.places.entry(encode_canonical(&row))).or_insert(next);
        if place == next {
            self.rows.push(row);
        }
        place
    }
}

/// The steps that a step uses. Its cases are in the order of their rows.
fn ordered(graph: &Graph, at: usize) -> Vec<usize> {
    let step = &graph.nodes[at].step;
    let mut premises = step.premises().to_vec();
    if let Step::Cases(_) = step {
        premises.sort_by_cached_key(|arm| match &graph.scopes[graph.nodes[*arm].scope] {
            Scope::Case { case, .. } => pattern(case, &mut Vec::new())
                .map_or_else(|_| Vec::new(), |row| encode_canonical(&row)),
            _ => Vec::new(),
        });
    }
    premises
}

struct Writer<'a> {
    graph: &'a Graph,
    /// The locals of each scope.
    names: Vec<Vec<Rc<str>>>,
    /// Where each scope is written, once it is.
    placed: Vec<Option<usize>>,
    profiles: Table,
    types: Table,
    terms: Table,
    scopes: Table,
    steps: Table,
}

pub(super) fn write(graph: &Graph) -> Result<Vec<u8>, Malformed> {
    let mut writer = Writer {
        graph,
        names: check(graph)?,
        placed: vec![None; graph.scopes.len()],
        profiles: Table::default(),
        types: Table::default(),
        terms: Table::default(),
        scopes: Table::default(),
        steps: Table::default(),
    };
    writer.scope(0)?;
    let mut done: Vec<Option<usize>> = vec![None; graph.nodes.len()];
    let mut open = vec![graph.nodes.len() - 1];
    while let Some(&at) = open.last() {
        let premises = ordered(graph, at);
        let written = open.len();
        if done[at].is_none() {
            open.extend(premises.iter().rev().filter(|p| done[**p].is_none()));
        }
        if open.len() > written {
            continue;
        }
        open.pop();
        if done[at].is_none() {
            let premises: Vec<_> = premises.iter().filter_map(|p| done[*p]).collect();
            done[at] = Some(writer.step(at, &premises)?);
        }
    }
    let table = |table: Table| CborValue::Array(table.rows);
    let payload = CborValue::Array(vec![
        CborValue::semantic_ref(graph.claim),
        CborValue::Unsigned(graph.registry.into()),
        table(writer.profiles),
        table(writer.types),
        table(writer.terms),
        table(writer.scopes),
        table(writer.steps),
    ]);
    Ok(encode_frame(PROOF_DOMAIN, PROOF_SCHEMA, &payload)?)
}

impl Writer<'_> {
    fn scope(&mut self, at: usize) -> Result<usize, Malformed> {
        if let Some(place) = self.placed[at] {
            return Ok(place);
        }
        let row = match &self.graph.scopes[at] {
            Scope::Given { locals, facts } => {
                let types = list(locals.iter().map(|(_, ty)| self.ty(ty)))?;
                let facts = list(facts.iter().map(|(name, fact)| {
                    let mut row = vec![name.as_ref().into()];
                    row.extend(self.equation(at, fact)?);
                    Ok(CborValue::Array(row))
                }))?;
                vec![types, facts]
            }
            Scope::Local { outer, ty, .. } => vec![number(self.scope(*outer)?), self.ty(ty)?],
            Scope::Case { outer, local, case } => vec![
                number(self.scope(*outer)?),
                number(level(&self.names[*outer], local)?),
                pattern(case, &mut Vec::new())?,
            ],
        };
        let place = self.scopes.place(CborValue::Array(row));
        self.placed[at] = Some(place);
        Ok(place)
    }

    fn ty(&mut self, t: &Ty) -> Row {
        Ok(number(self.types.place(ty(t)?)))
    }

    fn term(&mut self, scope: usize, t: &Term) -> Row {
        let row = term(t, &self.names[scope], &mut Vec::new())?;
        Ok(number(self.terms.place(row)))
    }

    fn equation(&mut self, scope: usize, equation: &Equation) -> Result<[CborValue; 3], Malformed> {
        Ok([
            self.ty(&equation.ty)?,
            self.term(scope, &equation.left)?,
            self.term(scope, &equation.right)?,
        ])
    }

    fn step(&mut self, at: usize, premises: &[usize]) -> Result<usize, Malformed> {
        let node = &self.graph.nodes[at];
        let (name, version) = &node.profile;
        let profile = [name.as_str().into(), CborValue::Unsigned((*version).into())];
        let mut out = vec![
            number(self.scope(node.scope)?),
            number(self.profiles.place(CborValue::Array(profile.into()))),
        ];
        out.extend(self.equation(node.scope, &node.equation)?);
        let premises = premises.iter().map(|p| number(*p));
        out.push(match &node.step {
            Step::Compute => row(0, []),
            Step::Flip(_) => row(1, premises),
            Step::Chain(_) => row(2, premises),
            Step::Under(hole, context, _) => {
                let context = Term::Lam(hole.clone(), Rc::new(context.clone()));
                row(
                    3,
                    [self.term(node.scope, &context)?]
                        .into_iter()
                        .chain(premises),
                )
            }
            Step::Pointwise(_) => row(4, premises),
            Step::Cases(_) => row(5, premises),
            Step::Given(fact) => row(6, [fact.as_ref().into()]),
            Step::Apply(rule) => {
                let types = list(rule.types.iter().map(|(name, ty)| {
                    Ok(CborValue::Array(vec![name.as_str().into(), self.ty(ty)?]))
                }))?;
                let values = list(rule.values.iter().map(|(name, value)| {
                    let value = self.term(node.scope, value)?;
                    Ok(CborValue::Array(vec![name.as_str().into(), value]))
                }))?;
                let name = rule.rule.as_str().into();
                let version = CborValue::Unsigned(rule.version.into());
                row(
                    7,
                    [
                        name,
                        version,
                        types,
                        values,
                        CborValue::Array(premises.collect()),
                    ],
                )
            }
        });
        Ok(self.steps.place(CborValue::Array(out)))
    }
}

fn ty(t: &Ty) -> Row {
    Ok(match t {
        Ty::Rigid(name) => row(0, [name.as_str().into()]),
        Ty::Bool => row(1, []),
        Ty::Int => row(2, []),
        Ty::Data { module, name, args } => {
            let args = list(args.iter().map(ty))?;
            row(3, [module.as_str().into(), name.as_str().into(), args])
        }
        Ty::Fun(a, b) => row(4, [ty(a)?, ty(b)?]),
        Ty::Refused(_) => return invalid("a type is outside the domain"),
    })
}

/// `t` over `locals`, the innermost last. `bound` are the names bound inside it
/// so far.
pub(super) fn term(t: &Term, locals: &[Rc<str>], bound: &mut Vec<Rc<str>>) -> Row {
    Ok(match t {
        Term::Var(name) => match bound.iter().rev().position(|n| n == name) {
            Some(index) => row(1, [number(index)]),
            None => row(0, [number(level(locals, name)?)]),
        },
        Term::Lit(l) => row(2, [literal(l)?]),
        Term::Lam(name, body) => {
            bound.push(name.clone());
            let body = term(body, locals, bound)?;
            bound.pop();
            row(3, [body])
        }
        Term::App(f, a) => row(4, [term(f, locals, bound)?, term(a, locals, bound)?]),
        Term::Con(c) => row(5, [constructor(c)]),
        Term::Match(scrutinee, arms) => {
            let scrutinee = term(scrutinee, locals, bound)?;
            let arms = list(arms.iter().map(|arm| {
                let mark = bound.len();
                let pattern = pattern(&arm.pat, bound)?;
                let body = term(&arm.body, locals, bound)?;
                bound.truncate(mark);
                Ok(CborValue::Array(vec![pattern, body]))
            }))?;
            row(6, [scrutinee, arms])
        }
        Term::Let(name, value, body) => {
            let value = term(value, locals, bound)?;
            bound.push(name.clone());
            let body = term(body, locals, bound)?;
            bound.pop();
            row(7, [value, body])
        }
        Term::Def(def) => match &**def {
            Def::Value { module, name } => row(8, [module.as_str().into(), name.as_str().into()]),
            Def::Method { dict, name } => row(9, [dictionary(dict)?, name.as_str().into()]),
        },
    })
}

fn pattern(p: &Pat, bound: &mut Vec<Rc<str>>) -> Row {
    Ok(match p {
        Pat::Wild => row(0, []),
        Pat::Bind(name) => {
            bound.push(name.clone());
            row(1, [])
        }
        Pat::Lit(l) => row(2, [literal(l)?]),
        Pat::Con(c, fields) => {
            let fields = list(fields.iter().map(|field| pattern(field, bound)))?;
            row(3, [constructor(c), fields])
        }
    })
}

fn constructor(c: &Ctor) -> CborValue {
    let names = [&c.module, &c.ty, &c.name].map(|name| name.as_str().into());
    CborValue::Array(names.into_iter().chain([number(c.arity)]).collect())
}

fn literal(l: &Literal) -> Row {
    Ok(match &l.0 {
        Lit::Int(n) => row(0, [CborValue::from_i32(*n)]),
        Lit::Bool(b) => row(1, [CborValue::Bool(*b)]),
        Lit::Unit => row(2, []),
        Lit::Float(x) => row(3, [CborValue::Unsigned(x.to_bits())]),
        Lit::String(text) => row(4, [text.as_str().into()]),
        Lit::BigInt(digits) => row(5, [digits.as_str().into()]),
        _ => return invalid("a literal of a fixed width is outside the domain"),
    })
}

/// Only an instance without a context has methods that a proof can unfold.
fn dictionary(dict: &Dict) -> Row {
    Ok(CborValue::Array(match dict {
        Dict::Instance { module, name, args } if args.is_empty() => {
            vec![module.as_str().into(), name.as_str().into()]
        }
        Dict::Super { dict, class } => vec![dictionary(dict)?, class.as_str().into()],
        _ => return invalid("a method is not of one known instance"),
    }))
}
