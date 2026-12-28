//! Explicit induction over a static index (`docs/formal/index-induction.md`):
//! the model's own check of exported evidence. It shares no code with the
//! rule of the compiler's tests; both read the files of
//! `tests/index_induction`.
//!
//! The branches of an elimination come from the declaration of the kind, so a
//! field is recursive when the declaration says so. Conversions are the
//! model's own ([`check_conv`]).

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use serde_json::Value;

use super::conversion::{ConvCert, Equation, Step, Verdict, check_conv};
use super::kinds::{IndexKind, KindDecl};
use super::reduce::{DEPTH, Reducer, STEPS};
use super::{Body, Fun, Stop, prims, substitute};
use crate::check::map_type_children;
use crate::decls::Decls;
use crate::syntax::{Name, Path};
use crate::translate::types::index::{INDEX, number, number_of};
use crate::types::{Type, Var};

/// What a parameter ranges over: a kind of data, or any term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Domain {
    Nat,
    List,
    Any,
}

/// `kind Nat = Zero | Succ Nat` and `kind List a = Nil | Cons a (List a)`:
/// the kinds a proof may eliminate, in the order of [`Domain`].
#[must_use]
pub fn eliminated() -> [KindDecl; 2] {
    let a = || IndexKind::Var(Name::from("a"));
    let decl = |name: &str, params: &[&str], members: Vec<(&str, Vec<IndexKind>)>| KindDecl {
        path: Path::new(INDEX, name),
        params: params.iter().map(|&p| Name::from(p)).collect(),
        members: (members.into_iter())
            .map(|(member, fields)| (Name::from(member), fields))
            .collect(),
    };
    let nat = IndexKind::Named(Path::new(INDEX, "Nat"));
    let list = IndexKind::App(
        Box::new(IndexKind::Named(Path::new(INDEX, "List"))),
        Box::new(a()),
    );
    [
        decl("Nat", &[], vec![("Zero", vec![]), ("Succ", vec![nat])]),
        decl(
            "List",
            &["a"],
            vec![("Nil", vec![]), ("Cons", vec![a(), list])],
        ),
    ]
}

/// The definitions of a reader and the digest it knows each by.
pub struct Reader<'d> {
    pub module: &'d str,
    pub decls: &'d Decls,
    pub digests: &'d HashMap<String, String>,
}

/// One checked statement.
#[derive(PartialEq)]
struct Statement {
    params: Vec<Domain>,
    left: Type,
    right: Type,
}

/// The goal of an induction, for its recursive field.
struct Hypothesis {
    field: Type,
    left: Type,
    right: Type,
}

/// What a proof may cite.
struct Known<'r> {
    reader: &'r Reader<'r>,
    equations: Vec<Equation>,
    bodies: HashMap<Path, Body>,
    lemmas: Vec<Statement>,
}

type Checked<T> = Result<T, Verdict>;

fn malformed<T>(why: &str) -> Checked<T> {
    Err(Verdict::InvalidCertificate(why.to_owned()))
}

/// Replays `evidence` for the `goal` its reader states.
#[must_use]
pub fn replay(reader: &Reader<'_>, goal: &Value, evidence: &Value) -> Verdict {
    match replayed(reader, goal, evidence) {
        Ok(()) => Verdict::Proved,
        Err(verdict) => verdict,
    }
}

fn replayed(reader: &Reader<'_>, goal: &Value, evidence: &Value) -> Checked<()> {
    let (Some(definitions), Some(lemmas)) = (
        evidence["definitions"].as_object(),
        evidence["lemmas"].as_array(),
    ) else {
        return malformed("an evidence has definitions and lemmas");
    };
    let mut known = Known {
        reader,
        equations: Vec::new(),
        bodies: HashMap::new(),
        lemmas: Vec::new(),
    };
    for (name, digest) in definitions {
        let path = Path::new(reader.module, name);
        let own = reader.digests.get(name).map(String::as_str);
        let (Some(body), true) = (
            reader.decls.type_lets.get(&path),
            own.is_some() && own == digest.as_str(),
        ) else {
            return malformed("a definition is not the reader's");
        };
        let recursive = reader.decls.recursive_type_lets.contains(&path);
        known.equations.push(Equation::new(
            path.clone(),
            Rc::new(body.clone()),
            recursive,
        ));
        known.bodies.insert(path, body.clone());
    }
    let proved = (lemmas.last()).map(|l| known.statement(&l["statement"]));
    if proved.transpose()? != Some(known.statement(goal)?) {
        return malformed("the evidence proves another goal");
    }
    for lemma in lemmas {
        let statement = known.statement(&lemma["statement"])?;
        let Statement {
            params,
            left,
            right,
        } = &statement;
        known.prove(params, None, [left, right], &lemma["proof"])?;
        known.lemmas.push(statement);
    }
    Ok(())
}

impl Known<'_> {
    fn statement(&self, value: &Value) -> Checked<Statement> {
        let domain = |v: &Value| match v.as_str() {
            Some("Nat") => Ok(Domain::Nat),
            Some("List") => Ok(Domain::List),
            Some("Any") => Ok(Domain::Any),
            _ => malformed("a parameter ranges over Nat, List or Any"),
        };
        let params: Vec<Domain> = items(&value["params"])?
            .iter()
            .map(domain)
            .collect::<Checked<_>>()?;
        Ok(Statement {
            left: self.term(&value["left"], params.len())?,
            right: self.term(&value["right"], params.len())?,
            params,
        })
    }

    /// The term `value` writes over the first `n` parameters.
    fn term(&self, value: &Value, n: usize) -> Checked<Type> {
        let variable = |name: &str| {
            let slot = name.strip_prefix('x').and_then(|s| s.parse::<usize>().ok());
            slot.filter(|slot| *slot < n).map(parameter)
        };
        let term = match value {
            Value::Number(k) => k.as_u64().map(|k| number(i128::from(k))),
            Value::String(name) => variable(name),
            Value::Array(parts) => {
                let Some((Value::String(name), args)) = parts.split_first() else {
                    return malformed("an application starts with a name");
                };
                let args = (args.iter())
                    .map(|a| self.term(a, n))
                    .collect::<Checked<Vec<_>>>()?;
                self.application(name, args)
            }
            _ => None,
        };
        term.map_or_else(|| malformed("no index term over these parameters"), Ok)
    }

    fn application(&self, name: &str, mut args: Vec<Type>) -> Option<Type> {
        let path = Path::new(self.reader.module, name);
        match (name, args.len()) {
            ("Succ", 1) => prims::succ(args.pop()?).ok(),
            ("Nil", 0) => Some(Type::con(INDEX, "Nil")),
            ("Cons", 2) => {
                let tail = args.pop()?;
                Some(prims::cons(args.pop()?, tail))
            }
            ("Succ" | "Nil" | "Cons", _) => None,
            _ if self.reader.decls.type_lets.contains_key(&path) => {
                Some(Type::Stuck(Fun::Named(path), args.into()))
            }
            _ => Some(args.into_iter().fold(Type::Con(path), Type::app)),
        }
    }

    /// Whether `proof` proves `left = right` under `ctx`.
    fn prove(
        &self,
        ctx: &[Domain],
        hypothesis: Option<&Hypothesis>,
        [left, right]: [&Type; 2],
        proof: &Value,
    ) -> Checked<()> {
        let rule = proof.as_object().filter(|o| o.len() == 1);
        let Some((rule, body)) = rule.and_then(|o| o.iter().next()) else {
            return malformed("a proof is one rule");
        };
        let n = ctx.len();
        match rule.as_str() {
            "conv" => {
                let [a, b] = parts(body)?;
                self.converts([left, right], [self.steps(a)?, self.steps(b)?])
            }
            "symm" => self.prove(ctx, hypothesis, [right, left], body),
            "trans" => {
                let [mid, first, second] = parts(body)?;
                let mid = self.term(mid, n)?;
                self.prove(ctx, hypothesis, [left, &mid], first)?;
                self.prove(ctx, hypothesis, [&mid, right], second)
            }
            "cong" => {
                let (a, b) = (self.term(&body["left"], n)?, self.term(&body["right"], n)?);
                let hole = |value: &Type| self.context(&body["context"], n, value);
                if hole(&a)? != *left || hole(&b)? != *right {
                    return malformed("a congruence is about other sides");
                }
                self.prove(ctx, hypothesis, [&a, &b], &body["proof"])
            }
            "hyp" => match hypothesis {
                Some(h)
                    if self.term(body, n)? == h.field && *left == h.left && *right == h.right =>
                {
                    Ok(())
                }
                _ => malformed("no hypothesis says this here"),
            },
            "use" => {
                let [lemma, args] = parts(body)?;
                self.lemma(ctx, [left, right], lemma, args)
            }
            "ind" => {
                let [slot, branches] = parts(body)?;
                self.induction(ctx, [left, right], slot, branches)
            }
            _ => malformed("an unknown rule"),
        }
    }

    /// `context` with `value` in its hole: the hole is one more parameter.
    fn context(&self, context: &Value, n: usize, value: &Type) -> Checked<Type> {
        fn numbered(context: &Value, n: usize) -> Value {
            match context {
                Value::String(s) if s == "_" => Value::String(format!("x{n}")),
                // the hole has one name only
                Value::String(s) if *s == format!("x{n}") => Value::Null,
                Value::Array(parts) => Value::Array(parts.iter().map(|p| numbered(p, n)).collect()),
                other => other.clone(),
            }
        }
        let context = self.term(&numbered(context, n), n + 1)?;
        Ok(put(&context, &[(slot_name(n), value.clone())]))
    }

    fn converts(&self, [left, right]: [&Type; 2], trace: [Vec<Step>; 2]) -> Checked<()> {
        let verdict = check_conv(&ConvCert {
            sides: [left.clone(), right.clone()],
            equations: self.equations.clone(),
            aliases: Vec::new(),
            trace,
        });
        match verdict {
            Verdict::Proved => Ok(()),
            other => Err(other),
        }
    }

    fn steps(&self, steps: &Value) -> Checked<Vec<Step>> {
        (items(steps)?.iter())
            .map(|step| match step {
                Value::String(name) => Ok(Step::Call(Path::new(self.reader.module, name))),
                Value::Number(arm) => arm
                    .as_u64()
                    .and_then(|arm| usize::try_from(arm).ok())
                    .map_or_else(|| malformed("no arm"), |arm| Ok(Step::Arm(arm))),
                _ => malformed("a step is a call or an arm"),
            })
            .collect()
    }

    fn lemma(
        &self,
        ctx: &[Domain],
        [left, right]: [&Type; 2],
        lemma: &Value,
        args: &Value,
    ) -> Checked<()> {
        let index = lemma.as_u64().and_then(|i| usize::try_from(i).ok());
        let Some(lemma) = index.and_then(|i| self.lemmas.get(i)) else {
            return malformed("a proof uses only the lemmas before it");
        };
        let args = (items(args)?.iter())
            .map(|a| self.term(a, ctx.len()))
            .collect::<Checked<Vec<_>>>()?;
        if args.len() != lemma.params.len() {
            return malformed("a lemma takes one argument for each parameter");
        }
        let at: Vec<(Name, Type)> = (args.iter().enumerate())
            .map(|(slot, arg)| (slot_name(slot), arg.clone()))
            .collect();
        if put(&lemma.left, &at) != *left || put(&lemma.right, &at) != *right {
            return malformed("the lemma at these arguments says something else");
        }
        (lemma.params.iter().zip(&args)).try_for_each(|(d, arg)| self.value(ctx, *d, arg))
    }

    fn value(&self, ctx: &[Domain], domain: Domain, arg: &Type) -> Checked<()> {
        let as_is = |t: &Type| t.clone();
        let reducer = Reducer::with_budget(&self.bodies, &as_is, STEPS, DEPTH, false);
        match reducer.normal(arg) {
            Ok(normal) if is_value(ctx, domain, &normal) => Ok(()),
            Ok(_) | Err(Stop::Stuck) => Err(Verdict::Unproved),
            Err(Stop::Domain(why)) => Err(Verdict::OutsideDomain(why)),
            Err(Stop::Budget | Stop::Limit(_)) => Err(Verdict::BudgetExhausted),
        }
    }

    fn induction(
        &self,
        ctx: &[Domain],
        [left, right]: [&Type; 2],
        slot: &Value,
        branches: &Value,
    ) -> Checked<()> {
        let slot = slot.as_u64().and_then(|i| usize::try_from(i).ok());
        let [nat, list] = eliminated();
        let (slot, kind) = match slot.and_then(|slot| Some((slot, ctx.get(slot)?))) {
            Some((slot, Domain::Nat)) => (slot, nat),
            Some((slot, Domain::List)) => (slot, list),
            _ => return malformed("only a natural or a list has an induction rule"),
        };
        let branches = items(branches)?;
        if branches.len() != kind.members.len() {
            return malformed("an elimination has one branch for each constructor");
        }
        for ((member, fields), branch) in kind.members.iter().zip(branches) {
            let [name, proof] = parts(branch)?;
            if name.as_str() != Some(&**member) {
                return malformed("a branch of another constructor");
            }
            let mut ctx = ctx.to_vec();
            let mut recursive = false;
            let args: Vec<Type> = (fields.iter())
                .map(|field| {
                    if mentions(field, &kind.path) {
                        recursive = true;
                        parameter(slot)
                    } else {
                        ctx.push(Domain::Any);
                        parameter(ctx.len() - 1)
                    }
                })
                .collect();
            let value = match &**member {
                "Zero" => number(0),
                name => (self.application(name, args))
                    .map_or_else(|| malformed("no value of this constructor"), Ok)?,
            };
            let hypothesis = recursive.then(|| Hypothesis {
                field: parameter(slot),
                left: left.clone(),
                right: right.clone(),
            });
            let at = [(slot_name(slot), value)];
            let sides = [&put(left, &at), &put(right, &at)];
            self.prove(&ctx, hypothesis.as_ref(), sides, proof)?;
        }
        Ok(())
    }
}

fn mentions(field: &IndexKind, kind: &Path) -> bool {
    match field {
        IndexKind::Named(path) => path == kind,
        IndexKind::App(head, _) => mentions(head, kind),
        _ => false,
    }
}

fn slot_name(slot: usize) -> Name {
    Name::from(format!("x{slot}").as_str())
}

fn parameter(slot: usize) -> Type {
    Type::Var(Var::Named(slot_name(slot)))
}

fn items(value: &Value) -> Checked<&Vec<Value>> {
    value.as_array().map_or_else(|| malformed("a list"), Ok)
}

fn parts<const N: usize>(value: &Value) -> Checked<&[Value; N]> {
    let parts = items(value)?.as_slice().try_into().ok();
    parts.map_or_else(|| malformed("a rule with other parts"), Ok)
}

/// `t` with `at`, where `Succ` of a number is that number's successor again.
fn put(t: &Type, at: &[(Name, Type)]) -> Type {
    fn folded(t: &Type) -> Type {
        let t = map_type_children(t, &folded, &Path::clone);
        match &t {
            Type::App(head, n) if **head == Type::con(INDEX, "Succ") && number_of(n).is_some() => {
                prims::succ((**n).clone()).unwrap_or(t)
            }
            _ => t,
        }
    }
    folded(&substitute(t, at))
}

/// Whether a normal form is built of the constructors of `domain` and of
/// parameters that range over it.
fn is_value(ctx: &[Domain], domain: Domain, normal: &Type) -> bool {
    let own: HashSet<Name> = (ctx.iter().enumerate())
        .filter(|(_, d)| **d == domain)
        .map(|(slot, _)| slot_name(slot))
        .collect();
    let mut rest = normal;
    loop {
        rest = match (domain, rest) {
            (Domain::Any, _) => return true,
            (_, Type::Var(Var::Named(name))) => return own.contains(name),
            (Domain::Nat, t) if number_of(t).is_some_and(|n| n >= 0) => return true,
            (Domain::List, t) if *t == Type::con(INDEX, "Nil") => return true,
            (Domain::Nat, Type::App(head, n)) if **head == Type::con(INDEX, "Succ") => n,
            (Domain::List, Type::App(head, tail)) if matches!(&**head, Type::App(cons, _) if **cons == Type::con(INDEX, "Cons")) => {
                tail
            }
            _ => return false,
        };
    }
}
