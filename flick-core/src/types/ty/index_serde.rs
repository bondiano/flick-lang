//! An interface carries an index and a checked type-level body as a `Type`:
//! each form is an application of a constructor of the module `$term` to its
//! parts, so that publishing them reuses the serialization of types and adds
//! none of its own to the compiler.

use std::sync::Arc;

use flick_ir::Lang;
use serde::{Deserialize, Deserializer, Serialize, Serializer, de};

use super::Type;
use super::index::{Body, Builtin, Ctor, Fun, Index, Lam, Lit, Op, Pat, Term};
use crate::types::lang::primitive_arity;

const MODULE: &str = "$term";

fn form(tag: &str, parts: impl IntoIterator<Item = Type>) -> Type {
    Type::apps(Type::con(MODULE, tag), parts)
}

fn text(s: &impl ToString) -> Type {
    Type::Symbol(s.to_string())
}

fn name(module: &str, name: &str) -> Type {
    Type::con(module, name)
}

fn all<T>(items: &[T], f: impl Fn(&T) -> Type) -> Type {
    Type::Tuple(items.iter().map(f).collect())
}

fn index(i: &Index) -> Type {
    match i {
        Index::Int(n) => form("Int", [text(n)]),
        Index::Char(c) => form("Char", [text(c)]),
        Index::List(items) => form("Items", [Type::Tuple(items.clone())]),
        Index::Cons(head, tail) => form("Pair", [(**head).clone(), (**tail).clone()]),
        Index::Succ(n) => form("Next", [(**n).clone()]),
        Index::Apply { fun, args } => {
            let fun = match fun {
                Fun::Let { module, name: n } => form("Let", [name(module, n)]),
                Fun::Closure { lam: l, env } => {
                    form("Closure", [lam(l), Type::Tuple(env.to_vec())])
                }
                Fun::Thunk { term: t, env } => form("Thunk", [term(t), Type::Tuple(env.to_vec())]),
                Fun::Builtin(b) => form("Builtin", [builtin(*b)]),
            };
            form("Apply", [fun, Type::Tuple(args.clone())])
        }
    }
}

fn read_index(t: &Type) -> Option<Index> {
    let (tag, args) = parts(t)?;
    let one = |t: &Type| Some(Box::new(t.clone()));
    Some(match (tag, &args[..]) {
        ("Int", [n]) => Index::Int(symbol(n)?.parse().ok()?),
        ("Char", [c]) => {
            let mut chars = symbol(c)?.chars();
            let c = chars.next()?;
            if chars.next().is_some() {
                return None;
            }
            Index::Char(c)
        }
        ("Items", [list]) => Index::List(items(list)?.to_vec()),
        ("Pair", [head, tail]) => Index::Cons(one(head)?, one(tail)?),
        ("Next", [n]) => Index::Succ(one(n)?),
        ("Apply", [fun, args]) => {
            let (tag, parts) = parts(fun)?;
            let env = |t: &Type| Some(items(t)?.to_vec());
            let fun = match (tag, &parts[..]) {
                ("Let", [n]) => {
                    let (module, name) = named(n)?;
                    Fun::Let { module, name }
                }
                ("Closure", [l, e]) => Fun::Closure {
                    lam: Arc::new(read_lam(l)?),
                    env: env(e)?.into(),
                },
                ("Thunk", [t, e]) => Fun::Thunk {
                    term: Arc::new(read_term(t)?),
                    env: env(e)?.into(),
                },
                ("Builtin", [b]) => Fun::Builtin(read_builtin(symbol(b)?)?),
                _ => return None,
            };
            Index::Apply {
                fun,
                args: items(args)?.to_vec(),
            }
        }
        _ => return None,
    })
}

impl Serialize for Index {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        index(self).serialize(s)
    }
}

impl<'de> Deserialize<'de> for Index {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Index, D::Error> {
        let t = Type::deserialize(d)?;
        read_index(&t).ok_or_else(malformed)
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn span_text([s, e]: [u32; 2]) -> Type {
    Type::Symbol(format!("{s}:{e}"))
}

#[cfg(not(target_arch = "wasm32"))]
fn read_span_text(t: &Type) -> Option<[u32; 2]> {
    let (s, e) = symbol(t)?.split_once(':')?;
    Some([s.parse().ok()?, e.parse().ok()?])
}

#[cfg(not(target_arch = "wasm32"))]
fn body(b: &Body) -> Type {
    if b.at.is_none() && b.branches.is_empty() {
        form("Body", [all(&b.params, pat), term(&b.term)])
    } else {
        let at = b.at.map_or_else(|| Type::Symbol(String::new()), span_text);
        let branches = all(&b.branches, |&pair| span_text(pair));
        form("Body", [all(&b.params, pat), term(&b.term), at, branches])
    }
}

#[cfg(target_arch = "wasm32")]
fn body(b: &Body) -> Type {
    form("Body", [all(&b.params, pat), term(&b.term)])
}

fn lam(l: &Lam) -> Type {
    form("Lam", [pat(&l.pat), term(&l.body)])
}

fn term(t: &Term) -> Type {
    match t {
        Term::Var(i) => form("Var", [text(&i)]),
        Term::Let { module, name: n } => form("Let", [name(module, n)]),
        Term::Builtin(b) => form("Builtin", [builtin(*b)]),
        Term::Ty(ty, holes) => {
            let holes = all(holes, |(n, i)| Type::Tuple(vec![text(&n), text(&i)]));
            form("Ty", [ty.clone(), holes])
        }
        Term::Lit(l) => form("Lit", [lit(l)]),
        Term::List(items) => form("List", [all(items, term)]),
        Term::Tuple(items) => form("Tuple", [all(items, term)]),
        Term::Lam(l) => lam(l),
        Term::App(f, a) => form("App", [term(f), term(a)]),
        Term::If(c, y, n) => form("If", [term(c), term(y), term(n)]),
        Term::Match(s, arms) => {
            let arms = all(arms, |(p, t)| Type::Tuple(vec![pat(p), term(t)]));
            form("Match", [term(s), arms])
        }
        Term::Local(p, v, rest) => form("Local", [pat(p), term(v), term(rest)]),
        Term::Op(op, a, b, truth) => form(
            "Op",
            [text(&format!("{op:?}")), term(a), term(b), text(&truth)],
        ),
    }
}

fn builtin(b: Builtin) -> Type {
    match b {
        Builtin::Succ => text(&"Succ"),
        Builtin::Cons => text(&"Cons"),
        Builtin::Row(op) => text(&format!("row:{}", op.name())),
    }
}

fn lit(l: &Lit) -> Type {
    match l {
        Lit::Int(n) => text(&format!("i{n}")),
        Lit::Char(c) => text(&format!("c{c}")),
        Lit::Symbol(s) => text(&format!("s{s}")),
    }
}

fn pat(p: &Pat) -> Type {
    match p {
        Pat::Any => form("Any", []),
        Pat::Var => form("Bind", []),
        Pat::Con(c, fields) => form("Con", [ctor(c), all(fields, pat)]),
        Pat::Or(alternatives) => form("Or", [all(alternatives, pat)]),
    }
}

fn ctor(c: &Ctor) -> Type {
    match c {
        Ctor::Member { module, name: n } => form("Member", [name(module, n)]),
        Ctor::Zero => form("Zero", []),
        Ctor::Succ => form("Succ", []),
        Ctor::Nil => form("Nil", []),
        Ctor::Cons => form("Cons", []),
        Ctor::Tuple(n) => form("Tuple", [text(&n)]),
        Ctor::Lit(l) => form("Lit", [lit(l)]),
        Ctor::Type { module, name: n } => form("Type", [name(module, n)]),
        Ctor::Let { module, name: n } => form("Let", [name(module, n)]),
    }
}

/// The tag and the parts of an encoded form.
fn parts(t: &Type) -> Option<(&str, Vec<&Type>)> {
    let (head, args) = t.spine();
    match head {
        Type::Con { module, name } if module == MODULE => Some((name, args)),
        _ => None,
    }
}

fn items(t: &Type) -> Option<&[Type]> {
    match t {
        Type::Tuple(items) => Some(items),
        _ => None,
    }
}

fn symbol(t: &Type) -> Option<&str> {
    match t {
        Type::Symbol(s) => Some(s),
        _ => None,
    }
}

fn named(t: &Type) -> Option<(String, String)> {
    match t {
        Type::Con { module, name } => Some((module.to_string(), name.to_string())),
        _ => None,
    }
}

fn many<T>(t: &Type, f: impl Fn(&Type) -> Option<T>) -> Option<Vec<T>> {
    items(t)?.iter().map(f).collect()
}

#[cfg(not(target_arch = "wasm32"))]
fn read_body(t: &Type) -> Option<Body> {
    let (tag, args) = parts(t)?;
    match (tag, &args[..]) {
        ("Body", [params, t]) => Some(Body {
            params: many(params, read_pat)?,
            term: read_term(t)?,
            at: None,
            branches: Vec::new(),
            calls: Vec::new(),
        }),
        ("Body", [params, t, at, branches]) => Some(Body {
            params: many(params, read_pat)?,
            term: read_term(t)?,
            at: if symbol(at)?.is_empty() {
                None
            } else {
                Some(read_span_text(at)?)
            },
            branches: many(branches, read_span_text)?,
            calls: Vec::new(),
        }),
        _ => None,
    }
}

#[cfg(target_arch = "wasm32")]
fn read_body(t: &Type) -> Option<Body> {
    let (tag, args) = parts(t)?;
    match (tag, &args[..]) {
        ("Body", [params, t] | [params, t, _, _]) => Some(Body {
            params: many(params, read_pat)?,
            term: read_term(t)?,
            at: None,
            calls: Vec::new(),
        }),
        _ => None,
    }
}

fn read_lam(t: &Type) -> Option<Lam> {
    let (tag, args) = parts(t)?;
    match (tag, &args[..]) {
        ("Lam", [p, body]) => Some(Lam {
            pat: read_pat(p)?,
            body: read_term(body)?,
        }),
        _ => None,
    }
}

fn read_term(t: &Type) -> Option<Term> {
    let sub = |t: &Type| read_term(t).map(Arc::new);
    let (tag, args) = parts(t)?;
    Some(match (tag, &args[..]) {
        ("Var", [i]) => Term::Var(symbol(i)?.parse().ok()?),
        ("Let", [n]) => {
            let (module, name) = named(n)?;
            Term::Let { module, name }
        }
        ("Builtin", [b]) => Term::Builtin(read_builtin(symbol(b)?)?),
        ("Ty", [ty, holes]) => Term::Ty(
            (*ty).clone(),
            many(holes, |h| match items(h)? {
                [n, i] => Some((symbol(n)?.to_owned(), symbol(i)?.parse().ok()?)),
                _ => None,
            })?,
        ),
        ("Lit", [l]) => Term::Lit(read_lit(l)?),
        ("List", [items]) => Term::List(many(items, read_term)?),
        ("Tuple", [items]) => Term::Tuple(many(items, read_term)?),
        ("Lam", _) => Term::Lam(Arc::new(read_lam(t)?)),
        ("App", [f, a]) => Term::App(sub(f)?, sub(a)?),
        ("If", [c, y, n]) => Term::If(sub(c)?, sub(y)?, sub(n)?),
        ("Match", [s, arms]) => Term::Match(
            sub(s)?,
            many(arms, |arm| match items(arm)? {
                [p, t] => Some((read_pat(p)?, read_term(t)?)),
                _ => None,
            })?,
        ),
        ("Local", [p, v, rest]) => Term::Local(read_pat(p)?, sub(v)?, sub(rest)?),
        ("Op", [op, a, b, truth]) => Term::Op(
            read_op(symbol(op)?)?,
            sub(a)?,
            sub(b)?,
            symbol(truth)?.to_owned(),
        ),
        _ => return None,
    })
}

fn read_builtin(s: &str) -> Option<Builtin> {
    match s {
        "Succ" => Some(Builtin::Succ),
        "Cons" => Some(Builtin::Cons),
        _ => Lang::from_name(s.strip_prefix("row:")?)
            .filter(|op| primitive_arity(*op).is_some())
            .map(Builtin::Row),
    }
}

fn read_op(s: &str) -> Option<Op> {
    [
        Op::Add,
        Op::Sub,
        Op::Mul,
        Op::Div,
        Op::Rem,
        Op::Lt,
        Op::Le,
        Op::Gt,
        Op::Ge,
        Op::Eq,
        Op::Ne,
        Op::And,
        Op::Or,
    ]
    .into_iter()
    .find(|op| format!("{op:?}") == s)
}

fn read_lit(t: &Type) -> Option<Lit> {
    let s = symbol(t)?;
    let mut chars = s.chars();
    let rest = &s[1..];
    Some(match chars.next()? {
        'i' => Lit::Int(rest.parse().ok()?),
        'c' => {
            let mut c = rest.chars();
            let ch = c.next()?;
            if c.next().is_some() {
                return None;
            }
            Lit::Char(ch)
        }
        's' => Lit::Symbol(rest.to_owned()),
        _ => return None,
    })
}

fn read_pat(t: &Type) -> Option<Pat> {
    let (tag, args) = parts(t)?;
    Some(match (tag, &args[..]) {
        ("Any", []) => Pat::Any,
        ("Bind", []) => Pat::Var,
        ("Con", [c, fields]) => Pat::Con(read_ctor(c)?, many(fields, read_pat)?),
        ("Or", [alternatives]) => Pat::Or(many(alternatives, read_pat)?),
        _ => return None,
    })
}

fn read_ctor(t: &Type) -> Option<Ctor> {
    let pair = |n: &Type| named(n);
    let (tag, args) = parts(t)?;
    Some(match (tag, &args[..]) {
        ("Member", [n]) => {
            let (module, name) = pair(n)?;
            Ctor::Member { module, name }
        }
        ("Zero", []) => Ctor::Zero,
        ("Succ", []) => Ctor::Succ,
        ("Nil", []) => Ctor::Nil,
        ("Cons", []) => Ctor::Cons,
        ("Tuple", [n]) => Ctor::Tuple(symbol(n)?.parse().ok()?),
        ("Lit", [l]) => Ctor::Lit(read_lit(l)?),
        ("Type", [n]) => {
            let (module, name) = pair(n)?;
            Ctor::Type { module, name }
        }
        ("Let", [n]) => {
            let (module, name) = pair(n)?;
            Ctor::Let { module, name }
        }
        _ => return None,
    })
}

fn malformed<E: de::Error>() -> E {
    E::custom("a malformed type-level expression")
}

/// `#[serde(with)]` for the body a `type let` publishes.
pub(crate) mod body_option {
    use super::{Arc, Body, Deserialize, Deserializer, Serialize, Serializer, Type};

    #[allow(clippy::ref_option, reason = "serde passes the field by reference")]
    pub(crate) fn serialize<S: Serializer>(b: &Option<Arc<Body>>, s: S) -> Result<S::Ok, S::Error> {
        b.as_deref().map(super::body).serialize(s)
    }

    pub(crate) fn deserialize<'de, D: Deserializer<'de>>(
        d: D,
    ) -> Result<Option<Arc<Body>>, D::Error> {
        Option::<Type>::deserialize(d)?
            .map(|t| {
                super::read_body(&t)
                    .map(Arc::new)
                    .ok_or_else(super::malformed)
            })
            .transpose()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[allow(clippy::too_many_lines, reason = "one value with every form")]
    fn every_form_of_a_body_reads_back_as_written() {
        let module = "App.Kinds".to_owned();
        let member = |name: &str| Ctor::Member {
            module: module.clone(),
            name: name.to_owned(),
        };
        let var = |i| Arc::new(Term::Var(i));
        let arms = vec![
            (
                Pat::Con(member("Yes"), Vec::new()),
                Term::Lit(Lit::Int(i128::MIN)),
            ),
            (
                Pat::Or(vec![
                    Pat::Con(Ctor::Tuple(2), vec![Pat::Var, Pat::Any]),
                    Pat::Any,
                ]),
                Term::Lit(Lit::Char('é')),
            ),
            (
                Pat::Con(Ctor::Lit(Lit::Symbol("a b".into())), Vec::new()),
                Term::List(vec![]),
            ),
            (
                Pat::Con(Ctor::Cons, vec![Pat::Var, Pat::Con(Ctor::Nil, vec![])]),
                Term::Var(1),
            ),
        ];
        let template = Type::app(Type::con("Prelude", "List"), Type::Var("a".into()));
        let lam = Lam {
            pat: Pat::Var,
            body: Term::Op(Op::Ge, var(0), var(1), module.clone()),
        };
        let term = Term::Local(
            Pat::Con(Ctor::Succ, vec![Pat::Con(Ctor::Zero, vec![])]),
            Arc::new(Term::Tuple(vec![
                Term::Builtin(Builtin::Row(Lang::RowMapTypes)),
                Term::Builtin(Builtin::Cons),
                Term::Op(Op::Sub, var(0), var(1), "Nat".into()),
                Term::Ty(template, vec![("a".into(), 0)]),
                Term::Lam(Arc::new(lam)),
            ])),
            Arc::new(Term::If(
                var(0),
                Arc::new(Term::Match(var(1), arms)),
                Arc::new(Term::App(
                    Arc::new(Term::Let {
                        module: module.clone(),
                        name: "Not".into(),
                    }),
                    var(2),
                )),
            )),
        );
        let written = Body {
            params: vec![
                Pat::Var,
                Pat::Con(
                    Ctor::Type {
                        module: "Prelude".into(),
                        name: "List".into(),
                    },
                    vec![Pat::Var],
                ),
            ],
            term,
            at: Some([10, 14]),
            branches: vec![[20, 30], [31, 40]],
            calls: Vec::new(),
        };
        let json = serde_json::to_string(&body(&written)).expect("a type");
        let back: Type = serde_json::from_str(&json).expect("a type");
        let decoded = read_body(&back).expect("decoded body");
        assert_eq!(decoded, written);
        assert_eq!(decoded.at, written.at);
        assert_eq!(decoded.branches, written.branches);
        // an index in a type, with a closure and a thunk in it
        let closure = Index::Apply {
            fun: Fun::Closure {
                lam: Arc::new(Lam {
                    pat: Pat::Var,
                    body: written.term.clone(),
                }),
                env: vec![Type::Index(Box::new(Index::Char('x')))].into(),
            },
            args: vec![],
        };
        let thunk = Index::Apply {
            fun: Fun::Thunk {
                term: Arc::new(Term::Var(0)),
                env: vec![Type::Symbol("k".into())].into(),
            },
            args: vec![Type::Index(Box::new(Index::Int(i128::MAX)))],
        };
        let calls = [
            Fun::Let {
                module: module.clone(),
                name: "Not".into(),
            },
            Fun::Builtin(Builtin::Row(Lang::SymbolAppend)),
            Fun::Builtin(Builtin::Row(Lang::SymbolUncons)),
        ]
        .map(|fun| Type::Index(Box::new(Index::Apply { fun, args: vec![] })));
        let ty = Type::Tuple(vec![
            Type::Index(Box::new(closure)),
            Type::Index(Box::new(thunk)),
            Type::Index(Box::new(Index::List(calls.to_vec()))),
            Type::Index(Box::new(Index::Cons(
                Box::new(Type::Symbol("a".into())),
                Box::new(Type::Var("rest".into())),
            ))),
            Type::Index(Box::new(Index::Succ(Box::new(Type::Var("n".into()))))),
        ]);
        let json = serde_json::to_string(&ty).expect("a type");
        assert_eq!(serde_json::from_str::<Type>(&json).expect("a type"), ty);
    }

    #[test]
    fn only_a_primitive_reads_back_as_a_builtin() {
        let cons = Builtin::Row(Lang::SymbolCons);
        assert_eq!(read_builtin("row:symbol_cons"), Some(cons));
        // a lang item that is no type-level primitive is a malformed body
        assert_eq!(read_builtin("row:option"), None);
        assert_eq!(read_builtin("row:no_such_item"), None);
    }
}
