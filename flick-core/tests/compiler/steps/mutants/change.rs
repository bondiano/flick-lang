//! How a candidate differs from the code that it is made of.

use std::mem;

use flick_ir::{Arith, BinOp, Expr, ExprKind, Lift, Lit, Num, Pat, Stage, Stmt, TypeRef};

use super::{ALL, BUILT};

/// Xorshift: the same candidates in every run.
pub struct Random(pub u64);

impl Random {
    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 >> 20).expect("44 bits") % n.max(1)
    }

    pub fn of<'a, T>(&mut self, all: &'a [T]) -> &'a T {
        &all[self.below(all.len())]
    }
}

/// What the changes are made of: parts of the functions of the module.
pub struct Parts {
    exprs: Vec<Expr>,
    pats: Vec<Pat>,
    types: Vec<TypeRef>,
    lits: Vec<Lit>,
}

impl Parts {
    pub fn new() -> Self {
        let mut parts = Self {
            exprs: Vec::new(),
            pats: Vec::new(),
            types: Vec::new(),
            lits: vec![
                Lit::Int(0),
                Lit::Int(1),
                Lit::Int(-1),
                Lit::Float(f64::NAN),
                Lit::Float(-0.0),
                Lit::Float(3.5),
                Lit::Float(f64::INFINITY),
                Lit::Float32(3.5),
                Lit::Int64(9),
                Lit::UInt8(5),
                Lit::BigInt("010".into()),
                Lit::BigInt("0x1e".into()),
                Lit::BigInt("30".into()),
                Lit::String("few".into()),
                Lit::String("\u{2028}\"\\".into()),
                Lit::Bool(true),
                Lit::Bool(false),
                Lit::Unit,
            ],
        };
        for (function, ..) in ALL {
            BUILT.body(function).walk_preorder(&mut |e| {
                parts.exprs.push(e.clone());
                parts.types.extend(e.ty.clone());
                if let ExprKind::Match(_, arms) = &e.kind {
                    parts.pats.extend(arms.iter().map(|arm| arm.pat.clone()));
                }
            });
        }
        parts
    }
}

const NUMS: [Num; 6] = [
    Num::Int,
    Num::Int64,
    Num::UInt8,
    Num::Float,
    Num::Float32,
    Num::BigInt,
];

fn operator(random: &mut Random) -> BinOp {
    let num = *random.of(&NUMS);
    *random.of(&[
        BinOp::Arith(Arith::Add, num),
        BinOp::Arith(Arith::Sub, num),
        BinOp::Arith(Arith::Mul, num),
        BinOp::Arith(Arith::Div, num),
        BinOp::Arith(Arith::Rem, num),
        BinOp::Arith(Arith::Pow, num),
        BinOp::Eq,
        BinOp::NotEq,
        BinOp::Same,
        BinOp::NotSame,
        BinOp::Lt,
        BinOp::Le,
        BinOp::Gt,
        BinOp::Ge,
        BinOp::And,
        BinOp::Or,
        BinOp::Concat,
        BinOp::ListConcat,
    ])
}

/// Changes the node `e` in one of many ways.
pub fn change(e: &mut Expr, random: &mut Random, parts: &Parts) {
    let like = parts.exprs.iter().filter(|other| other.ty == e.ty);
    let like: Vec<&Expr> = like.collect();
    let whole = e.clone();
    let boxed = || Box::new(whole.clone());
    match random.below(20) {
        0..=3 if !like.is_empty() => *e = (*random.of(&like)).clone(),
        4 => *e = random.of(&parts.exprs).clone(),
        5 => e.ty = (random.below(2) == 0).then(|| random.of(&parts.types).clone()),
        6 => e.kind = ExprKind::Lit(random.of(&parts.lits).clone()),
        7 => {
            e.kind = match random.below(5) {
                0 => ExprKind::Not(boxed()),
                1 => ExprKind::Neg(*random.of(&NUMS), boxed()),
                2 => ExprKind::Ignore(boxed()),
                3 => ExprKind::Unwrap(boxed()),
                _ => ExprKind::Lift(
                    boxed(),
                    Lift::Stage {
                        param: None,
                        from: Stage::Pure,
                        to: *random.of(&[Stage::Pure, Stage::Sync, Stage::Runtime]),
                        result: None,
                    },
                ),
            }
        }
        8 => {
            let other = Box::new(random.of(&parts.exprs).clone());
            e.kind = match random.below(3) {
                0 => ExprKind::WithOwnerEvidence(other, boxed()),
                1 => ExprKind::Block(vec![Stmt::Expr(*other)], boxed()),
                _ => ExprKind::If(
                    Box::new(random.of(&parts.exprs).clone()),
                    boxed(),
                    if random.below(2) == 0 { boxed() } else { other },
                ),
            }
        }
        9 => {
            let pat =
                Pat::Bind((*random.of(&["bytes", "fresh", "light_x24_1", "on", "await"])).into());
            e.kind = ExprKind::Block(
                vec![Stmt::Let {
                    pat,
                    binder_types: Vec::new(),
                    value: random.of(&parts.exprs).clone(),
                }],
                boxed(),
            );
        }
        _ => inside(e, random, parts),
    }
}

/// Changes what `e` holds besides its parts.
fn inside(e: &mut Expr, random: &mut Random, parts: &Parts) {
    let choice = random.below(6);
    match &mut e.kind {
        ExprKind::Lit(lit) => match lit {
            Lit::Int(n) => *n = n.wrapping_add(1),
            Lit::String(text) => text.push('!'),
            Lit::Bool(holds) => *holds = !*holds,
            Lit::Float(x) => *x = -*x,
            other => *other = random.of(&parts.lits).clone(),
        },
        ExprKind::Binary(op, left, right) => match choice {
            0 | 1 => mem::swap(left, right),
            _ => *op = operator(random),
        },
        ExprKind::If(test, yes, no) => match choice {
            0..=2 => mem::swap(yes, no),
            3 => **test = Expr::new(ExprKind::Not(test.clone()), test.span),
            _ => *no = yes.clone(),
        },
        ExprKind::Match(_, arms) => {
            let (i, j) = (random.below(arms.len()), random.below(arms.len()));
            match choice {
                0 => arms.swap(i, j),
                1 if arms.len() > 1 => drop(arms.remove(i)),
                2 => arms.insert(i, arms[j].clone()),
                3 => arms[i].pat = random.of(&parts.pats).clone(),
                4 => arms[i].pat = Pat::Or(vec![arms[i].pat.clone(), arms[j].pat.clone()]),
                _ => arms[i].pat = Pat::Lit(random.of(&parts.lits).clone()),
            }
        }
        ExprKind::Con(con) => {
            let others = parts.exprs.iter().filter_map(|e| match &e.kind {
                ExprKind::Con(other) => Some(other),
                _ => None,
            });
            let others: Vec<_> = others.collect();
            let other = *random.of(&others);
            match choice {
                0 | 1 => *con = other.clone(),
                2 => con.name.clone_from(&other.name),
                3 => con.rep = other.rep.clone(),
                4 => con.arity += 1,
                _ => con.type_args = vec![random.of(&parts.types).clone()],
            }
        }
        ExprKind::App {
            arg,
            arg_first,
            stage,
            ..
        } => match choice {
            0 => *arg_first = !*arg_first,
            1 => *stage = *random.of(&[Stage::Sync, Stage::Runtime]),
            _ => **arg = random.of(&parts.exprs).clone(),
        },
        ExprKind::Tuple(items) | ExprKind::List(items) if !items.is_empty() => {
            let (i, j) = (random.below(items.len()), random.below(items.len()));
            match choice {
                0..=2 => items.swap(i, j),
                3 => drop(items.remove(i)),
                _ => items.insert(i, items[j].clone()),
            }
        }
        ExprKind::Record(fields) | ExprKind::Update(_, fields) if !fields.is_empty() => {
            let (i, j) = (random.below(fields.len()), random.below(fields.len()));
            match choice {
                0..=2 => fields.swap(i, j),
                3 => drop(fields.remove(i)),
                4 => fields.insert(i, fields[j].clone()),
                _ => fields[i].0 = (*random.of(&["kept", "open", "bytes", "__proto__"])).into(),
            }
        }
        ExprKind::Field(_, field) => {
            let label = *random.of(&["kept", "open", "bytes", "phase", "_tag", "length"]);
            *field = label.to_owned().into();
        }
        ExprKind::Global {
            name, type_args, ..
        } => match choice {
            0 => type_args.push(random.of(&parts.types).clone()),
            _ => *name = random.of(&ALL).0.into(),
        },
        ExprKind::Local(name) => {
            *name = (*random.of(&["bytes", "state", "light", "on", "low", "high", "base"])).into();
        }
        ExprKind::Block(stmts, _) if !stmts.is_empty() => {
            let (i, j) = (random.below(stmts.len()), random.below(stmts.len()));
            match choice {
                0..=2 => stmts.swap(i, j),
                3 => drop(stmts.remove(i)),
                _ => stmts.insert(i, stmts[j].clone()),
            }
        }
        ExprKind::Lambda { params, .. } if !params.is_empty() => match choice {
            0 => params.push(params[0].clone()),
            1 => drop(params.remove(0)),
            _ => params[0].pat = Pat::Wild,
        },
        _ => e.ty = Some(random.of(&parts.types).clone()),
    }
}
