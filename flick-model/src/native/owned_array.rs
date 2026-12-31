//! Reference-model natives for `OwnedArray` disjoint ranges and slices (`#1305`).
//!
//! Representation: 4-tuple `(backing_loc, arr_loc, start: Int, end: Int)` where
//! `backing_loc` and `arr_loc` are the same `Term::Loc` allocated by
//! `Const::LocalArray(ArrayOp::Make / FromList)`.

use std::rc::Rc;

use crate::syntax::{ArrayOp, Const, Lit, Path, Term};

fn tuple2(a: Term, b: Term) -> Term {
    Term::Tuple(Rc::from([a, b]))
}

fn tuple3(a: Term, b: Term, c: Term) -> Term {
    Term::Tuple(Rc::from([a, b, c]))
}

fn tuple4(a: Term, b: Term, c: Term, d: Term) -> Term {
    Term::Tuple(Rc::from([a, b, c, d]))
}

fn array_const(op: ArrayOp) -> Term {
    Term::konst(Const::LocalArray(Path::new("OwnedArray", "primitive"), op))
}

fn unpack(term: &Term) -> Result<(usize, Term, i32, i32), String> {
    match term {
        Term::Tuple(items) if items.len() == 4 => {
            let Term::Loc(tok) = items[0] else {
                return Err(format!(
                    "expected OwnedArray backing loc, got {:?}",
                    items[0]
                ));
            };
            let Term::Lit(Lit::Int(start)) = items[2] else {
                return Err(format!("expected OwnedArray start int, got {:?}", items[2]));
            };
            let Term::Lit(Lit::Int(end)) = items[3] else {
                return Err(format!("expected OwnedArray end int, got {:?}", items[3]));
            };
            Ok((tok, items[1].clone(), start, end))
        }
        other => Err(format!("expected OwnedArray handle tuple, got {other:?}")),
    }
}

pub(super) fn make(args: &[Term], _: &mut String) -> Result<Term, String> {
    let n = args[0].clone();
    let alloc = Term::apps(array_const(ArrayOp::Make), [n.clone(), args[1].clone()]);
    Ok(Term::Let(
        "$arr".into(),
        None,
        Rc::new(alloc),
        Rc::new(tuple4(
            Term::Var("$arr".into()),
            Term::Var("$arr".into()),
            Term::Lit(Lit::Int(0)),
            n,
        )),
    ))
}

pub(super) fn from_list(args: &[Term], _: &mut String) -> Result<Term, String> {
    let alloc = Term::app(array_const(ArrayOp::FromList), args[0].clone());
    let len = Term::app(array_const(ArrayOp::Length), Term::Var("$arr".into()));
    Ok(Term::Let(
        "$arr".into(),
        None,
        Rc::new(alloc),
        Rc::new(Term::Let(
            "$len".into(),
            None,
            Rc::new(len),
            Rc::new(tuple4(
                Term::Var("$arr".into()),
                Term::Var("$arr".into()),
                Term::Lit(Lit::Int(0)),
                Term::Var("$len".into()),
            )),
        )),
    ))
}

pub(super) fn length(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, _, start, end) = unpack(&args[0])?;
    Ok(tuple2(Term::Lit(Lit::Int(end - start)), args[0].clone()))
}

pub(super) fn range(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, _, start, end) = unpack(&args[0])?;
    Ok(tuple2(
        tuple2(Term::Lit(Lit::Int(start)), Term::Lit(Lit::Int(end))),
        args[0].clone(),
    ))
}

pub(super) fn backing_id(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (tok, _, _, _) = unpack(&args[0])?;
    Ok(tuple2(Term::Loc(tok), args[0].clone()))
}

pub(super) fn same_backing(args: &[Term], _: &mut String) -> Result<Term, String> {
    match (&args[0], &args[1]) {
        (Term::Loc(a), Term::Loc(b)) => Ok(Term::bool(a == b)),
        _ => Err(format!("expected two BackingId locs, got {args:?}")),
    }
}

pub(super) fn get(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, arr, start, _) = unpack(&args[0])?;
    let Term::Lit(Lit::Int(idx)) = args[1] else {
        return Err(format!("expected Int index, got {:?}", args[1]));
    };
    let load = Term::apps(
        array_const(ArrayOp::Load),
        [arr, Term::Lit(Lit::Int(start + idx))],
    );
    Ok(Term::Let(
        "$v".into(),
        None,
        Rc::new(load),
        Rc::new(tuple2(Term::Var("$v".into()), args[0].clone())),
    ))
}

pub(super) fn set(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, arr, start, _) = unpack(&args[0])?;
    let Term::Lit(Lit::Int(idx)) = args[1] else {
        return Err(format!("expected Int index, got {:?}", args[1]));
    };
    let store = Term::apps(
        array_const(ArrayOp::Store),
        [arr, Term::Lit(Lit::Int(start + idx)), args[2].clone()],
    );
    Ok(Term::Let(
        "_".into(),
        None,
        Rc::new(store),
        Rc::new(args[0].clone()),
    ))
}

pub(super) fn swap(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, arr, start, _) = unpack(&args[0])?;
    let Term::Lit(Lit::Int(idx)) = args[1] else {
        return Err(format!("expected Int index, got {:?}", args[1]));
    };
    let abs = Term::Lit(Lit::Int(start + idx));
    let load = Term::apps(array_const(ArrayOp::Load), [arr.clone(), abs.clone()]);
    let store = Term::apps(array_const(ArrayOp::Store), [arr, abs, args[2].clone()]);
    Ok(Term::Let(
        "$old".into(),
        None,
        Rc::new(load),
        Rc::new(Term::Let(
            "_".into(),
            None,
            Rc::new(store),
            Rc::new(tuple2(Term::Var("$old".into()), args[0].clone())),
        )),
    ))
}

pub(super) fn split_at(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (tok, arr, start, end) = unpack(&args[0])?;
    let Term::Lit(Lit::Int(mid)) = args[1] else {
        return Err(format!("expected Int split offset, got {:?}", args[1]));
    };
    let cut = start + mid;
    let left = tuple4(
        Term::Loc(tok),
        arr.clone(),
        Term::Lit(Lit::Int(start)),
        Term::Lit(Lit::Int(cut)),
    );
    let right = tuple4(
        Term::Loc(tok),
        arr,
        Term::Lit(Lit::Int(cut)),
        Term::Lit(Lit::Int(end)),
    );
    Ok(tuple2(left, right))
}

pub(super) fn join(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (l_tok, l_arr, l_start, l_end) = unpack(&args[0])?;
    let (r_tok, _, r_start, r_end) = unpack(&args[1])?;
    if l_tok != r_tok {
        return Ok(tuple3(
            Term::Lit(Lit::Int(1)),
            args[0].clone(),
            args[1].clone(),
        ));
    }
    if l_end == r_start {
        let joined = tuple4(
            Term::Loc(l_tok),
            l_arr,
            Term::Lit(Lit::Int(l_start)),
            Term::Lit(Lit::Int(r_end)),
        );
        return Ok(tuple3(Term::Lit(Lit::Int(0)), joined, args[1].clone()));
    }
    let code = if r_end == l_start {
        2
    } else if l_start < r_end && r_start < l_end {
        3
    } else {
        4
    };
    Ok(tuple3(
        Term::Lit(Lit::Int(code)),
        args[0].clone(),
        args[1].clone(),
    ))
}

pub(super) fn into_list(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, arr, start, end) = unpack(&args[0])?;
    let full = Term::app(array_const(ArrayOp::ToList), arr);
    let slice_native = super::find("flick:rt", "listSlice")
        .ok_or_else(|| "missing flick:rt listSlice native".to_owned())?;
    let sliced = Term::apps(
        Term::konst(Const::Native(slice_native)),
        [
            Term::Lit(Lit::Int(start)),
            Term::Lit(Lit::Int(end)),
            Term::Var("$full".into()),
        ],
    );
    Ok(Term::Let(
        "$full".into(),
        None,
        Rc::new(full),
        Rc::new(sliced),
    ))
}

pub(super) fn storage_length(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, arr, _, _) = unpack(&args[0])?;
    let slots = Term::app(array_const(ArrayOp::Length), arr);
    Ok(Term::Let(
        "$slots".into(),
        None,
        Rc::new(slots),
        Rc::new(tuple2(Term::Var("$slots".into()), args[0].clone())),
    ))
}

pub(super) fn as_slice(args: &[Term], _: &mut String) -> Result<Term, String> {
    Ok(tuple2(args[0].clone(), args[0].clone()))
}

pub(super) fn slice_length(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, _, start, end) = unpack(&args[0])?;
    Ok(Term::Lit(Lit::Int(end - start)))
}

pub(super) fn slice_offset(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, _, start, _) = unpack(&args[0])?;
    Ok(Term::Lit(Lit::Int(start)))
}

pub(super) fn slice_backing_id(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (tok, _, _, _) = unpack(&args[0])?;
    Ok(Term::Loc(tok))
}

pub(super) fn slice_get(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, arr, start, _) = unpack(&args[0])?;
    let Term::Lit(Lit::Int(idx)) = args[1] else {
        return Err(format!("expected Int index, got {:?}", args[1]));
    };
    Ok(Term::apps(
        array_const(ArrayOp::Load),
        [arr, Term::Lit(Lit::Int(start + idx))],
    ))
}

pub(super) fn slice_set(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, arr, start, _) = unpack(&args[0])?;
    let Term::Lit(Lit::Int(idx)) = args[1] else {
        return Err(format!("expected Int index, got {:?}", args[1]));
    };
    Ok(Term::apps(
        array_const(ArrayOp::Store),
        [arr, Term::Lit(Lit::Int(start + idx)), args[2].clone()],
    ))
}

pub(super) fn slice_swap(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, arr, start, _) = unpack(&args[0])?;
    let Term::Lit(Lit::Int(idx)) = args[1] else {
        return Err(format!("expected Int index, got {:?}", args[1]));
    };
    let abs = Term::Lit(Lit::Int(start + idx));
    let load = Term::apps(array_const(ArrayOp::Load), [arr.clone(), abs.clone()]);
    let store = Term::apps(array_const(ArrayOp::Store), [arr, abs, args[2].clone()]);
    Ok(Term::Let(
        "$old".into(),
        None,
        Rc::new(load),
        Rc::new(Term::Let(
            "_".into(),
            None,
            Rc::new(store),
            Rc::new(Term::Var("$old".into())),
        )),
    ))
}
