//! Immutable hash maps and `EqHash` witnesses (`packages/std/src/HashMap.fl`,
//! `packages/std/src/EqHash.fl`) in the reference model.
//!
//! Each `EqHash w k` witness is represented as a pair `(eq, hash)` of closed
//! functions, and each `HashMap w k v` as `(witness, [(k, v), ...])` with at
//! most one entry per equivalence class under `eq`.

use std::rc::Rc;

use crate::syntax::{Const, Lit, Term};

use super::{cond, data, find, list, model, prelude};

fn none() -> Term {
    data(prelude("Option", "None", 0), Vec::new())
}

fn some(v: Term) -> Term {
    data(prelude("Option", "Some", 1), vec![v])
}

fn pack_map(witness: Term, entries: Vec<Term>) -> Term {
    Term::Tuple(Rc::from([witness, Term::List(Rc::from(entries))]))
}

fn unpack_map(term: &Term) -> Result<(&Term, &[Term]), String> {
    let Term::Tuple(parts) = term else {
        return Err(format!("expected HashMap, got {term:?}"));
    };
    let [witness, entries] = parts.as_ref() else {
        return Err(format!("malformed HashMap: {term:?}"));
    };
    Ok((witness, list(entries)?))
}

fn witness_eq(witness: &Term) -> Result<Term, String> {
    let Term::Tuple(parts) = witness else {
        return Err(format!("expected EqHash witness, got {witness:?}"));
    };
    let [eq, _hash] = parts.as_ref() else {
        return Err(format!("malformed EqHash witness: {witness:?}"));
    };
    Ok(eq.clone())
}

fn unpack_entry(entry: &Term) -> Result<(&Term, &Term), String> {
    let Term::Tuple(pair) = entry else {
        return Err(format!("expected (k, v) entry, got {entry:?}"));
    };
    let [k, v] = pair.as_ref() else {
        return Err(format!("malformed (k, v) entry: {entry:?}"));
    };
    Ok((k, v))
}

pub(super) fn eq_hash_with(args: &[Term], _: &mut String) -> Result<Term, String> {
    let [eq, hash, body] = args else {
        return Err(format!("expected 3 arguments to eqHashWith, got {args:?}"));
    };
    let witness = Term::Tuple(Rc::from([eq.clone(), hash.clone()]));
    Ok(Term::app(body.clone(), witness))
}

pub(super) fn eq_hash_canonical(args: &[Term], _: &mut String) -> Result<Term, String> {
    let [dict] = args else {
        return Err(format!(
            "expected Hash dictionary in eqHashCanonical, got {args:?}"
        ));
    };
    let eq_dict = Term::Field(Rc::new(dict.clone()), "$Eq".into());
    let eq = Term::Field(Rc::new(eq_dict), "eq".into());
    let hash = Term::Field(Rc::new(dict.clone()), "hash".into());
    Ok(Term::apps(model("eqHashPack"), [eq, hash]))
}

pub(super) fn eq_hash_pack(args: &[Term], _: &mut String) -> Result<Term, String> {
    let [eq, hash] = args else {
        return Err(format!("expected (eq, hash), got {args:?}"));
    };
    Ok(Term::Tuple(Rc::from([eq.clone(), hash.clone()])))
}

pub(super) fn hash_map_with(args: &[Term], _: &mut String) -> Result<Term, String> {
    let [witness] = args else {
        return Err(format!("expected witness in hashMapWith, got {args:?}"));
    };
    Ok(pack_map(witness.clone(), Vec::new()))
}

pub(super) fn hash_map_empty(args: &[Term], out: &mut String) -> Result<Term, String> {
    let witness = eq_hash_canonical(args, out)?;
    let with_fn = find(super::RT, "hashMapWith").expect("hashMapWith native");
    Ok(Term::app(Term::konst(Const::Native(with_fn)), witness))
}

pub(super) fn hash_map_size(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, entries) = unpack_map(&args[0])?;
    let len = i32::try_from(entries.len()).map_err(|e| e.to_string())?;
    Ok(Term::Lit(Lit::Int(len)))
}

pub(super) fn hash_map_to_list(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (_, entries) = unpack_map(&args[0])?;
    Ok(Term::List(Rc::from(entries)))
}

pub(super) fn hash_map_get(args: &[Term], _: &mut String) -> Result<Term, String> {
    let [key, map] = args else {
        return Err(format!("expected (key, map) in hashMapGet, got {args:?}"));
    };
    let (witness, entries) = unpack_map(map)?;
    let eq = witness_eq(witness)?;
    let mut acc = none();
    for entry in entries.iter().rev() {
        let (k, v) = unpack_entry(entry)?;
        acc = cond(
            Term::apps(eq.clone(), [k.clone(), key.clone()]),
            some(v.clone()),
            acc,
        );
    }
    Ok(acc)
}

pub(super) fn hash_map_has(args: &[Term], _: &mut String) -> Result<Term, String> {
    let [key, map] = args else {
        return Err(format!("expected (key, map) in hashMapHas, got {args:?}"));
    };
    let (witness, entries) = unpack_map(map)?;
    let eq = witness_eq(witness)?;
    let mut acc = Term::Lit(Lit::Bool(false));
    for entry in entries.iter().rev() {
        let (k, _) = unpack_entry(entry)?;
        acc = cond(
            Term::apps(eq.clone(), [k.clone(), key.clone()]),
            Term::Lit(Lit::Bool(true)),
            acc,
        );
    }
    Ok(acc)
}

pub(super) fn hash_map_insert(args: &[Term], _: &mut String) -> Result<Term, String> {
    let [key, value, map] = args else {
        return Err(format!(
            "expected (key, value, map) in hashMapInsert, got {args:?}"
        ));
    };
    let (witness, entries) = unpack_map(map)?;
    Ok(Term::apps(
        model("hashMapInsertStep"),
        [
            witness.clone(),
            key.clone(),
            value.clone(),
            Term::List(Rc::from(entries)),
            Term::List(Rc::from([])),
        ],
    ))
}

pub(super) fn hash_map_insert_step(args: &[Term], _: &mut String) -> Result<Term, String> {
    let [witness, key, value, remaining, acc] = args else {
        return Err(format!(
            "expected 5 args in hashMapInsertStep, got {args:?}"
        ));
    };
    let rem = list(remaining)?;
    let prefix = list(acc)?;
    let pair = Term::Tuple(Rc::from([key.clone(), value.clone()]));
    if let Some((head, tail)) = rem.split_first() {
        let (k, _) = unpack_entry(head)?;
        let eq = witness_eq(witness)?;
        let mut replaced = Vec::with_capacity(prefix.len() + 1 + tail.len());
        replaced.extend(prefix.iter().cloned());
        replaced.push(pair);
        replaced.extend(tail.iter().cloned());
        let mut next_acc = Vec::with_capacity(prefix.len() + 1);
        next_acc.extend(prefix.iter().cloned());
        next_acc.push(head.clone());
        Ok(cond(
            Term::apps(eq, [k.clone(), key.clone()]),
            pack_map(witness.clone(), replaced),
            Term::apps(
                model("hashMapInsertStep"),
                [
                    witness.clone(),
                    key.clone(),
                    value.clone(),
                    Term::List(Rc::from(tail)),
                    Term::List(Rc::from(next_acc)),
                ],
            ),
        ))
    } else {
        let mut out = Vec::with_capacity(prefix.len() + 1);
        out.extend(prefix.iter().cloned());
        out.push(pair);
        Ok(pack_map(witness.clone(), out))
    }
}

pub(super) fn hash_map_remove(args: &[Term], _: &mut String) -> Result<Term, String> {
    let [key, map] = args else {
        return Err(format!(
            "expected (key, map) in hashMapRemove, got {args:?}"
        ));
    };
    let (witness, entries) = unpack_map(map)?;
    Ok(Term::apps(
        model("hashMapRemoveStep"),
        [
            witness.clone(),
            key.clone(),
            Term::List(Rc::from(entries)),
            Term::List(Rc::from([])),
        ],
    ))
}

pub(super) fn hash_map_remove_step(args: &[Term], _: &mut String) -> Result<Term, String> {
    let [witness, key, remaining, acc] = args else {
        return Err(format!(
            "expected 4 args in hashMapRemoveStep, got {args:?}"
        ));
    };
    let rem = list(remaining)?;
    let prefix = list(acc)?;
    if let Some((head, tail)) = rem.split_first() {
        let (k, _) = unpack_entry(head)?;
        let eq = witness_eq(witness)?;
        let mut removed = Vec::with_capacity(prefix.len() + tail.len());
        removed.extend(prefix.iter().cloned());
        removed.extend(tail.iter().cloned());
        let mut next_acc = Vec::with_capacity(prefix.len() + 1);
        next_acc.extend(prefix.iter().cloned());
        next_acc.push(head.clone());
        Ok(cond(
            Term::apps(eq, [k.clone(), key.clone()]),
            pack_map(witness.clone(), removed),
            Term::apps(
                model("hashMapRemoveStep"),
                [
                    witness.clone(),
                    key.clone(),
                    Term::List(Rc::from(tail)),
                    Term::List(Rc::from(next_acc)),
                ],
            ),
        ))
    } else {
        Ok(pack_map(witness.clone(), prefix.to_vec()))
    }
}
