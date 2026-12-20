//! Linear-memory pattern matcher for `"flick_vm"::"prim_match"`, operating
//! strictly on Wasm linear memory via `__arena_alloc`.

#![cfg(feature = "wasm-region-emit")]

use flick_core::ir::{EnumLit, JsClass, Lit, Pat, Rep};

use super::layout::{
    BAILOUT_GUARD, OBJ_BOXED_AGG, OBJ_KIND_MASK, OBJ_LIST_SLICE, OBJ_RECORD, SMALL_FLOAT32,
    SMALL_INT8, SMALL_INT16, SMALL_UINT8, SMALL_UINT16, SMALL_UINT32, TAG_BOOL, TAG_INT, TAG_MASK,
    TAG_PTR, TAG_SMALL_NUM, TAG_UNIT, is_tagged, val_bool, val_payload32, val_ptr, val_tag,
};
use super::runtime_ops::ArenaCtx;
use crate::native::backend::ArenaHost;

#[derive(Clone)]
enum Place {
    Val(u64),
    ListTail { backing: u32, start: u32, end: u32 },
}

enum Work<'p> {
    Check(&'p Pat, Place),
    EndOr,
}

struct Choice<'p> {
    alternatives: &'p [Pat],
    next: usize,
    place: Place,
    work: usize,
    bindings: usize,
}

pub(crate) fn handle_prim_match(
    host: &mut dyn ArenaHost,
    pat_idx: i32,
    object: u64,
    flag_only: i32,
) -> u64 {
    let Some(pat) = host
        .host_data()
        .tables
        .patterns
        .get(pat_idx as usize)
        .cloned()
    else {
        return 0;
    };
    let mut ctx = ArenaCtx::new(host);
    if let Some(v) = exec_match(&mut ctx, &pat, object, flag_only != 0) {
        v
    } else {
        ctx.bail(BAILOUT_GUARD);
        0
    }
}

fn exec_match(ctx: &mut ArenaCtx<'_>, pat: &Pat, root: u64, flag_only: bool) -> Option<u64> {
    let bindings = select(ctx, root, pat)?;
    if flag_only {
        return Some(u64::from(bindings.is_some()));
    }
    let match_tag = ctx.tables().tag_ids.get("$match").copied()? as u32;
    let Some(mut bindings) = bindings else {
        if !ctx.charge_fuel(1) {
            return None;
        }
        return ctx.alloc_tagged(match_tag, 1, &[val_bool(false)], false);
    };
    for i in 1..bindings.len() {
        let mut j = i;
        while j > 0 && bindings[j - 1].0 > bindings[j].0 {
            bindings.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut fields = Vec::with_capacity(1 + bindings.len());
    fields.push(val_bool(true));
    for (_, place) in bindings {
        if !ctx.charge_fuel(1) {
            return None;
        }
        fields.push(materialize(ctx, &place)?);
    }
    ctx.alloc_tagged(match_tag, fields.len() as u32, &fields, false)
}

#[expect(
    clippy::option_option,
    reason = "outer Option indicates guard bailout; inner Option indicates match failure"
)]
fn select<'p>(
    ctx: &mut ArenaCtx<'_>,
    root: u64,
    pattern: &'p Pat,
) -> Option<Option<Vec<(&'p str, Place)>>> {
    let mut work = vec![Work::Check(pattern, Place::Val(root))];
    let mut choices: Vec<Choice<'p>> = Vec::new();
    let mut bindings: Vec<(&'p str, Place)> = Vec::new();
    while let Some(next) = work.pop() {
        if !ctx.charge_fuel(1) {
            return None;
        }
        let matched = match next {
            Work::EndOr => {
                choices.pop()?;
                true
            }
            Work::Check(Pat::Wild, _) => true,
            Work::Check(Pat::Bind(name), place) => {
                bindings.push((name.as_str(), place));
                true
            }
            Work::Check(Pat::Or(alts), place) => {
                if alts.is_empty() {
                    false
                } else {
                    choices.push(Choice {
                        alternatives: alts,
                        next: 1,
                        place: place.clone(),
                        work: work.len(),
                        bindings: bindings.len(),
                    });
                    work.push(Work::EndOr);
                    work.push(Work::Check(&alts[0], place));
                    true
                }
            }
            Work::Check(Pat::As(inner, name), place) => {
                bindings.push((name.as_str(), place.clone()));
                work.push(Work::Check(inner, place));
                true
            }
            Work::Check(pat, place) => check(ctx, pat, &place, &mut work)?,
        };
        if !matched && !retry(ctx, &mut choices, &mut work, &mut bindings)? {
            return Some(None);
        }
    }
    Some(Some(bindings))
}

fn retry<'p>(
    ctx: &mut ArenaCtx<'_>,
    choices: &mut Vec<Choice<'p>>,
    work: &mut Vec<Work<'p>>,
    bindings: &mut Vec<(&'p str, Place)>,
) -> Option<bool> {
    while let Some(choice) = choices.last_mut() {
        if !ctx.charge_fuel(1) {
            return None;
        }
        work.truncate(choice.work);
        bindings.truncate(choice.bindings);
        if let Some(pat) = choice.alternatives.get(choice.next) {
            choice.next += 1;
            work.push(Work::EndOr);
            work.push(Work::Check(pat, choice.place.clone()));
            return Some(true);
        }
        choices.pop();
    }
    Some(false)
}

#[expect(clippy::too_many_lines, reason = "exhaustive pattern matcher dispatch")]
fn check<'p>(
    ctx: &mut ArenaCtx<'_>,
    pat: &'p Pat,
    place: &Place,
    work: &mut Vec<Work<'p>>,
) -> Option<bool> {
    match pat {
        Pat::Lit(lit) => {
            let Place::Val(v) = *place else {
                return None;
            };
            literal_matches(ctx, v, lit)
        }
        Pat::Tuple(items) if items.is_empty() => {
            let Place::Val(v) = *place else {
                return None;
            };
            if is_tagged(v) && val_tag(v) == TAG_UNIT {
                Some(true)
            } else {
                None
            }
        }
        Pat::Tuple(items) => {
            let Place::Val(v) = *place else {
                return None;
            };
            let (tid, _, fields) = ctx.unpack_tagged_view(v)?;
            if ctx.tag_name(tid)? != "$tuple" || items.len() != fields.len() {
                return None;
            }
            for (p, &fv) in items.iter().zip(&fields).rev() {
                work.push(Work::Check(p, Place::Val(fv)));
            }
            Some(true)
        }
        Pat::List(items, rest) => {
            let (backing, start, end) = match *place {
                Place::ListTail {
                    backing,
                    start,
                    end,
                } => (backing, start, end),
                Place::Val(v) => {
                    let (b, off, len) = ctx.list_view(v)?;
                    (b, off, off + len)
                }
            };
            let length = (end - start) as usize;
            if length < items.len() || (rest.is_none() && length != items.len()) {
                return Some(false);
            }
            if let Some(rest_pat) = rest.as_deref() {
                work.push(Work::Check(
                    rest_pat,
                    Place::ListTail {
                        backing,
                        start: start + items.len() as u32,
                        end,
                    },
                ));
            }
            for (i, p) in items.iter().enumerate().rev() {
                let elem = ctx.read_u64(backing + 16 + (start + i as u32) * 8)?;
                work.push(Work::Check(p, Place::Val(elem)));
            }
            Some(true)
        }
        Pat::Record(fields_pat) => {
            let Place::Val(v) = *place else {
                return None;
            };
            if !is_tagged(v) || val_tag(v) != TAG_PTR {
                return None;
            }
            let ptr = val_payload32(v);
            if (ctx.read_u32(ptr)? & OBJ_KIND_MASK) != OBJ_RECORD {
                return None;
            }
            let count = ctx.read_u32(ptr + 4)?;
            for (name, p) in fields_pat.iter().rev() {
                let mut found = None;
                for i in 0..count {
                    let fid = ctx.read_u32(ptr + 8 + i * 16)?;
                    if ctx.record_field_name(fid)? == name {
                        found = Some(ctx.read_u64(ptr + 8 + i * 16 + 8)?);
                        break;
                    }
                }
                work.push(Work::Check(p, Place::Val(found?)));
            }
            Some(true)
        }
        Pat::Con(con, items) => {
            let Place::Val(v) = *place else {
                return None;
            };
            match &con.rep {
                Rep::Literal(EnumLit::Int(n)) if items.is_empty() => {
                    return literal_matches(ctx, v, &Lit::Int(*n));
                }
                Rep::Literal(EnumLit::String(s)) if items.is_empty() => {
                    return literal_matches(ctx, v, &Lit::String(s.clone()));
                }
                Rep::Unboxed if con.arity == 1 && con.dicts == 0 && items.len() == 1 => {
                    work.push(Work::Check(&items[0], Place::Val(v)));
                    return Some(true);
                }
                Rep::Typeof(class) if con.arity == 1 && con.dicts == 0 && items.len() == 1 => {
                    let ok = match_js_class(ctx, v, *class)?;
                    if !ok {
                        return Some(false);
                    }
                    work.push(Work::Check(&items[0], Place::Val(v)));
                    return Some(true);
                }
                _ => {}
            }
            let (tid, ord, fields) = ctx.unpack_tagged_view(v)?;
            let expected_tag = format!("{}.{}.{}", con.module, con.ty, con.name);
            if ctx.tag_name(tid)? != expected_tag {
                return Some(false);
            }
            if items.len() != fields.len()
                || ord as usize != con.arity
                || (fields.len() - ord as usize) != con.dicts
            {
                return None;
            }
            for (p, &fv) in items.iter().zip(&fields).rev() {
                work.push(Work::Check(p, Place::Val(fv)));
            }
            Some(true)
        }
        Pat::Wild | Pat::Bind(_) | Pat::Or(_) | Pat::As(..) => unreachable!(),
    }
}

#[expect(
    clippy::unnecessary_wraps,
    reason = "uniform Option<bool> signature with other check helpers"
)]
fn match_js_class(ctx: &ArenaCtx<'_>, v: u64, class: JsClass) -> Option<bool> {
    if ctx.read_f64(v).is_some() {
        return Some(matches!(class, JsClass::Number));
    }
    if !is_tagged(v) {
        return Some(false);
    }
    Some(match class {
        JsClass::Number => {
            val_tag(v) == TAG_INT
                || (val_tag(v) == TAG_SMALL_NUM
                    && matches!(
                        ((v >> 32) & 0xF) as u32,
                        SMALL_INT8
                            | SMALL_INT16
                            | SMALL_UINT8
                            | SMALL_UINT16
                            | SMALL_UINT32
                            | SMALL_FLOAT32
                    ))
        }
        JsClass::String => ctx.read_utf16(v).is_some(),
        JsClass::Boolean => val_tag(v) == TAG_BOOL,
        JsClass::Bigint => false,
        JsClass::Array => {
            ctx.list_view(v).is_some()
                || ctx
                    .unpack_tagged_view(v)
                    .and_then(|(tid, _, _)| ctx.tag_name(tid).map(|n| n == "$tuple"))
                    .unwrap_or(false)
        }
    })
}

#[expect(
    clippy::float_cmp,
    reason = "literal Float matching uses numeric equality"
)]
fn literal_matches(ctx: &mut ArenaCtx<'_>, v: u64, lit: &Lit) -> Option<bool> {
    match lit {
        Lit::Unit => (is_tagged(v) && val_tag(v) == TAG_UNIT).then_some(true),
        Lit::Bool(b) => {
            (is_tagged(v) && val_tag(v) == TAG_BOOL).then_some((val_payload32(v) != 0) == *b)
        }
        Lit::Int(n) => {
            (is_tagged(v) && val_tag(v) == TAG_INT).then_some((val_payload32(v) as i32) == *n)
        }
        Lit::Float(n) => ctx.read_f64(v).map(|r| *n == r),
        Lit::Float32(n) => (is_tagged(v)
            && val_tag(v) == TAG_SMALL_NUM
            && ((v >> 32) & 0xF) as u32 == SMALL_FLOAT32)
            .then_some(f32::from_bits(val_payload32(v)) == *n),
        Lit::String(s) => {
            let units = ctx.read_utf16(v)?;
            let l_units: Vec<u16> = s.encode_utf16().collect();
            if !ctx.charge_fuel((l_units.len() + units.len()) as u64) {
                return None;
            }
            Some(l_units == units)
        }
        _ => None,
    }
}

fn materialize(ctx: &mut ArenaCtx<'_>, place: &Place) -> Option<u64> {
    match *place {
        Place::Val(v) => Some(v),
        Place::ListTail {
            backing,
            start,
            end,
        } => {
            let len = end - start;
            if len == 0 {
                let list_tag = ctx.tables().tag_ids.get("$list").copied()? as u32;
                return ctx.alloc_tagged(list_tag, 0, &[], false);
            }
            let ptr = ctx.alloc_bytes(16)?;
            ctx.write_u32(ptr, OBJ_LIST_SLICE);
            ctx.write_u32(ptr + 4, len);
            ctx.write_u32(ptr + 8, backing);
            ctx.write_u32(ptr + 12, start);
            let _ = (OBJ_BOXED_AGG, TAG_MASK);
            Some(val_ptr(ptr))
        }
    }
}
