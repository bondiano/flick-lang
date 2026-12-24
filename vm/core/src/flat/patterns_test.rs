//! Whether a pattern matches, without what it binds. Unlike the matcher that
//! collects bindings, it keeps no lists, so it takes no memory. It spends the
//! same fuel.

use super::heap::FlatHeap;
use super::interners::{TAG_LIST, TAG_TUPLE};
use super::layout::{OBJ_TAGGED, word0_kind};
use super::patterns::{
    CompiledConRep, CompiledFlatPat, read_slot, tagged_fields_info, tagged_value,
};
use super::patterns_checks::{
    class_matches, con_matches, field_index, layout, literal_matches, record_shape,
};
use super::val::FlatVal;
use crate::heap::{Error, charge_fuel_u64 as charge, tagged_boundary};

#[derive(Clone, Copy)]
pub(super) enum Subject {
    Value(FlatVal),
    /// The rest of a list, from `start` to `end` of its object.
    Tail {
        ptr: u32,
        start: usize,
        end: usize,
    },
}

pub(super) fn holds(
    flat: &FlatHeap,
    subject: Subject,
    pattern: &CompiledFlatPat,
    fuel: &mut u64,
) -> Result<bool, Error> {
    charge(fuel, 1)?;
    match pattern {
        CompiledFlatPat::Wild | CompiledFlatPat::Bind(_) => return Ok(true),
        CompiledFlatPat::As(inner, _) => return holds(flat, subject, inner, fuel),
        CompiledFlatPat::Or(alternatives) => {
            for alternative in alternatives {
                let found = holds(flat, subject, alternative, fuel)?;
                charge(fuel, 1)?;
                if found {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        CompiledFlatPat::List(items, rest) => {
            return list(flat, subject, items, rest.as_deref(), fuel);
        }
        _ => {}
    }
    let Subject::Value(val) = subject else {
        return Err(Error::PatternKind("non-list value"));
    };
    match pattern {
        CompiledFlatPat::Lit(lit) => literal_matches(flat, val, lit, fuel),
        CompiledFlatPat::Tuple(items) if items.is_empty() => {
            if val.is_unit() {
                Ok(true)
            } else {
                Err(Error::PatternKind("Unit"))
            }
        }
        CompiledFlatPat::Tuple(items) => {
            let (ptr, tag, _, len) = tagged_value(flat, val, "tuple")?;
            if tag != TAG_TUPLE {
                return Err(Error::PatternKind("tuple"));
            }
            layout(items.len(), len)?;
            children(flat, ptr, 0, items, fuel)
        }
        CompiledFlatPat::Record(fields) => {
            let (ptr, shape) = record_shape(flat, val)?;
            // every name is looked up, and paid for, before any value
            for (field, _) in fields.iter().rev() {
                field_index(shape, *field, fuel)?;
            }
            for (field, pattern) in fields {
                let index = field_index(shape, *field, &mut { u64::MAX })?;
                let value = Subject::Value(read_slot(flat, ptr, flat.word0(ptr), index)?);
                if !holds(flat, value, pattern, fuel)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        CompiledFlatPat::Con(con, items) => match &con.rep {
            CompiledConRep::Literal(lit) => {
                layout(items.len(), 0)?;
                literal_matches(flat, val, lit, fuel)
            }
            CompiledConRep::Unboxed => {
                layout(items.len(), 1)?;
                holds(flat, subject, &items[0], fuel)
            }
            CompiledConRep::Typeof(class) => {
                layout(items.len(), 1)?;
                Ok(class_matches(flat, val, *class) && holds(flat, subject, &items[0], fuel)?)
            }
            CompiledConRep::Tagged => {
                let (ptr, tag, ord, len) = tagged_value(flat, val, "constructor")?;
                Ok(con_matches(con, items.len(), (tag, ord, len), fuel)?
                    && children(flat, ptr, 0, items, fuel)?)
            }
        },
        CompiledFlatPat::Wild
        | CompiledFlatPat::Bind(_)
        | CompiledFlatPat::As(..)
        | CompiledFlatPat::Or(_)
        | CompiledFlatPat::List(..) => unreachable!("handled above"),
    }
}

fn children(
    flat: &FlatHeap,
    ptr: Option<u32>,
    start: usize,
    patterns: &[CompiledFlatPat],
    fuel: &mut u64,
) -> Result<bool, Error> {
    charge(fuel, patterns.len())?;
    let Some(ptr) = ptr else {
        return Ok(true);
    };
    for (index, pattern) in patterns.iter().enumerate() {
        let value = read_slot(flat, ptr, flat.word0(ptr), start + index)?;
        if !holds(flat, Subject::Value(value), pattern, fuel)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn list(
    flat: &FlatHeap,
    subject: Subject,
    items: &[CompiledFlatPat],
    rest: Option<&CompiledFlatPat>,
    fuel: &mut u64,
) -> Result<bool, Error> {
    let (ptr, start, end) = match subject {
        Subject::Value(val) => {
            let (id, offset, len) = flat.list_view(val)?;
            (id.word_idx, offset, offset + len)
        }
        Subject::Tail { ptr, start, end } => {
            if word0_kind(flat.word0(ptr)) != OBJ_TAGGED {
                return Err(Error::PatternKind("list"));
            }
            let (tag, ord, len) = tagged_fields_info(flat, ptr)?;
            tagged_boundary(tag.as_str(), ord, len)?;
            if tag != TAG_LIST || end > len {
                return Err(Error::PatternKind("list"));
            }
            (ptr, start, end)
        }
    };
    let length = end - start;
    if length < items.len() || rest.is_none() && length != items.len() {
        return Ok(false);
    }
    if rest.is_some() {
        charge(fuel, 1)?;
    }
    if !children(flat, Some(ptr), start, items, fuel)? {
        return Ok(false);
    }
    let start = start + items.len();
    rest.map_or(Ok(true), |rest| {
        holds(flat, Subject::Tail { ptr, start, end }, rest, fuel)
    })
}

#[cfg(test)]
mod tests {
    use crate::flat::interners::{intern_field, intern_shape, intern_tag};
    use crate::flat::patterns::{CompiledFlatCon, CompiledFlatLit, select, test_compiled};

    use super::*;

    fn int(value: i32) -> CompiledFlatPat {
        CompiledFlatPat::Lit(CompiledFlatLit::Int(value))
    }

    fn con(tag: &str, items: Vec<CompiledFlatPat>) -> CompiledFlatPat {
        let con = CompiledFlatCon {
            tag: intern_tag(tag),
            tag_cost: tag.len(),
            arity: items.len(),
            dicts: 0,
            rep: CompiledConRep::Tagged,
        };
        CompiledFlatPat::Con(con, items)
    }

    #[test]
    fn agrees_with_the_matcher_that_collects_bindings() {
        use CompiledFlatPat::{As, Bind, List, Or, Record, Tuple, Wild};

        let mut flat = FlatHeap::new();
        let ints = [1, 2, 3].map(FlatVal::from_int);
        let (some, none, line) = ("Some", "None", "Line");
        let one = flat.construct_tagged(intern_tag(line), 1, &ints[..1]);
        let inner = flat.construct_tagged(intern_tag(line), 1, &ints[2..]);
        let whole = flat.construct_tagged(intern_tag(some), 1, &[inner]);
        let empty = flat.construct_tagged(intern_tag(none), 0, &[]);
        let list = flat.construct_tagged(TAG_LIST, 3, &ints);
        let tuple = flat.construct_tagged(TAG_TUPLE, 2, &ints[..2]);
        let packed = flat.alloc_aggregate(TAG_TUPLE, 2, &ints[..2]);
        let names = [intern_field("x"), intern_field("y")];
        let record = flat.alloc_record_shaped(intern_shape(&names), &ints[..2]);
        let bind = || Bind("name".into());
        let patterns = [
            Wild,
            bind(),
            int(1),
            Or(vec![int(3), As(Box::new(int(1)), "one".into()), Wild]),
            Or(vec![int(7), int(8)]),
            con(line, vec![int(1)]),
            con(line, vec![Wild]),
            con(some, vec![Wild]),
            con(none, vec![]),
            con(line, vec![Wild, Wild]),
            con(some, vec![con(line, vec![Or(vec![int(1), int(3)])])]),
            con(some, vec![con(none, vec![])]),
            Or(vec![
                con(some, vec![con(line, vec![int(4)])]),
                con(none, vec![]),
                bind(),
            ]),
            Tuple(vec![int(1), bind()]),
            Tuple(vec![Or(vec![int(2), int(1)]), int(3)]),
            Tuple(vec![]),
            Record(vec![
                (names[1], int(2)),
                (names[0], Or(vec![int(5), int(1)])),
            ]),
            Record(vec![(names[0], int(9)), (names[1], Wild)]),
            Record(vec![(intern_field("z"), Wild)]),
            List(vec![int(1), Wild, int(3)], None),
            List(vec![int(1)], None),
            List(vec![int(1)], Some(Box::new(bind()))),
            List(
                vec![Wild],
                Some(Box::new(List(vec![int(2)], Some(Box::new(Wild))))),
            ),
            List(vec![Wild], Some(Box::new(int(2)))),
        ];
        let values = [
            ints[0],
            one,
            whole,
            empty,
            list,
            tuple,
            packed,
            record,
            FlatVal::UNIT,
        ];
        let mut matched = 0;
        for (value, pattern) in values
            .iter()
            .flat_map(|v| patterns.iter().map(move |p| (v, p)))
        {
            let (mut spent, mut expected) = (1000, 1000);
            let found = test_compiled(&flat, *value, pattern, &mut spent);
            let full = select(&flat, *value, pattern, &mut expected).map(|names| names.is_some());
            assert_eq!(
                format!("{found:?}"),
                format!("{full:?}"),
                "{value:?} {pattern:?}"
            );
            if let Ok(found) = found {
                assert_eq!(spent, expected, "{value:?} {pattern:?}");
                matched += usize::from(found);
            }
        }
        assert!(matched > 30, "{matched}");
        flat.drop_values(vec![one, whole, list, tuple, packed, record])
            .expect("drop");
    }
}
