//! Materializes matched [`Place`] bindings into heap values.

use super::super::{Data, Error, Heap, ObjectToken, Value};
use super::{BasePlace, Place, actual, charge, tagged_boundary};

pub(super) fn materialize(
    heap: &mut Heap,
    root: &Value,
    place: &Place,
    fuel: &mut u64,
    scratch: &mut Vec<Value>,
) -> Result<(), Error> {
    if place.agg_path.is_empty()
        && let BasePlace::Tail { object, start, end } = place.base
    {
        let Data::Tagged {
            tag,
            ordinary_fields,
            fields,
            ..
        } = &heap.object(object)?.data
        else {
            return Err(Error::PatternKind("list"));
        };
        tagged_boundary(tag, *ordinary_fields, fields.len())?;
        if tag != "$list" || end > fields.len() || start > end {
            return Err(Error::PatternKind("list"));
        }
        charge(fuel, 1)?;
        let len = end - start;
        let tail = if len == 0 {
            heap.allocate(Data::Tagged {
                tag: "$list".into(),
                ordinary_fields: 0,
                fields: Vec::new(),
                layout: None,
            })
        } else {
            let backing = heap.dup(&Value::Object(ObjectToken { id: object }))?;
            heap.allocate(Data::ListSlice {
                backing,
                offset: start,
                len,
            })
        };
        scratch.push(tail);
    } else {
        charge(fuel, 1)?;
        let value = actual(heap, root, place)?.representation();
        scratch.push(heap.dup(&value)?);
    }
    Ok(())
}
