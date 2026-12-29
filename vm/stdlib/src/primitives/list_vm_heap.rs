//! Shared heap abstraction for resumable `ListSortState` and `ListCbState`
//! across Reference [`Heap`]/[`Value`] and Engine [`FlatHeap`]/[`FlatVal`].

use std::cmp::Ordering;
use std::{fmt, mem};

use flick_vm_core::{Data, Error, Heap, ObjectId, Value, tagged_boundary};

use super::list_ops::{dup_reps, slice_reps};
use super::{Fuel, charge};

pub trait ListVmHeap: Sized {
    type Val: fmt::Debug;
    type Id: Copy + Eq + fmt::Debug;
    type Rep: fmt::Debug;
    /// A list in the making.
    type Out: fmt::Debug;

    fn unit_val() -> Self::Val;
    fn bool_val(b: bool) -> Self::Val;
    fn int_val(i: i32) -> Self::Val;
    fn as_bool(val: &Self::Val) -> Option<bool>;

    fn admit_values(&self, vals: &[Self::Val]) -> Result<(), Error>;
    fn dup(&mut self, val: &Self::Val) -> Result<Self::Val, Error>;
    fn drop_val(&mut self, val: Self::Val) -> Result<(), Error>;
    fn drop_vals(&mut self, vals: Vec<Self::Val>) -> Result<(), Error>;

    fn construct_list(&mut self, elems: Vec<Self::Val>) -> Result<Self::Val, Error>;
    fn construct_tuple(&mut self, elems: Vec<Self::Val>) -> Result<Self::Val, Error>;
    fn construct_none(&mut self) -> Result<Self::Val, Error>;
    fn construct_some(&mut self, inner: Self::Val) -> Result<Self::Val, Error>;

    fn read_ordering(&self, val: &Self::Val) -> Result<Ordering, Error>;
    fn unpack_option(&mut self, val: Self::Val) -> Result<Option<Self::Val>, Error>;

    fn slice_reps(&self, list: &Self::Val) -> Result<Vec<Self::Rep>, Error>;
    fn dup_rep(&mut self, rep: &Self::Rep) -> Result<Self::Val, Error>;
    fn dup_reps(&mut self, reps: &[Self::Rep]) -> Result<Vec<Self::Val>, Error>;

    fn normalize_cb_input(
        &mut self,
        list: Self::Val,
        allow_tuple: bool,
    ) -> Result<Self::Val, Error>;
    fn list_or_tuple_view(
        &self,
        val: &Self::Val,
        allow_tuple: bool,
    ) -> Result<(Self::Id, usize, usize), Error>;
    /// The item at `index`, which the list keeps. A heap that has to make an
    /// object for it can keep that in `spare` for the next item.
    fn elem_dup(
        &mut self,
        backing: Self::Id,
        index: usize,
        spare: &mut Self::Val,
    ) -> Result<Self::Val, Error>;
    /// `list` in a form whose items [`Self::slice_reps`] can show.
    fn list_of_objects(&mut self, list: Self::Val) -> Result<Self::Val, Error> {
        Ok(list)
    }
    /// Whether nothing else has `list`, so that its items can change.
    fn is_own_list(&self, _list: &Self::Val) -> Result<bool, Error> {
        Ok(false)
    }
    /// Takes the item `at` out of an own list. The `spare` is that of
    /// [`Self::elem_dup`].
    fn take_item(
        &mut self,
        _list: &Self::Val,
        _at: usize,
        _spare: &mut Self::Val,
    ) -> Result<Self::Val, Error> {
        Err(Error::PatternKind("list"))
    }
    /// Whether an own list has the layout of a list that starts with `item`.
    fn has_place_for(&self, _list: &Self::Val, _item: &Self::Val) -> bool {
        true
    }
    /// Puts `item` in the place `at` of an own list, where an item was taken out.
    fn put_item(
        &mut self,
        _list: &Self::Val,
        _at: usize,
        _item: Self::Val,
        _spare: &mut Self::Val,
    ) -> Result<(), Error> {
        Err(Error::PatternKind("list"))
    }

    /// For a list of about `room` items.
    fn new_out(room: usize) -> Self::Out;
    fn push_out(&mut self, out: &mut Self::Out, item: Self::Val) -> Result<(), Error>;
    /// Adds the item at `index`, which the list of `backing` keeps.
    fn push_elem(
        &mut self,
        out: &mut Self::Out,
        backing: Self::Id,
        index: usize,
    ) -> Result<(), Error>;
    /// The list, and `out` is empty again.
    fn finish_out(&mut self, out: &mut Self::Out) -> Result<Self::Val, Error>;
    /// Moves the values of `out` to `roots`.
    fn drain_out(out: &mut Self::Out, roots: &mut Vec<Self::Val>);
    fn append_flat_map_row(
        &mut self,
        row: Self::Val,
        out: &mut Self::Out,
        fuel: Fuel<'_>,
    ) -> Result<(), Error>;
}

impl ListVmHeap for Heap {
    type Val = Value;
    type Id = ObjectId;
    type Rep = Value;
    type Out = Vec<Value>;

    fn unit_val() -> Value {
        Value::Unit
    }

    fn bool_val(b: bool) -> Value {
        Value::Bool(b)
    }

    fn int_val(i: i32) -> Value {
        Value::Int(i)
    }

    fn as_bool(val: &Value) -> Option<bool> {
        match *val {
            Value::Bool(b) => Some(b),
            _ => None,
        }
    }

    fn admit_values(&self, vals: &[Value]) -> Result<(), Error> {
        Heap::admit_values(self, vals)
    }

    fn dup(&mut self, val: &Value) -> Result<Value, Error> {
        Heap::dup(self, val)
    }

    fn drop_val(&mut self, val: Value) -> Result<(), Error> {
        Heap::drop_value(self, val)
    }

    fn drop_vals(&mut self, vals: Vec<Value>) -> Result<(), Error> {
        Heap::drop_values(self, vals)
    }

    fn construct_list(&mut self, elems: Vec<Value>) -> Result<Value, Error> {
        self.construct("$list", elems)
    }

    fn construct_tuple(&mut self, elems: Vec<Value>) -> Result<Value, Error> {
        self.construct("$tuple", elems)
    }

    fn construct_none(&mut self) -> Result<Value, Error> {
        self.construct("Prelude.Option.None", Vec::new())
    }

    fn construct_some(&mut self, inner: Value) -> Result<Value, Error> {
        self.construct("Prelude.Option.Some", vec![inner])
    }

    fn read_ordering(&self, value: &Value) -> Result<Ordering, Error> {
        let Value::Object(token) = value else {
            return Err(Error::PatternKind("Prelude.Ordering"));
        };
        let Data::Tagged {
            tag,
            ordinary_fields,
            fields,
            ..
        } = &self.object(token.id())?.data
        else {
            return Err(Error::PatternKind("Prelude.Ordering"));
        };
        if *ordinary_fields != 0 || !fields.is_empty() {
            return Err(Error::PatternKind("Prelude.Ordering"));
        }
        match tag.as_str() {
            "Prelude.Ordering.LT" => Ok(Ordering::Less),
            "Prelude.Ordering.EQ" => Ok(Ordering::Equal),
            "Prelude.Ordering.GT" => Ok(Ordering::Greater),
            _ => Err(Error::PatternKind("Prelude.Ordering")),
        }
    }

    fn unpack_option(&mut self, val: Value) -> Result<Option<Value>, Error> {
        match val {
            Value::Aggregate {
                ref tag,
                ordinary_fields,
                ref fields,
            } if tag == "Prelude.Option.Some" && ordinary_fields == 1 && fields.len() == 1 => {
                let inner = match self.dup(&fields[0].representation()) {
                    Ok(v) => v,
                    Err(err) => {
                        let _ = self.drop_value(val);
                        return Err(err);
                    }
                };
                self.drop_value(val)?;
                Ok(Some(inner))
            }
            Value::Aggregate {
                ref tag,
                ordinary_fields,
                ref fields,
            } if tag == "Prelude.Option.None" && ordinary_fields == 0 && fields.is_empty() => {
                self.drop_value(val)?;
                Ok(None)
            }
            Value::Object(tok) => {
                enum OptKind {
                    Some(Value),
                    None,
                    Bad,
                }
                let kind = match &self.object(tok.id())?.data {
                    Data::Tagged {
                        tag,
                        ordinary_fields,
                        fields,
                        ..
                    } => {
                        if let Err(err) = tagged_boundary(tag, *ordinary_fields, fields.len()) {
                            let _ = self.drop_value(Value::Object(tok));
                            return Err(err);
                        }
                        if tag == "Prelude.Option.Some"
                            && *ordinary_fields == 1
                            && fields.len() == 1
                        {
                            OptKind::Some(fields[0].representation())
                        } else if tag == "Prelude.Option.None"
                            && *ordinary_fields == 0
                            && fields.is_empty()
                        {
                            OptKind::None
                        } else {
                            OptKind::Bad
                        }
                    }
                    _ => OptKind::Bad,
                };
                match kind {
                    OptKind::Some(rep) => {
                        let inner = match self.dup(&rep) {
                            Ok(v) => v,
                            Err(err) => {
                                let _ = self.drop_value(Value::Object(tok));
                                return Err(err);
                            }
                        };
                        self.drop_value(Value::Object(tok))?;
                        Ok(Some(inner))
                    }
                    OptKind::None => {
                        self.drop_value(Value::Object(tok))?;
                        Ok(None)
                    }
                    OptKind::Bad => {
                        let _ = self.drop_value(Value::Object(tok));
                        Err(Error::PatternKind("Prelude.Option"))
                    }
                }
            }
            other => {
                let _ = self.drop_value(other);
                Err(Error::PatternKind("Prelude.Option"))
            }
        }
    }

    fn slice_reps(&self, list: &Value) -> Result<Vec<Value>, Error> {
        slice_reps(self, list)
    }

    fn dup_rep(&mut self, rep: &Value) -> Result<Value, Error> {
        Heap::dup(self, rep)
    }

    fn dup_reps(&mut self, reps: &[Value]) -> Result<Vec<Value>, Error> {
        dup_reps(self, reps)
    }

    fn normalize_cb_input(&mut self, val: Value, allow_tuple: bool) -> Result<Value, Error> {
        if !allow_tuple || !matches!(val, Value::Aggregate { .. }) {
            return Ok(val);
        }
        let Value::Aggregate {
            tag,
            ordinary_fields,
            fields,
        } = val
        else {
            unreachable!();
        };
        if tag != "$tuple" {
            let _ = self.drop_values(fields);
            return Err(Error::PatternKind("list"));
        }
        if let Err(err) = tagged_boundary(&tag, ordinary_fields, fields.len()) {
            let _ = self.drop_values(fields);
            return Err(err);
        }
        self.construct("$list", fields)
    }

    fn list_or_tuple_view(
        &self,
        value: &Value,
        allow_tuple: bool,
    ) -> Result<(ObjectId, usize, usize), Error> {
        match self.list_view(value) {
            Ok(view) => Ok(view),
            Err(Error::PatternKind("list")) if allow_tuple => {
                let Value::Object(token) = value else {
                    return Err(Error::PatternKind("list"));
                };
                let Data::Tagged {
                    tag,
                    ordinary_fields,
                    fields,
                    ..
                } = &self.object(token.id())?.data
                else {
                    return Err(Error::PatternKind("list"));
                };
                if tag != "$tuple" {
                    return Err(Error::PatternKind("list"));
                }
                tagged_boundary(tag, *ordinary_fields, fields.len())?;
                Ok((token.id(), 0, fields.len()))
            }
            Err(err) => Err(err),
        }
    }

    fn new_out(room: usize) -> Vec<Value> {
        Vec::with_capacity(room)
    }

    fn push_out(&mut self, out: &mut Vec<Value>, item: Value) -> Result<(), Error> {
        out.push(item);
        Ok(())
    }

    fn push_elem(
        &mut self,
        out: &mut Vec<Value>,
        backing: ObjectId,
        index: usize,
    ) -> Result<(), Error> {
        let item = self.elem_dup(backing, index, &mut Value::Unit)?;
        out.push(item);
        Ok(())
    }

    fn finish_out(&mut self, out: &mut Vec<Value>) -> Result<Value, Error> {
        self.construct_list(mem::take(out))
    }

    fn drain_out(out: &mut Vec<Value>, roots: &mut Vec<Value>) {
        roots.append(out);
    }

    fn elem_dup(
        &mut self,
        backing: ObjectId,
        index: usize,
        _spare: &mut Value,
    ) -> Result<Value, Error> {
        let rep = {
            let Data::Tagged { fields, .. } = &self.object(backing)?.data else {
                return Err(Error::PatternKind("list"));
            };
            fields[index].representation()
        };
        self.dup(&rep)
    }

    fn append_flat_map_row(
        &mut self,
        row: Value,
        out: &mut Vec<Value>,
        fuel: Fuel<'_>,
    ) -> Result<(), Error> {
        if let Value::Aggregate {
            ref tag,
            ordinary_fields,
            ref fields,
        } = row
        {
            if tag != "$tuple" {
                let _ = self.drop_value(row);
                return Err(Error::PatternKind("list"));
            }
            if let Err(err) = tagged_boundary(tag, ordinary_fields, fields.len()) {
                let _ = self.drop_value(row);
                return Err(err);
            }
            if let Err(err) = charge(fuel, fields.len()) {
                let _ = self.drop_value(row);
                return Err(err);
            }
            let Value::Aggregate { fields, .. } = row else {
                unreachable!();
            };
            out.extend(fields);
            return Ok(());
        }

        let (backing, offset, len) = match self.list_or_tuple_view(&row, true) {
            Ok(view) => view,
            Err(err) => {
                let _ = self.drop_value(row);
                return Err(err);
            }
        };
        if let Err(err) = charge(fuel, len) {
            let _ = self.drop_value(row);
            return Err(err);
        }
        out.reserve(len);
        for i in 0..len {
            if let Err(err) = self.push_elem(out, backing, offset + i) {
                let _ = self.drop_value(row);
                return Err(err);
            }
        }
        self.drop_value(row)
    }
}
