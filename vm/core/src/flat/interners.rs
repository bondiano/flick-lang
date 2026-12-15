//! Process-wide tag, record-field, and record-shape interners modeled on
//! [`crate::dict_labels`], keeping Engine runtime `Construct`, `Match`, and
//! `Field` free of `String` allocations.

use std::collections::HashMap;
use std::sync::{OnceLock, RwLock};

/// Interned constructor tag identifier (`<= 4` bytes).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TagId(u32);

pub const TAG_LIST: TagId = TagId(0);
pub const TAG_TUPLE: TagId = TagId(1);
pub const TAG_SOME: TagId = TagId(2);
pub const TAG_NONE: TagId = TagId(3);
pub const TAG_OK: TagId = TagId(4);
pub const TAG_ERR: TagId = TagId(5);
pub const TAG_MATCH: TagId = TagId(6);
pub const TAG_ORDERING_LT: TagId = TagId(7);
pub const TAG_ORDERING_EQ: TagId = TagId(8);
pub const TAG_ORDERING_GT: TagId = TagId(9);

struct TagEntry {
    text: &'static str,
    byte_len: u32,
}

struct TagTable {
    entries: Vec<TagEntry>,
    by_name: HashMap<&'static str, TagId>,
}

impl TagTable {
    fn new() -> Self {
        let mut t = Self {
            entries: Vec::new(),
            by_name: HashMap::new(),
        };
        for name in [
            "$list",
            "$tuple",
            "Prelude.Option.Some",
            "Prelude.Option.None",
            "Prelude.Result.Ok",
            "Prelude.Result.Err",
            "$match",
            "Prelude.Ordering.LT",
            "Prelude.Ordering.EQ",
            "Prelude.Ordering.GT",
        ] {
            let id = TagId(u32::try_from(t.entries.len()).expect("seed tags fit u32"));
            t.entries.push(TagEntry {
                text: name,
                byte_len: u32::try_from(name.len()).expect("seed tag len fits u32"),
            });
            t.by_name.insert(name, id);
        }
        t
    }
}

fn tag_table() -> &'static RwLock<TagTable> {
    static TABLE: OnceLock<RwLock<TagTable>> = OnceLock::new();
    TABLE.get_or_init(|| RwLock::new(TagTable::new()))
}

impl TagId {
    #[must_use]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }

    #[must_use]
    pub fn intern(name: &str) -> Self {
        intern_tag(name)
    }

    #[must_use]
    pub fn as_str(self) -> &'static str {
        let table = tag_table().read().expect("tag table lock");
        table.entries.get(self.0 as usize).map_or("", |e| e.text)
    }

    #[must_use]
    pub fn byte_len(self) -> usize {
        let table = tag_table().read().expect("tag table lock");
        table
            .entries
            .get(self.0 as usize)
            .map_or(0, |e| e.byte_len as usize)
    }
}

#[must_use]
pub fn intern_tag(name: &str) -> TagId {
    if let Some(&id) = tag_table()
        .read()
        .expect("tag table lock")
        .by_name
        .get(name)
    {
        return id;
    }
    let mut table = tag_table().write().expect("tag table lock");
    if let Some(&id) = table.by_name.get(name) {
        return id;
    }
    let leaked: &'static str = Box::leak(name.to_owned().into_boxed_str());
    let idx = u32::try_from(table.entries.len()).expect("TagId overflow");
    let id = TagId(idx);
    let byte_len = u32::try_from(leaked.len()).unwrap_or(u32::MAX);
    table.entries.push(TagEntry {
        text: leaked,
        byte_len,
    });
    table.by_name.insert(leaked, id);
    id
}

#[must_use]
pub fn tag_table_len() -> usize {
    tag_table().read().expect("tag table lock").entries.len()
}

/// Interned record field name identifier (`<= 4` bytes).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FieldId(u32);

struct FieldEntry {
    text: &'static str,
    byte_len: u32,
}

struct FieldTable {
    entries: Vec<FieldEntry>,
    by_name: HashMap<&'static str, FieldId>,
}

fn field_table() -> &'static RwLock<FieldTable> {
    static TABLE: OnceLock<RwLock<FieldTable>> = OnceLock::new();
    TABLE.get_or_init(|| {
        RwLock::new(FieldTable {
            entries: Vec::new(),
            by_name: HashMap::new(),
        })
    })
}

impl FieldId {
    #[must_use]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }

    #[must_use]
    pub fn intern(name: &str) -> Self {
        intern_field(name)
    }

    #[must_use]
    pub fn as_str(self) -> &'static str {
        let table = field_table().read().expect("field table lock");
        table.entries.get(self.0 as usize).map_or("", |e| e.text)
    }

    #[must_use]
    pub fn byte_len(self) -> usize {
        let table = field_table().read().expect("field table lock");
        table
            .entries
            .get(self.0 as usize)
            .map_or(0, |e| e.byte_len as usize)
    }
}

#[must_use]
pub fn intern_field(name: &str) -> FieldId {
    if let Some(&id) = field_table()
        .read()
        .expect("field table lock")
        .by_name
        .get(name)
    {
        return id;
    }
    let mut table = field_table().write().expect("field table lock");
    if let Some(&id) = table.by_name.get(name) {
        return id;
    }
    let leaked: &'static str = Box::leak(name.to_owned().into_boxed_str());
    let idx = u32::try_from(table.entries.len()).expect("FieldId overflow");
    let id = FieldId(idx);
    let byte_len = u32::try_from(leaked.len()).unwrap_or(u32::MAX);
    table.entries.push(FieldEntry {
        text: leaked,
        byte_len,
    });
    table.by_name.insert(leaked, id);
    id
}

#[must_use]
pub fn field_table_len() -> usize {
    field_table()
        .read()
        .expect("field table lock")
        .entries
        .len()
}

/// Interned canonical record shape identifier.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ShapeId(u32);

#[derive(Clone, Copy, Debug)]
pub struct FlatRecordShape {
    pub id: ShapeId,
    pub fields: &'static [FieldId],
    pub slot_by_id: &'static [(FieldId, u16)],
    pub total_key_bytes: usize,
}

impl FlatRecordShape {
    #[inline]
    #[must_use]
    pub fn slot_of(self, field: FieldId) -> Option<usize> {
        let len = self.fields.len();
        if len <= 12 {
            self.fields.iter().position(|&f| f == field)
        } else {
            self.slot_by_id
                .binary_search_by_key(&field, |&(id, _)| id)
                .ok()
                .map(|pos| self.slot_by_id[pos].1 as usize)
        }
    }

    #[inline]
    #[must_use]
    pub fn slot_of_name(self, name: &str) -> Option<usize> {
        self.fields.iter().position(|&f| f.as_str() == name)
    }
}

struct ShapeTable {
    shapes: Vec<FlatRecordShape>,
    by_fields: HashMap<&'static [FieldId], ShapeId>,
}

fn shape_table() -> &'static RwLock<ShapeTable> {
    static TABLE: OnceLock<RwLock<ShapeTable>> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut table = ShapeTable {
            shapes: Vec::new(),
            by_fields: HashMap::new(),
        };
        let empty: &'static [FieldId] = &[];
        let id = ShapeId(0);
        table.shapes.push(FlatRecordShape {
            id,
            fields: empty,
            slot_by_id: &[],
            total_key_bytes: 0,
        });
        table.by_fields.insert(empty, id);
        RwLock::new(table)
    })
}

impl ShapeId {
    pub const EMPTY: Self = Self(0);

    #[must_use]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }

    #[must_use]
    pub fn fields(self) -> &'static [FieldId] {
        shape_fields(self)
    }

    #[must_use]
    pub fn get(self) -> FlatRecordShape {
        let table = shape_table().read().expect("shape table lock");
        table.shapes[self.0 as usize]
    }
}

/// Interns a physical `FieldId` layout slice into a deduplicated [`ShapeId`]
/// preserving exact slot order.
#[must_use]
pub fn intern_shape(fields: &[FieldId]) -> ShapeId {
    if fields.is_empty() {
        return ShapeId::EMPTY;
    }
    if let Some(&id) = shape_table()
        .read()
        .expect("shape table lock")
        .by_fields
        .get(fields)
    {
        return id;
    }
    let mut table = shape_table().write().expect("shape table lock");
    if let Some(&id) = table.by_fields.get(fields) {
        return id;
    }
    let leaked: &'static [FieldId] = Box::leak(fields.to_vec().into_boxed_slice());
    let slot_by_id: &'static [(FieldId, u16)] = if leaked.len() > 12 {
        let mut pairs: Vec<(FieldId, u16)> = leaked
            .iter()
            .enumerate()
            .map(|(i, &fid)| (fid, u16::try_from(i).expect("record shape overflow")))
            .collect();
        let n = pairs.len();
        let mut gap = 1usize;
        while gap < n / 3 {
            gap = gap * 3 + 1;
        }
        while gap > 0 {
            for i in gap..n {
                let mut j = i;
                while j >= gap && pairs[j - gap].0 > pairs[j].0 {
                    pairs.swap(j - gap, j);
                    j -= gap;
                }
            }
            gap /= 3;
        }
        Box::leak(pairs.into_boxed_slice())
    } else {
        &[]
    };
    let total_key_bytes = leaked.iter().map(|f| f.byte_len()).sum();
    let idx = u32::try_from(table.shapes.len()).expect("ShapeId overflow");
    let id = ShapeId(idx);
    table.shapes.push(FlatRecordShape {
        id,
        fields: leaked,
        slot_by_id,
        total_key_bytes,
    });
    table.by_fields.insert(leaked, id);
    id
}

#[must_use]
pub fn shape_fields(id: ShapeId) -> &'static [FieldId] {
    shape_table()
        .read()
        .expect("shape table lock")
        .shapes
        .get(id.0 as usize)
        .map_or(&[], |s| s.fields)
}
