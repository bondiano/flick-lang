//! Keep recursive expression serialization out of one large enum-derived frame.

use serde::ser::{SerializeStructVariant, SerializeTupleVariant};
use serde::{Serialize, Serializer};

use crate::{Dict, Expr, ExprKind, Pat, TypeRef};

impl Serialize for ExprKind {
    #[allow(clippy::too_many_lines)] // One exhaustive dispatch keeps wire variant indices visible.
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Lit(x) => newtype(serializer, 0, "Lit", x),
            Self::Local(x) => newtype(serializer, 1, "Local", x),
            Self::Var(x) => newtype(serializer, 2, "Var", x),
            Self::Global {
                module,
                name,
                type_args,
            } => global(serializer, module, name, type_args),
            Self::Method {
                dict,
                name,
                type_args,
            } => method(serializer, dict, name, type_args),
            Self::Con(x) => newtype(serializer, 5, "Con", x),
            Self::Perform { effect, op, stages } => fields3(
                serializer,
                6,
                "Perform",
                ("effect", effect),
                ("op", op),
                ("stages", stages),
            ),
            Self::ServiceTag(x) => newtype(serializer, 7, "ServiceTag", x),
            Self::Label(x) => newtype(serializer, 8, "Label", x),
            Self::Generate {
                body,
                strict,
                sync,
                limit,
            } => fields4(
                serializer,
                9,
                "Generate",
                ("body", body),
                ("strict", strict),
                ("sync", sync),
                ("limit", limit),
            ),
            Self::Each {
                stop,
                pat,
                binder_types,
                source,
                body,
            } => each(serializer, stop.as_deref(), pat, binder_types, source, body),
            Self::Yield(x) => newtype(serializer, 11, "Yield", x),
            Self::Loop { condition, body } => fields2(
                serializer,
                12,
                "Loop",
                ("condition", condition),
                ("body", body),
            ),
            Self::ControlLoop {
                id,
                condition,
                body,
                iterable,
            } => fields4(
                serializer,
                13,
                "ControlLoop",
                ("id", id),
                ("condition", condition),
                ("body", body),
                ("iterable", iterable),
            ),
            Self::LoopExit { id, value } => {
                fields2(serializer, 14, "LoopExit", ("id", id), ("value", value))
            }
            Self::Dicts(x, y) => pair(serializer, 15, "Dicts", x, y),
            Self::Abstract(x, y) => pair(serializer, 16, "Abstract", x, y),
            Self::App {
                func,
                arg,
                stage,
                arg_first,
            } => fields4(
                serializer,
                17,
                "App",
                ("func", func),
                ("arg", arg),
                ("stage", stage),
                ("arg_first", arg_first),
            ),
            Self::Lambda { params, body } => {
                fields2(serializer, 18, "Lambda", ("params", params), ("body", body))
            }
            Self::Block(x, y) => pair(serializer, 19, "Block", x, y),
            Self::If(x, y, z) => triple(serializer, 20, "If", x, y, z),
            Self::Match(x, y) => pair(serializer, 21, "Match", x, y),
            Self::Tuple(x) => newtype(serializer, 22, "Tuple", x),
            Self::List(x) => newtype(serializer, 23, "List", x),
            Self::Record(x) => newtype(serializer, 24, "Record", x),
            Self::Dictionary(x) => newtype(serializer, 25, "Dictionary", x),
            Self::Update(x, y) => pair(serializer, 26, "Update", x, y),
            Self::RecordOverlay(x, y) => pair(serializer, 27, "RecordOverlay", x, y),
            Self::Field(x, y) => pair(serializer, 28, "Field", x, y),
            Self::Binary(x, y, z) => triple(serializer, 29, "Binary", x, y, z),
            Self::Not(x) => newtype(serializer, 30, "Not", x),
            Self::Unwrap(x) => newtype(serializer, 31, "Unwrap", x),
            Self::Neg(x, y) => pair(serializer, 32, "Neg", x, y),
            Self::Ignore(x) => newtype(serializer, 33, "Ignore", x),
            Self::Await(x) => newtype(serializer, 34, "Await", x),
            Self::Task(x) => newtype(serializer, 35, "Task", x),
            Self::Within(x, y) => pair(serializer, 36, "Within", x, y),
            Self::ReadOwnerEvidence => {
                serializer.serialize_unit_variant("ExprKind", 37, "ReadOwnerEvidence")
            }
            Self::WithOwnerEvidence(x, y) => pair(serializer, 38, "WithOwnerEvidence", x, y),
            Self::Handle(x) => newtype(serializer, 39, "Handle", x),
            Self::Lift(x, y) => pair(serializer, 40, "Lift", x, y),
            Self::Storage(storage) => newtype(serializer, 41, "Storage", storage),
        }
    }
}

#[inline(never)]
fn newtype<S: Serializer, T: Serialize + ?Sized>(
    serializer: S,
    index: u32,
    name: &'static str,
    value: &T,
) -> Result<S::Ok, S::Error> {
    serializer.serialize_newtype_variant("ExprKind", index, name, value)
}

#[inline(never)]
fn pair<S: Serializer, A: Serialize + ?Sized, B: Serialize + ?Sized>(
    serializer: S,
    index: u32,
    name: &'static str,
    a: &A,
    b: &B,
) -> Result<S::Ok, S::Error> {
    let mut state = serializer.serialize_tuple_variant("ExprKind", index, name, 2)?;
    state.serialize_field(a)?;
    state.serialize_field(b)?;
    state.end()
}

#[inline(never)]
fn triple<S: Serializer, A: Serialize + ?Sized, B: Serialize + ?Sized, C: Serialize + ?Sized>(
    serializer: S,
    index: u32,
    name: &'static str,
    a: &A,
    b: &B,
    c: &C,
) -> Result<S::Ok, S::Error> {
    let mut state = serializer.serialize_tuple_variant("ExprKind", index, name, 3)?;
    state.serialize_field(a)?;
    state.serialize_field(b)?;
    state.serialize_field(c)?;
    state.end()
}

#[inline(never)]
fn fields2<S: Serializer, A: Serialize + ?Sized, B: Serialize + ?Sized>(
    serializer: S,
    index: u32,
    name: &'static str,
    a: (&'static str, &A),
    b: (&'static str, &B),
) -> Result<S::Ok, S::Error> {
    let mut state = serializer.serialize_struct_variant("ExprKind", index, name, 2)?;
    state.serialize_field(a.0, a.1)?;
    state.serialize_field(b.0, b.1)?;
    state.end()
}

#[inline(never)]
fn fields3<S: Serializer, A: Serialize + ?Sized, B: Serialize + ?Sized, C: Serialize + ?Sized>(
    serializer: S,
    index: u32,
    name: &'static str,
    a: (&'static str, &A),
    b: (&'static str, &B),
    c: (&'static str, &C),
) -> Result<S::Ok, S::Error> {
    let mut state = serializer.serialize_struct_variant("ExprKind", index, name, 3)?;
    state.serialize_field(a.0, a.1)?;
    state.serialize_field(b.0, b.1)?;
    state.serialize_field(c.0, c.1)?;
    state.end()
}

#[inline(never)]
fn fields4<
    S: Serializer,
    A: Serialize + ?Sized,
    B: Serialize + ?Sized,
    C: Serialize + ?Sized,
    D: Serialize + ?Sized,
>(
    serializer: S,
    index: u32,
    name: &'static str,
    a: (&'static str, &A),
    b: (&'static str, &B),
    c: (&'static str, &C),
    d: (&'static str, &D),
) -> Result<S::Ok, S::Error> {
    let mut state = serializer.serialize_struct_variant("ExprKind", index, name, 4)?;
    state.serialize_field(a.0, a.1)?;
    state.serialize_field(b.0, b.1)?;
    state.serialize_field(c.0, c.1)?;
    state.serialize_field(d.0, d.1)?;
    state.end()
}

#[inline(never)]
fn global<S: Serializer>(
    serializer: S,
    module: &str,
    name: &str,
    type_args: &[TypeRef],
) -> Result<S::Ok, S::Error> {
    let mut state = serializer.serialize_struct_variant(
        "ExprKind",
        3,
        "Global",
        2 + usize::from(!type_args.is_empty()),
    )?;
    state.serialize_field("module", module)?;
    state.serialize_field("name", name)?;
    if !type_args.is_empty() {
        state.serialize_field("type_args", type_args)?;
    }
    state.end()
}

#[inline(never)]
fn method<S: Serializer>(
    serializer: S,
    dict: &Dict,
    name: &str,
    type_args: &[TypeRef],
) -> Result<S::Ok, S::Error> {
    let mut state = serializer.serialize_struct_variant(
        "ExprKind",
        4,
        "Method",
        2 + usize::from(!type_args.is_empty()),
    )?;
    state.serialize_field("dict", dict)?;
    state.serialize_field("name", name)?;
    if !type_args.is_empty() {
        state.serialize_field("type_args", type_args)?;
    }
    state.end()
}

#[inline(never)]
fn each<S: Serializer>(
    serializer: S,
    stop: Option<&Expr>,
    pat: &Pat,
    binder_types: &[(String, TypeRef)],
    source: &Expr,
    body: &Expr,
) -> Result<S::Ok, S::Error> {
    let mut state = serializer.serialize_struct_variant(
        "ExprKind",
        10,
        "Each",
        4 + usize::from(!binder_types.is_empty()),
    )?;
    state.serialize_field("stop", &stop)?;
    state.serialize_field("pat", pat)?;
    if !binder_types.is_empty() {
        state.serialize_field("binder_types", binder_types)?;
    }
    state.serialize_field("source", source)?;
    state.serialize_field("body", body)?;
    state.end()
}
