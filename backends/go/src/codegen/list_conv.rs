//! Boundary conversion reporting for typed Go slices (`[]T <-> []flickrt.Value`).
//!
//! Each boundary conversion between a concrete Go slice `[]T` and an erased
//! `flickrt.Value` copies `O(len(list))` elements, so builds record every site
//! where a typed list crosses into or out of erased code.

use std::cmp::Ordering;
use std::fmt;

use flick_ir::Span;

use super::Gen;
use super::go_type::{GoType, OptPayload, OptRepr};
use super::record::RecordSlot;
use super::tuple::TupleSlot;

/// Direction of an `O(len)` boundary conversion on a typed Go slice.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ListConvDirection {
    /// Converts `[]T -> []flickrt.Value` when entering erased code.
    Box,
    /// Converts `flickrt.Value -> []T` when leaving erased code.
    Unbox,
}

impl fmt::Display for ListConvDirection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Box => f.write_str("box"),
            Self::Unbox => f.write_str("unbox"),
        }
    }
}

/// One recorded `[]T <-> []flickrt.Value` boundary conversion site.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ListConversionSite {
    pub module: String,
    pub item: String,
    pub span: Option<Span>,
    pub direction: ListConvDirection,
    pub slice_type: String,
}

impl Ord for ListConversionSite {
    fn cmp(&self, other: &Self) -> Ordering {
        let sk = |s: Option<Span>| s.map(|sp| (sp.file.index(), sp.start, sp.end));
        (
            &self.module,
            &self.item,
            sk(self.span),
            self.direction,
            &self.slice_type,
        )
            .cmp(&(
                &other.module,
                &other.item,
                sk(other.span),
                other.direction,
                &other.slice_type,
            ))
    }
}

impl PartialOrd for ListConversionSite {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for ListConversionSite {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}.{} [{} {}]",
            self.module, self.item, self.direction, self.slice_type
        )?;
        if let Some(sp) = self.span {
            write!(f, " @{}..{}", sp.start, sp.end)?;
        }
        Ok(())
    }
}

#[derive(Default)]
pub(super) struct ConvTracker {
    pub(super) is_own: bool,
    pub(super) item: String,
    pub(super) span: Option<Span>,
    pub(super) suppress: bool,
}

impl Gen<'_> {
    pub(super) fn set_conv_item(&mut self, name: &str, span: Option<Span>) {
        self.conv.item.clear();
        self.conv.item.push_str(name);
        self.conv.span = span;
    }

    pub(super) fn record_boundary_conv(&mut self, direction: ListConvDirection, ty: &GoType) {
        if self.conv.suppress {
            return;
        }
        let mut slices = Vec::new();
        collect_eager_list_slices(ty, direction, &mut slices);
        for slice_type in slices {
            self.list_conversions.push(ListConversionSite {
                module: self.module.to_owned(),
                item: if self.conv.item.is_empty() {
                    "<init>".to_owned()
                } else {
                    self.conv.item.clone()
                },
                span: self.conv.span.filter(|_| self.conv.is_own),
                direction,
                slice_type,
            });
        }
    }

    pub(super) fn record_types_conv(&mut self, types: &super::shape::Types, from_param: usize) {
        for p in (from_param..types.param_len()).filter_map(|i| types.param(i)) {
            self.record_boundary_conv(ListConvDirection::Unbox, p);
        }
        if let Some(res) = types.result() {
            self.record_boundary_conv(ListConvDirection::Box, res);
        }
    }
}

fn collect_eager_list_slices(ty: &GoType, direction: ListConvDirection, out: &mut Vec<String>) {
    match ty {
        GoType::List(_) => out.push(ty.go_type()),
        GoType::Opt(repr) => collect_opt_slices(repr, direction, out),
        GoType::Tuple(tup) => {
            for slot in &tup.fields {
                match slot {
                    TupleSlot::List(elem) => {
                        out.push(format!("[]{}", elem.go_type()));
                    }
                    TupleSlot::Opt(r) => collect_opt_slices(r, direction, out),
                    TupleSlot::Tuple(inner) => {
                        collect_eager_list_slices(
                            &GoType::Tuple((**inner).clone()),
                            direction,
                            out,
                        );
                    }
                    TupleSlot::Record(rec) if direction == ListConvDirection::Unbox => {
                        collect_record_slices(rec, out);
                    }
                    TupleSlot::Adt(adt) if direction == ListConvDirection::Unbox => {
                        for s in &adt.slots {
                            if let super::adt::AdtSlot::List(elem) = s {
                                out.push(format!("[]{}", elem.go_type()));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        GoType::Record(rec) if direction == ListConvDirection::Unbox => {
            collect_record_slices(rec, out);
        }
        GoType::Adt(adt) if direction == ListConvDirection::Unbox => {
            for s in &adt.slots {
                if let super::adt::AdtSlot::List(elem) = s {
                    out.push(format!("[]{}", elem.go_type()));
                }
            }
        }
        _ => {}
    }
}

fn collect_opt_slices(repr: &OptRepr, direction: ListConvDirection, out: &mut Vec<String>) {
    match repr {
        OptRepr::Flag(OptPayload::List(elem)) => out.push(format!("[]{}", elem.go_type())),
        OptRepr::Flag(OptPayload::Nested(inner)) => collect_opt_slices(inner, direction, out),
        OptRepr::Flag(OptPayload::Adt(adt)) if direction == ListConvDirection::Unbox => {
            for s in &adt.slots {
                if let super::adt::AdtSlot::List(elem) = s {
                    out.push(format!("[]{}", elem.go_type()));
                }
            }
        }
        OptRepr::Flag(OptPayload::Record(rec)) if direction == ListConvDirection::Unbox => {
            collect_record_slices(rec, out);
        }
        OptRepr::Flag(OptPayload::Tuple(tup)) => {
            collect_eager_list_slices(&GoType::Tuple((**tup).clone()), direction, out);
        }
        OptRepr::BoolSentinel | OptRepr::RefSentinel | OptRepr::Flag(_) => {}
    }
}

fn collect_record_slices(rec: &super::record::RecordShape, out: &mut Vec<String>) {
    for (_, slot) in &rec.fields {
        match slot {
            RecordSlot::List(elem) => out.push(format!("[]{}", elem.go_type())),
            RecordSlot::Record(inner) => collect_record_slices(inner, out),
            RecordSlot::Tuple(t) => {
                collect_eager_list_slices(&GoType::Tuple(t.clone()), ListConvDirection::Unbox, out);
            }
            _ => {}
        }
    }
}
