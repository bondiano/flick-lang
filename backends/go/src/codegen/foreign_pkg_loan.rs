//! Parameters of a direct Go binding that give Go bytes in place: the ranges
//! and writers of a loan, and the leases of a buffer pool.

use flick_backend_support::Known;
use flick_ir::{IrType, Lang};
use flick_pretty::{Document, DocumentArena};

use super::foreign_pkg_abi::{GoAbiType, unaliased};
use super::foreign_pkg_conv::flick_to_go;
use super::go_type::TypeDecls;
use super::layout::call;
use super::shape::Types;

const RANGE_MODULE: &str = "Buffer.Range.Core";

/// How a parameter reaches Go.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum GoParam {
    Value(GoAbiType),
    /// A range or a writer of `UInt8`: its bytes until the call returns.
    Lent {
        writes: bool,
    },
    /// A lease of `UInt8`: the bytes of its slot. After those of a given one
    /// comes the function that returns the slot.
    Slot {
        given: bool,
    },
}

impl GoParam {
    /// `None` for a type outside `flick.go-ffi@0.1.0`. `given` tells whether
    /// the binding takes the parameter with `owned`.
    pub(super) fn classify(
        lang: &Known,
        decls: &TypeDecls,
        ty: &IrType,
        given: bool,
    ) -> Option<Self> {
        if let IrType::Named { module, name, args } = &unaliased(decls, ty)
            && let Some(element) = args.last()
            && matches!(&unaliased(decls, element), IrType::Named { module, name, .. }
                if lang.is(Lang::UInt8, module, name))
        {
            match (module.as_str(), name.as_str()) {
                (RANGE_MODULE, "Range") => return Some(Self::Lent { writes: false }),
                (RANGE_MODULE, "Writer") => return Some(Self::Lent { writes: true }),
                ("BufferPool", "Lease") => return Some(Self::Slot { given }),
                _ => {}
            }
        }
        GoAbiType::classify(lang, decls, ty, 0).map(Self::Value)
    }
}

/// The arguments of the Go call for the wrapper's parameters `names`. A
/// writer is checked against every other loan of the call first.
pub(super) fn go_args<'a>(
    a: &'a DocumentArena<'a>,
    params: &[GoParam],
    types: &Types,
    names: &[Document<'a>],
) -> Vec<Document<'a>> {
    let boxed = |i: usize| match types.param(i) {
        Some(ty) => ty.box_if_needed(a, names[i]),
        None => names[i],
    };
    let lent = |i: usize| call(a, "flickrt.LentBytes", [boxed(i)]);
    let mut out = Vec::with_capacity(params.len());
    for (i, param) in params.iter().enumerate() {
        match param {
            GoParam::Value(abi) => out.push(flick_to_go(a, abi, types.param(i), names[i])),
            GoParam::Lent { writes } => {
                let mut bytes = vec![lent(i)];
                if *writes {
                    bytes.extend(
                        (0..params.len())
                            .filter(|j| *j != i && matches!(params[*j], GoParam::Lent { .. }))
                            .map(lent),
                    );
                }
                out.push(if bytes.len() == 1 {
                    bytes[0]
                } else {
                    call(a, "flickrt.ApartBytes", bytes)
                });
            }
            GoParam::Slot { given } => {
                out.push(call(a, "flickrt.LeaseBytes", [boxed(i)]));
                if *given {
                    out.push(call(a, "flickrt.LeaseRelease", [boxed(i)]));
                }
            }
        }
    }
    out
}
