//! The primitives of local arrays. A `foreign` binding of the reserved
//! module `flick:storage` stands for one storage operation: its value is a
//! function over that operation, which every backend runs as an instruction
//! of its own, so a call and a first-class use mean the same.

use flick_ir::{
    Expr, ExprKind, Foreign, IrType, Item, ItemKind, Param, Pat, Stage, StorageExpr, StorageOp,
    StorageOwner,
};

use super::Lower;
use crate::source::Span;

/// The region every primitive of `Local.Array` names in its signature.
const REGION: &str = "s";

/// The operation a primitive of `flick:storage` names.
fn primitive(name: &str) -> Option<StorageOp> {
    let owner = || StorageOwner::Local(REGION.to_owned());
    Some(match name {
        "arrayMake" => StorageOp::ArrayMake { owner: owner() },
        "arrayFromList" => StorageOp::ArrayFromList { owner: owner() },
        "arrayLength" => StorageOp::ArrayLength,
        "arrayLoad" => StorageOp::ArrayLoad { owner: owner() },
        "arrayStore" => StorageOp::ArrayStore { owner: owner() },
        "arrayToList" => StorageOp::ArrayToList { owner: owner() },
        _ => return None,
    })
}

impl Lower<'_> {
    /// The value item of `foreign` when it is a storage primitive; `false`
    /// leaves it an ordinary foreign binding.
    pub(super) fn storage_primitive(
        &mut self,
        foreign: &Foreign,
        span: Span,
        items: &mut Vec<Item>,
    ) -> bool {
        let Some(op) = (foreign.binding.module_export())
            .filter(|(from, _)| *from == "flick:storage")
            .and_then(|(_, name)| primitive(name))
        else {
            return false;
        };
        // the parameters of the function type, each with its stage
        let mut params = Vec::new();
        let mut ty = foreign.ty.clone();
        while let Some(IrType::Fun {
            param,
            stage,
            result,
        }) = ty.as_deref()
        {
            params.push((self.hidden("$arg"), param.clone(), *stage));
            ty = Some(result.clone());
        }
        let operands = (params.iter())
            .map(|(name, param, _)| {
                Expr::with_ty(ExprKind::Local(name.clone()), span, Some(param.clone()))
            })
            .collect();
        let local = params.last().is_some_and(|(_, _, s)| *s != Stage::Pure);
        let mut body = Expr::with_ty(
            ExprKind::Storage(Box::new(StorageExpr {
                evidence: flick_ir::MemoryEvidence::access(&op).map(Box::new),
                op,
                operands,
            })),
            span,
            ty.clone(),
        );
        if local {
            let region = StorageOp::RegionParam {
                region: REGION.to_owned(),
            };
            let storage = StorageExpr {
                evidence: None,
                op: region,
                operands: vec![body],
            };
            body = Expr::with_ty(ExprKind::Storage(Box::new(storage)), span, ty);
        }
        for (name, param, stage) in params.into_iter().rev() {
            body = Expr::new(
                ExprKind::Lambda {
                    params: vec![Param {
                        pat: Pat::Bind(name),
                        stage,
                        ty: Some(param),
                        binder_types: Vec::new(),
                    }],
                    body: Box::new(body),
                },
                span,
            );
        }
        items.push(Item {
            kind: ItemKind::Value {
                name: foreign.name.clone(),
                type_params: foreign.type_params.clone(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: foreign.ty.clone(),
                inline: None,
                body,
            },
            span,
        });
        true
    }
}
