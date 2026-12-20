//! The primitives of local arrays and lent pool slots. A `foreign` binding of the reserved
//! module `flick:storage` stands for one storage operation: its value is a
//! function over that operation, which every backend runs as an instruction
//! of its own, so a call and a first-class use mean the same.

use flick_ir::{
    Expr, ExprKind, Foreign, IrType, Item, ItemKind, Param, Pat, Stage, StorageExpr, StorageOp,
    StorageOwner,
};

use super::Lower;
use crate::source::Span;
use crate::syntax::cst::Node;

/// The region every primitive of `Local.Array` and `BufferPool` names in its
/// signature.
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
        "slotLength" => StorageOp::SlotLength,
        "slotLoad" => StorageOp::SlotLoad { owner: owner() },
        "slotStore" => StorageOp::SlotStore { owner: owner() },
        "slotToList" => StorageOp::SlotToList { owner: owner() },
        _ => return None,
    })
}

impl Lower<'_> {
    /// Lowers a checked `borrow_owned` / `borrow_read` call into
    /// `StorageOp::Borrow`, recording its ownership evidence (`#1678`).
    pub(super) fn lower_storage_borrow(&mut self, start: u32, args: &[&Node]) -> Option<Expr> {
        let key = (start, args[1].range().1);
        let (region, exclusive) = self.typing.storage_borrows.get(&key).cloned()?;
        let span = Span::new(self.file, key.0, key.1);
        let owner = self.argument(args[0]);
        let callback = self.argument(args[1]);
        #[cfg(not(target_arch = "wasm32"))]
        self.record_borrow_evidence(&region, exclusive);
        #[cfg(target_arch = "wasm32")]
        let _ = exclusive;
        let borrow = Expr::with_ty(
            ExprKind::Storage(Box::new(StorageExpr {
                evidence: None,
                op: StorageOp::Borrow { region },
                operands: vec![owner, callback],
            })),
            span,
            self.ir_type(key),
        );
        Some(self.within(key, borrow))
    }

    /// Records lowered `borrow_owned` / `borrow_read` evidence for backend consumers (`#1678`).
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) fn record_borrow_evidence(&mut self, region: &str, exclusive: bool) {
        if !self.current_item.is_empty() {
            let fact = if exclusive {
                flick_ir::OwnershipFact::ExclusiveAllocation {
                    path: flick_ir::SubobjectPath::root(),
                }
            } else {
                flick_ir::OwnershipFact::ReadOnlyLoan {
                    path: flick_ir::SubobjectPath::root(),
                    parent_may_be_shared: true,
                }
            };
            self.borrow_evidence.push(flick_ir::OwnershipEvidence {
                version: flick_ir::OWNERSHIP_EVIDENCE_VERSION,
                item: self.current_item.clone(),
                fact,
                site: flick_ir::OwnershipSite::Storage {
                    op: StorageOp::Borrow {
                        region: region.to_owned(),
                    },
                    read_only: !exclusive,
                },
                required_capability: None,
            });
        }
    }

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
