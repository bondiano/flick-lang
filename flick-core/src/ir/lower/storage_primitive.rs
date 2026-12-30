//! The primitives of local arrays and lent pool slots. A `foreign` binding of the reserved
//! module `flick:storage` stands for one storage operation: its value is a
//! function over that operation, which every backend runs as an instruction
//! of its own, so a call and a first-class use mean the same.

use std::mem;

use flick_ir::{
    Expr, ExprKind, Foreign, IrType, Item, ItemKind, MemoryEvidence, MemoryPlace, MemoryProperty,
    Param, Pat, Stage, Stmt, StorageExpr, StorageOp, StorageOwner, TypeRef,
};

use super::Lower;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::types::{StackBufferCallKind, StackBufferSite};

/// The region every primitive of `Local.Array`, `BufferPool` and `Buffer.Stack`
/// names in its signature.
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
        "stackBufferLength" => StorageOp::StackBufferLength,
        "stackBufferLoad" => StorageOp::StackBufferLoad { owner: owner() },
        "stackBufferStore" => StorageOp::StackBufferStore { owner: owner() },
        "stackBufferCopyOut" => StorageOp::StackBufferCopyOut { owner: owner() },
        "stackBufferAddr" => StorageOp::StackBufferAddr { owner: owner() },
        _ => return None,
    })
}

fn stack_evidence(
    op: &StorageOp,
    align: Option<u32>,
    no_alloc: bool,
) -> Option<Box<MemoryEvidence>> {
    let mut ev = MemoryEvidence::access(op)?;
    ev.required
        .push(MemoryProperty::Location(MemoryPlace::HostStack));
    if let Some(a) = align {
        ev.required.push(MemoryProperty::Alignment(a));
    }
    if no_alloc {
        ev.required.push(MemoryProperty::NoAlloc);
    }
    Some(Box::new(ev))
}

fn stack_make_expr(
    site: &StackBufferSite,
    region: String,
    fill: Expr,
    span: Span,
    ty: Option<TypeRef>,
) -> Expr {
    let op = StorageOp::StackBufferMake {
        owner: StorageOwner::Local(region),
        elem_width: site.elem_width,
        align: site.align,
        count: site.count,
    };
    let evidence = stack_evidence(&op, Some(site.align), true);
    Expr::with_ty(
        ExprKind::Storage(Box::new(StorageExpr {
            evidence,
            op,
            operands: vec![fill],
        })),
        span,
        ty,
    )
}

/// The parameters of `foreign` with their stages, and its result. The browser
/// compiler lowers without types, so there only the stages tell the parameters.
fn arrows(foreign: &Foreign) -> (Vec<(Option<TypeRef>, Stage)>, Option<TypeRef>) {
    if foreign.ty.is_none() {
        // a storage operation never suspends, so an effectful arrow is `Sync`
        let stage = |&effectful| if effectful { Stage::Sync } else { Stage::Pure };
        let params = foreign.stages.iter().map(|s| (None, stage(s))).collect();
        return (params, None);
    }
    let mut params = Vec::new();
    let mut ty = foreign.ty.clone();
    while let Some(IrType::Fun {
        param,
        stage,
        result,
    }) = ty.as_deref()
    {
        params.push((Some(param.clone()), *stage));
        ty = Some(result.clone());
    }
    (params, ty)
}

impl Lower<'_> {
    /// Lowers a verified `Buffer.Stack.{make,with_buffer,with_budget}` call into
    /// `StorageOp::StackBufferMake` carrying `HostStack` + `Alignment` + `NoAlloc` evidence (`#2038`).
    pub(super) fn lower_stack_buffer_call(
        &mut self,
        start: u32,
        args: &[&Node],
    ) -> Option<(Expr, usize)> {
        let mut found = None;
        for arity in [2usize, 3, 4] {
            if args.len() >= arity {
                let key = (start, args[arity - 1].range().1);
                if let Some(site) = self.typing.stack_buffers.get(&key).cloned() {
                    found = Some((key, arity, site));
                    break;
                }
            }
        }
        let (key, arity, site) = found?;
        let span = Span::new(self.file, key.0, key.1);
        let res_ty = self.ir_type(key);
        match site.kind {
            StackBufferCallKind::Make => {
                let fill = self.argument(args[1]);
                let region = site.region.clone().unwrap_or_else(|| REGION.to_owned());
                let expr = stack_make_expr(&site, region, fill, span, res_ty);
                Some((self.within(key, expr), arity))
            }
            StackBufferCallKind::WithBuffer | StackBufferCallKind::WithBudget => {
                let (fill_idx, body_idx) = if site.kind == StackBufferCallKind::WithBuffer {
                    (1, 2)
                } else {
                    (2, 3)
                };
                let fill = self.argument(args[fill_idx]);
                let cb = self.argument(args[body_idx]);
                let scoped = self.lower_stack_with_block(&site, fill, cb, span, res_ty);
                Some((self.within(key, scoped), arity))
            }
        }
    }

    fn lower_stack_with_block(
        &mut self,
        site: &StackBufferSite,
        fill: Expr,
        mut cb: Expr,
        span: Span,
        res_ty: Option<TypeRef>,
    ) -> Expr {
        let (buf_ty, cb_stage) = match cb.ty.as_deref() {
            Some(IrType::Fun { stage, param, .. }) => (Some(param.clone()), *stage),
            _ => (None, Stage::Sync),
        };
        let is_unary_lambda =
            matches!(&cb.kind, ExprKind::Lambda { params, .. } if params.len() == 1);
        let (region, block) = if is_unary_lambda {
            let ExprKind::Lambda {
                mut params,
                mut body,
            } = mem::replace(&mut cb.kind, ExprKind::Tuple(Vec::new()))
            else {
                unreachable!();
            };
            let param = params.remove(0);
            let is_region_param = matches!(
                &body.kind,
                ExprKind::Storage(st)
                    if matches!(st.op, StorageOp::RegionParam { .. }) && st.operands.len() == 1
            );
            let (region, tail) = if is_region_param {
                let ExprKind::Storage(mut st) =
                    mem::replace(&mut body.kind, ExprKind::Tuple(Vec::new()))
                else {
                    unreachable!();
                };
                let StorageOp::RegionParam { region } = st.op else {
                    unreachable!();
                };
                (region, Box::new(st.operands.remove(0)))
            } else {
                (self.hidden("$stack"), body)
            };
            let make_expr = stack_make_expr(site, region.clone(), fill, span, buf_ty);
            let blk = Expr::with_ty(
                ExprKind::Block(
                    vec![Stmt::Let {
                        pat: param.pat,
                        binder_types: Vec::new(),
                        value: make_expr,
                    }],
                    tail,
                ),
                span,
                res_ty.clone(),
            );
            (region, blk)
        } else {
            let region = self.hidden("$stack");
            let buf_name = self.hidden("$sbuf");
            let make_expr = stack_make_expr(site, region.clone(), fill, span, buf_ty.clone());
            let call_expr = Expr::with_ty(
                ExprKind::App {
                    func: Box::new(cb),
                    arg: Box::new(Expr::with_ty(
                        ExprKind::Local(buf_name.clone()),
                        span,
                        buf_ty,
                    )),
                    stage: cb_stage,
                    arg_first: false,
                },
                span,
                res_ty.clone(),
            );
            let blk = Expr::with_ty(
                ExprKind::Block(
                    vec![Stmt::Let {
                        pat: Pat::Bind(buf_name),
                        binder_types: Vec::new(),
                        value: make_expr,
                    }],
                    Box::new(call_expr),
                ),
                span,
                res_ty.clone(),
            );
            (region, blk)
        };
        Expr::with_ty(
            ExprKind::Storage(Box::new(StorageExpr {
                evidence: None,
                op: StorageOp::Region { region },
                operands: vec![block],
            })),
            span,
            res_ty,
        )
    }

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
        let (arrows, ty) = arrows(foreign);
        let params: Vec<_> = (arrows.into_iter())
            .map(|(param, stage)| (self.hidden("$arg"), param, stage))
            .collect();
        let operands = (params.iter())
            .map(|(name, param, _)| {
                Expr::with_ty(ExprKind::Local(name.clone()), span, param.clone())
            })
            .collect();
        let local = params.last().is_some_and(|(_, _, s)| *s != Stage::Pure);
        let evidence = if op.is_stack_buffer() {
            let no_alloc = !matches!(op, StorageOp::StackBufferCopyOut { .. });
            stack_evidence(&op, None, no_alloc)
        } else {
            MemoryEvidence::access(&op).map(Box::new)
        };
        let mut body = Expr::with_ty(
            ExprKind::Storage(Box::new(StorageExpr {
                evidence,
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
        // one function of all its operands: a call that gives them all makes
        // no closure on the way
        let params = (params.into_iter())
            .map(|(name, ty, stage)| Param {
                pat: Pat::Bind(name),
                stage,
                ty,
                binder_types: Vec::new(),
            })
            .collect();
        let body = Expr::new(
            ExprKind::Lambda {
                params,
                body: Box::new(body),
            },
            span,
        );
        items.push(Item {
            kind: ItemKind::Value {
                name: foreign.name.clone(),
                type_params: foreign.type_params.clone(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: foreign.ty.clone(),
                inline: None,
                optimize: None,
                body,
            },
            span,
        });
        true
    }
}

#[cfg(test)]
mod tests {
    use flick_ir::{Adapter, Binding, ForeignMode};

    use super::*;
    use crate::ir::builtins::builtin_modules;

    /// The browser compiler has no types to count the parameters by.
    #[test]
    fn a_primitive_takes_the_same_parameters_without_its_type() {
        let mut seen = 0;
        for item in builtin_modules().iter().flat_map(|m| &m.items) {
            let ItemKind::Value { name, ty, body, .. } = &item.kind else {
                continue;
            };
            let mut stages = Vec::new();
            let mut inner: &Expr = body;
            while let ExprKind::Lambda { params, body } = &inner.kind {
                stages.extend(params.iter().map(|p| p.stage));
                inner = body;
            }
            if let ExprKind::Storage(region) = &inner.kind
                && matches!(region.op, StorageOp::RegionParam { .. })
            {
                inner = &region.operands[0];
            }
            let ExprKind::Storage(storage) = &inner.kind else {
                continue;
            };
            let length = matches!(
                storage.op,
                StorageOp::ArrayLength | StorageOp::SlotLength | StorageOp::StackBufferLength
            );
            if stages.is_empty() || !(length || storage.evidence.is_some()) {
                continue;
            }
            let typed = Foreign {
                name: name.clone(),
                source_name: None,
                mode: ForeignMode::Pure,
                binding: Binding::Global {
                    name: String::new(),
                },
                stages: stages.iter().map(|s| *s != Stage::Pure).collect(),
                dicts: 0,
                arity: stages.len(),
                adapter: Adapter::default(),
                catch: None,
                type_params: Vec::new(),
                ty: ty.clone(),
            };
            let bare = Foreign {
                ty: None,
                ..typed.clone()
            };
            let stages_of = |f| arrows(f).0.into_iter().map(|(_, s)| s).collect::<Vec<_>>();
            assert_eq!(stages_of(&bare), stages_of(&typed), "{name}");
            assert_eq!(stages_of(&bare).len(), storage.operands.len(), "{name}");
            seen += 1;
        }
        // `Buffer.Range.Core` binds two of the slot's again; `Buffer.Stack` adds five
        assert_eq!(seen, 17, "the primitives `primitive` names");
    }
}
