use flick_ir::{
    AtomicAccess, Handled, Handler, OpArm, OpClass, StorageExpr, StorageOp, StorageOrder,
    StorageOwner,
};

use super::{Encoder, count, list, node, position_scoped};
use crate::ir::identity::cbor::CborValue;

fn property(p: &flick_ir::MemoryProperty) -> CborValue {
    use flick_ir::{ByteOrder, DeviceDirection, MemoryPlace, MemoryProperty as P};
    match p {
        P::Readable => node(0, []),
        P::Writable => node(1, []),
        P::Location(place) => node(
            2,
            [CborValue::Unsigned(match place {
                MemoryPlace::Managed => 0,
                MemoryPlace::LinearMemory => 1,
                MemoryPlace::InternalRam => 2,
                MemoryPlace::ExternalRam => 3,
                MemoryPlace::ReadOnlyFlash => 4,
                MemoryPlace::HostStack => 5,
                MemoryPlace::VmFrame => 6,
            })],
        ),
        P::Alignment(n) => node(3, [CborValue::Unsigned(u64::from(*n))]),
        P::Layout {
            width,
            stride,
            order,
        } => node(
            4,
            [
                CborValue::from(*width),
                CborValue::Unsigned(u64::from(*stride)),
                CborValue::Unsigned(u64::from(*order == ByteOrder::Big)),
            ],
        ),
        P::Device { name, direction } => node(
            5,
            [
                name.as_str().into(),
                CborValue::Unsigned(u64::from(*direction == DeviceDirection::FromDevice)),
            ],
        ),
        P::NoAlloc => node(6, []),
    }
}

fn op_class(class: OpClass) -> CborValue {
    match class {
        OpClass::Tail => CborValue::Unsigned(0),
        OpClass::Abort => CborValue::Unsigned(1),
        OpClass::Control => CborValue::Unsigned(2),
    }
}

fn storage_order(order: StorageOrder) -> CborValue {
    match order {
        StorageOrder::Relaxed => CborValue::Unsigned(0),
        StorageOrder::Acquire => CborValue::Unsigned(1),
        StorageOrder::Release => CborValue::Unsigned(2),
        StorageOrder::AcqRel => CborValue::Unsigned(3),
        StorageOrder::SeqCst => CborValue::Unsigned(4),
    }
}

fn atomic_access(access: AtomicAccess) -> CborValue {
    match access {
        AtomicAccess::Load(order) => node(0, [storage_order(order)]),
        AtomicAccess::Store(order) => node(1, [storage_order(order)]),
        AtomicAccess::FetchAdd(order) => node(2, [storage_order(order)]),
        AtomicAccess::CompareExchange { success, failure } => {
            node(3, [storage_order(success), storage_order(failure)])
        }
        AtomicAccess::Observe(order) => node(4, [storage_order(order)]),
        AtomicAccess::Publish(order) => node(5, [storage_order(order)]),
        AtomicAccess::ComparePublish { success, failure } => {
            node(6, [storage_order(success), storage_order(failure)])
        }
    }
}

impl Encoder<'_> {
    fn storage_owner(&self, owner: &StorageOwner) -> Option<CborValue> {
        Some(match owner {
            StorageOwner::Local(region) => {
                let (index, _) = position_scoped(&self.regions, region)?;
                node(0, [CborValue::Unsigned(index)])
            }
            StorageOwner::Confined => node(1, []),
            StorageOwner::Exclusive => node(2, []),
            StorageOwner::Shared => node(3, []),
        })
    }

    pub(super) fn storage(&mut self, storage: &StorageExpr) -> Option<CborValue> {
        match &storage.op {
            StorageOp::Region { region } => {
                let [body] = storage.operands.as_slice() else {
                    return None;
                };
                let seq = self.fresh_seq();
                let encoded = self.with_region(region, seq, |this| this.expr(body))?;
                Some(node(42, [node(0, []), CborValue::Array(vec![encoded])]))
            }
            StorageOp::RegionParam { region } => {
                let [body] = storage.operands.as_slice() else {
                    return None;
                };
                let (linked, seq) = match position_scoped(&self.type_vars, region) {
                    Some((index, seq)) => (CborValue::Unsigned(index), seq),
                    None => (CborValue::Null, self.fresh_seq()),
                };
                let encoded = self.with_region(region, seq, |this| this.expr(body))?;
                Some(node(
                    42,
                    [node(1, [linked]), CborValue::Array(vec![encoded])],
                ))
            }
            StorageOp::Borrow { region } => {
                let [receiver, callback] = storage.operands.as_slice() else {
                    return None;
                };
                let recv = self.expr(receiver)?;
                let seq = self.fresh_seq();
                let cb = self.with_region(region, seq, |this| this.expr(callback))?;
                Some(node(42, [node(12, []), CborValue::Array(vec![recv, cb])]))
            }
            op => {
                storage.validate_memory().ok()?;
                let mut op_cbor = self.storage_op(op)?;
                if let Some(contract) = &storage.evidence {
                    // The validated operation already includes its owner and
                    // uniquely determines the range. Keep old identities for
                    // instructions without obligations.
                    op_cbor = node(
                        15,
                        [
                            op_cbor,
                            CborValue::from(contract.version),
                            list(&contract.required, |p| Some(property(p)))?,
                            list(&contract.preferred, |p| Some(property(p)))?,
                        ],
                    );
                }
                let operands = list(&storage.operands, |e| self.expr(e))?;
                Some(node(42, [op_cbor, operands]))
            }
        }
    }

    fn storage_op(&self, op: &StorageOp) -> Option<CborValue> {
        Some(match op {
            StorageOp::Alloc { owner, labels } => node(
                2,
                [
                    self.storage_owner(owner)?,
                    list(labels, |label| Some(label.as_str().into()))?,
                ],
            ),
            StorageOp::Load { owner, field } => {
                node(3, [self.storage_owner(owner)?, field.as_str().into()])
            }
            StorageOp::Store { owner, field } => {
                node(4, [self.storage_owner(owner)?, field.as_str().into()])
            }
            StorageOp::Transfer => node(5, []),
            StorageOp::AtOnce => node(6, []),
            StorageOp::ArrayMake { owner } => node(7, [self.storage_owner(owner)?]),
            StorageOp::ArrayFromList { owner } => node(8, [self.storage_owner(owner)?]),
            StorageOp::ArrayLength => node(9, []),
            StorageOp::ArrayLoad { owner } => node(10, [self.storage_owner(owner)?]),
            StorageOp::ArrayStore { owner } => node(11, [self.storage_owner(owner)?]),
            StorageOp::ArrayToList { owner } => node(13, [self.storage_owner(owner)?]),
            StorageOp::SlotLength => node(15, []),
            StorageOp::SlotLoad { owner } => node(16, [self.storage_owner(owner)?]),
            StorageOp::SlotStore { owner } => node(17, [self.storage_owner(owner)?]),
            StorageOp::SlotToList { owner } => node(18, [self.storage_owner(owner)?]),
            StorageOp::StackBufferMake {
                owner,
                elem_width,
                align,
                count,
            } => node(
                19,
                [
                    self.storage_owner(owner)?,
                    CborValue::from(*elem_width),
                    CborValue::Unsigned(u64::from(*align)),
                    CborValue::Unsigned(u64::from(*count)),
                ],
            ),
            StorageOp::StackBufferLength => node(20, []),
            StorageOp::StackBufferLoad { owner } => node(21, [self.storage_owner(owner)?]),
            StorageOp::StackBufferStore { owner } => node(22, [self.storage_owner(owner)?]),
            StorageOp::StackBufferCopyOut { owner } => node(23, [self.storage_owner(owner)?]),
            StorageOp::StackBufferAddr { owner } => node(24, [self.storage_owner(owner)?]),
            StorageOp::Atomic {
                owner,
                field,
                access,
            } => node(
                14,
                [
                    self.storage_owner(owner)?,
                    field.as_str().into(),
                    atomic_access(*access),
                ],
            ),
            StorageOp::Region { .. } | StorageOp::RegionParam { .. } | StorageOp::Borrow { .. } => {
                return None;
            }
        })
    }

    fn op_arm(&mut self, op: &OpArm) -> Option<CborValue> {
        Some(CborValue::Array(vec![
            op.name.as_str().into(),
            op_class(op.class),
            count(op.dicts)?,
            count(op.arity)?,
            op.covers.into(),
            self.expr(&op.function)?,
        ]))
    }

    fn handled(&mut self, handled: &Handled) -> Option<CborValue> {
        Some(CborValue::Array(vec![
            self.service_symbol(&handled.effect)?,
            handled.record.into(),
            list(&handled.operations, |op| self.op_arm(op))?,
        ]))
    }

    pub(super) fn handler(&mut self, handler: &Handler) -> Option<CborValue> {
        Some(node(
            40,
            [
                list(&handler.effects, |h| self.handled(h))?,
                self.expr(&handler.body)?,
                handler
                    .ret
                    .as_ref()
                    .map_or(Some(CborValue::Null), |ret| self.expr(ret))?,
                list(&handler.errors, |arm| self.arm(arm))?,
            ],
        ))
    }
}
