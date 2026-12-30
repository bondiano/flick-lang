//! Reads and writes of a lent `BufferPool` slot and of an `Arena` buffer that
//! know the element type: the element goes between the arena's block and Go's
//! own type and is never a `flickrt.Value` on the way.

use flick_ir::{Expr, ExprKind, IrType, Stage};
use flick_pretty::docvec;

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, Typed};
use super::layout::{Code, call};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SlotFn {
    Read,
    Write,
    CopyOut,
}

#[derive(Clone, Copy)]
struct SlotCall {
    f: SlotFn,
    elem: Native,
    /// Whether the storage is the field of an `Arena.Buffer`.
    wrapped: bool,
}

impl SlotCall {
    /// The Go types of the arguments; the storage is a `flickrt.Value`.
    fn wants(self) -> Vec<Option<GoType>> {
        let int = Some(GoType::Scalar(Native::Int));
        match self.f {
            SlotFn::Read => vec![int, None],
            SlotFn::Write => vec![int, Some(GoType::Scalar(self.elem)), None],
            SlotFn::CopyOut => vec![None],
        }
    }
}

impl<'a> Gen<'a> {
    fn slot_call(&self, head: &Expr, given: usize) -> Option<SlotCall> {
        let head = match &head.kind {
            ExprKind::Dicts(inner, dicts) if dicts.is_empty() => inner,
            _ => head,
        };
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        let wrapped = module == "Arena";
        if !(wrapped || module == "BufferPool") || self.input.own_module(module).is_some() {
            return None;
        }
        let f = match name.as_str() {
            "read" => SlotFn::Read,
            "write" => SlotFn::Write,
            "copy_out" => SlotFn::CopyOut,
            _ => return None,
        };
        // the storage is the last parameter, and the element type its last argument
        let mut ty = head.ty.as_deref()?;
        for _ in 1..given {
            let IrType::Fun { result, .. } = ty else {
                return None;
            };
            ty = result;
        }
        let IrType::Fun { param, .. } = ty else {
            return None;
        };
        let IrType::Named { args, .. } = &**param else {
            return None;
        };
        let elem = Native::of_decls(self.input.lang, self.decls?, args.last().map(|t| &**t))?;
        let c = SlotCall { f, elem, wrapped };
        let fixed = matches!(
            elem,
            Native::UInt8
                | Native::UInt16
                | Native::UInt32
                | Native::Int
                | Native::Int64
                | Native::Float32
                | Native::Float
        );
        (fixed && given == c.wants().len()).then_some(c)
    }

    pub(super) fn slot_call_result_ty(&self, head: &Expr, given: usize) -> Option<GoType> {
        let c = self.slot_call(head, given)?;
        let elem = GoType::Scalar(c.elem);
        match c.f {
            SlotFn::Read => Some(elem),
            SlotFn::Write => None,
            SlotFn::CopyOut => Some(GoType::List(Box::new(elem))),
        }
    }

    pub(super) fn try_typed_slot_call(
        &mut self,
        head: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let a = self.a;
        let given = args.len() + usize::from(piped.is_some());
        let c = self.slot_call(head, given)?;
        let ty = self.slot_call_result_ty(head, given);
        let wants = c.wants();
        let values = self.eval_list_args(args, piped, &wants);
        // each argument runs before the access
        let values: Vec<Code<'a>> = (values.into_iter().zip(wants))
            .map(|(code, ty)| self.spill_typed(Typed { code, ty }).code)
            .collect();
        let storage = values.last()?.doc;
        let storage = if c.wrapped {
            docvec![a, "flickrt.Get(", storage, ", 0)"]
        } else {
            storage
        };
        let function = |name: &str| a.alloc_str(&format!("flickrt.{name}[{}]", c.elem.go()));
        if c.f == SlotFn::CopyOut {
            let code = call(a, function("ArenaToGo"), [storage]).into();
            return Some(self.spill_typed(Typed { code, ty }));
        }
        let slot = call(a, function("ArenaSlot"), [storage, values[0].doc]);
        if c.f == SlotFn::Read {
            // run here, before any later write
            let code = docvec![a, "*", slot].into();
            return Some(self.spill_typed(Typed { code, ty }));
        }
        self.emit(docvec![a, "*", slot, " = ", values[1]]);
        let code = self.unit();
        Some(Typed { code, ty })
    }
}
