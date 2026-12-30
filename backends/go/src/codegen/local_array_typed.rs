//! Calls of `Local.Array` that know the element type to be a number of a
//! fixed width or `Bool`: an element goes between its packed slot and Go's
//! own type and is never a `flickrt.Value` on the way. An index outside the
//! array is left to the function the program names, which takes any array.

use flick_ir::{Expr, ExprKind, IrType, Stage};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, OptPayload, OptRepr, Typed, unfold_head};
use super::layout::{Code, block, call, if_else, statement};
use super::list_get_match::DirectRead;
use super::list_ops_get::elem_value_box_fn;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ArrayFn {
    FromList,
    ToList,
    Get,
    GetOption,
    Set,
    TrySet,
}

/// A function of `Local.Array` on elements of the Go type `elem`.
#[derive(Clone, Copy)]
struct ArrayCall {
    f: ArrayFn,
    elem: Native,
}

impl ArrayCall {
    fn elem(self) -> GoType {
        GoType::Scalar(self.elem)
    }

    fn list(self) -> GoType {
        GoType::List(Box::new(self.elem()))
    }

    /// The Go types of the arguments; an array is a `flickrt.Value`.
    fn wants(self) -> Vec<Option<GoType>> {
        let int = Some(GoType::Scalar(Native::Int));
        match self.f {
            ArrayFn::FromList => vec![Some(self.list())],
            ArrayFn::ToList => vec![None],
            ArrayFn::Get | ArrayFn::GetOption => vec![None, int],
            ArrayFn::Set | ArrayFn::TrySet => vec![None, int, Some(self.elem())],
        }
    }
}

impl<'a> Gen<'a> {
    /// The call of `head` with `given` arguments, when they are all it takes
    /// and it is a function of `Local.Array` on packed elements.
    fn array_call(&self, head: &Expr, given: usize) -> Option<ArrayCall> {
        let head = match &head.kind {
            ExprKind::Dicts(inner, dicts) if dicts.is_empty() => inner,
            _ => head,
        };
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        if module != "Local.Array" || self.input.own_module(module).is_some() {
            return None;
        }
        let f = match name.as_str() {
            "from_list" => ArrayFn::FromList,
            "to_list" => ArrayFn::ToList,
            "get" => ArrayFn::Get,
            "get_option" => ArrayFn::GetOption,
            "set" => ArrayFn::Set,
            "try_set" => ArrayFn::TrySet,
            _ => return None,
        };
        // the first parameter is the array or the list of its elements
        let Some(IrType::Fun { param, .. }) = head.ty.as_deref() else {
            return None;
        };
        let decls = self.decls?;
        let IrType::Named { args, .. } = &*unfold_head(decls, param).ok()? else {
            return None;
        };
        let elem = Native::of_decls(self.input.lang, decls, args.first().map(|t| &**t))?;
        let c = ArrayCall { f, elem };
        let packed = !matches!(elem, Native::String | Native::BigInt);
        (packed && given == c.wants().len()).then_some(c)
    }

    pub(super) fn array_piped_arg_want(&self, head: &Expr, given: usize) -> Option<GoType> {
        self.array_call(head, given)?.wants().pop().flatten()
    }

    pub(super) fn array_call_result_ty(
        &self,
        e: &Expr,
        head: &Expr,
        given: usize,
    ) -> Option<GoType> {
        let c = self.array_call(head, given)?;
        match c.f {
            ArrayFn::FromList | ArrayFn::Set => None,
            ArrayFn::ToList => Some(c.list()),
            ArrayFn::Get => Some(c.elem()),
            ArrayFn::GetOption => self.opt_repr_of(e.ty.as_deref()).map(GoType::Opt),
            ArrayFn::TrySet => Some(GoType::Scalar(Native::Bool)),
        }
    }

    pub(super) fn try_typed_array_call(
        &mut self,
        e: &Expr,
        head: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let a = self.a;
        let c = self.array_call(head, args.len() + usize::from(piped.is_some()))?;
        let any = self.typed_head(head)?.func;
        let run = |g: &mut Self, code: Document<'a>, ty: Option<GoType>| {
            let code = code.into();
            Some(g.spill_typed(Typed { code, ty }))
        };
        match c.f {
            // a list that is not in Go's own type yet is packed by the runtime
            ArrayFn::FromList => {
                if self.actual_arg_or_piped_ty(0, args, piped)? != c.list() {
                    return None;
                }
                let values = self.array_values(c, args, piped);
                let array = call(a, "flickrt.LocalArrayFromGo", docs(&values));
                run(self, array, None)
            }
            ArrayFn::ToList => {
                let values = self.array_values(c, args, piped);
                let list = self.array_fn("LocalArrayToGo", c, &values);
                run(self, list, Some(c.list()))
            }
            ArrayFn::GetOption => {
                let repr = self.opt_repr_of(e.ty.as_deref())?;
                let values = self.array_values(c, args, piped);
                let read = self.array_fn("LocalArrayRead", c, &values);
                let option = match &repr {
                    OptRepr::BoolSentinel => call(a, "flickrt.PtrToOptBool", [read]),
                    OptRepr::Flag(OptPayload::Value) => {
                        let boxed = a.text(a.alloc_str(&elem_value_box_fn(&c.elem())));
                        call(a, "flickrt.PtrToOptValue", [read, boxed])
                    }
                    _ => call(a, "flickrt.PtrToOpt", [read]),
                };
                run(self, option, Some(GoType::Opt(repr)))
            }
            ArrayFn::Get => {
                let values = self.array_values(c, args, piped);
                let slot = self.array_slot(c, &values);
                let outside = [statement(a, self.array_call_any(any, &values))];
                self.emit(docvec![a, "if ", slot, " == nil ", block(a, outside)]);
                run(self, docvec![a, "*", slot], Some(c.elem()))
            }
            ArrayFn::Set => {
                let values = self.array_values(c, args, piped);
                let slot = self.array_slot(c, &values);
                let inside = [statement(a, docvec![a, "*", slot, " = ", values[2]])];
                let outside = [statement(a, self.array_call_any(any, &values))];
                self.emit(if_else(a, docvec![a, slot, " != nil"], inside, outside));
                Some(Typed {
                    code: self.unit(),
                    ty: None,
                })
            }
            ArrayFn::TrySet => {
                let values = self.array_values(c, args, piped);
                let slot = self.array_slot(c, &values);
                let done = self.temp();
                self.emit(docvec![a, "var ", done, " bool = ", slot, " != nil"]);
                self.emit_guard(done);
                let inside = [statement(a, docvec![a, "*", slot, " = ", values[2]])];
                let any = self.array_call_any(any, &values);
                let outside = [statement(a, docvec![a, done, " = ", any])];
                self.emit(if_else(a, docvec![a, done], inside, outside));
                Some(Typed {
                    code: self.code(done),
                    ty: Some(GoType::Scalar(Native::Bool)),
                })
            }
        }
    }

    /// `scrutinee` as a read of a packed element, for a match on whether
    /// there is one.
    pub(super) fn direct_array_read(&mut self, scrutinee: &Expr) -> Option<DirectRead<'a>> {
        let a = self.a;
        let (head, args) = scrutinee.spine();
        let c = self
            .array_call(head, args.len())
            .filter(|c| c.f == ArrayFn::GetOption)?;
        let values = self.array_values(c, &args, None);
        let slot = self.array_slot(c, &values);
        Some(DirectRead {
            cond: docvec![a, "(", slot, " != nil)"],
            read: docvec![a, "*", slot],
            elem_ty: Some(c.elem()),
            absent: Some(call(a, "flickrt.LocalArrayOutside", docs(&values))),
        })
    }

    /// The arguments, each a name or a literal, which code may repeat.
    fn array_values(
        &mut self,
        c: ArrayCall,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Vec<Code<'a>> {
        let wants = c.wants();
        let values = self.eval_list_args(args, piped, &wants);
        (values.into_iter().zip(wants))
            .map(|(code, ty)| self.spill_typed(Typed { code, ty }).code)
            .collect()
    }

    /// A variable with where the element at `values[1]` is, or `nil`.
    fn array_slot(&mut self, c: ArrayCall, values: &[Code<'a>]) -> &'a str {
        let slot = self.temp();
        let at = self.array_fn("LocalArraySlot", c, &values[..2]);
        let go = c.elem.go();
        self.emit(docvec![self.a, "var ", slot, " *", go, " = ", at]);
        slot
    }

    /// The function `name` of the runtime for elements of the type of `c`.
    fn array_fn(&self, name: &str, c: ArrayCall, values: &[Code<'a>]) -> Document<'a> {
        let f = self
            .a
            .alloc_str(&format!("flickrt.{name}[{}]", c.elem.go()));
        call(self.a, f, docs(values))
    }

    /// The call as it is for elements of any type.
    fn array_call_any(&self, f: &'a str, values: &[Code<'a>]) -> Document<'a> {
        let context = self.context();
        call(self.a, f, [context].into_iter().chain(docs(values)))
    }
}

fn docs<'a, 'c>(values: &'c [Code<'a>]) -> impl Iterator<Item = Document<'a>> + use<'a, 'c> {
    values.iter().map(|v| v.doc)
}
