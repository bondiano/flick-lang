//! Typed Go slice (`[]T`) emission for list literals, `++` / cons, and core
//! non-callback `"flick:rt"` list primitives.

use flick_ir::{Binding as IrBinding, Expr, ExprKind, IrType, ItemKind, Stage};
use flick_pretty::{Document, DocumentArena, docvec};

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, OptPayload, OptRepr, Typed, Want};
use super::layout::{Code, call, list};
use super::list_typed::{empty_list_doc, list_box_expr};

impl<'a> Gen<'a> {
    pub(super) fn list_elem_of(&self, ty: Option<&IrType>) -> Option<GoType> {
        match self.go_type_of(ty)? {
            GoType::List(elem) => Some(*elem),
            _ => None,
        }
    }

    pub(super) fn builtin_list_foreign(
        &self,
        module: &str,
        name: &str,
        depth: usize,
    ) -> Option<(&'a str, &'a str)> {
        if depth > 3
            || !matches!(
                module,
                "List"
                    | "List.Core"
                    | "List.Search"
                    | "List.Slicing"
                    | "List.Transform"
                    | "String"
                    | "String.Core"
                    | "Instances"
                    | "Std.Base"
                    | "NonEmpty"
            )
            || self.input.own_module(module).is_some()
        {
            return None;
        }
        let m = self
            .input
            .builtins
            .iter()
            .copied()
            .find(|m| m.name == module)?;
        for item in &m.items {
            match &item.kind {
                ItemKind::Foreign(f) if f.name == name && f.dicts == 0 => {
                    if let IrBinding::Module { from, name: export } = &f.binding
                        && matches!(from.as_str(), "flick:rt" | "flick:Array")
                    {
                        let export = if from == "flick:Array" {
                            canonical_array_export(export.as_str())
                        } else {
                            export.as_str()
                        };
                        return Some((from.as_str(), export));
                    }
                    return None;
                }
                ItemKind::Value {
                    name: item_name,
                    dicts,
                    body,
                    ..
                } if item_name == name && dicts.is_empty() => {
                    if let ExprKind::Global {
                        module: m2,
                        name: n2,
                        ..
                    } = &body.kind
                    {
                        return self.builtin_list_foreign(m2, n2, depth + 1);
                    }
                    return None;
                }
                _ => {}
            }
        }
        None
    }

    pub(super) fn list_literal_typed(
        &mut self,
        e: &Expr,
        items: &[Expr],
        want: Want<'_>,
    ) -> Typed<'a> {
        let a = self.a;
        let elem = match want {
            Want::Value | Want::Exact(_) => match want {
                Want::Exact(GoType::List(elem)) => Some((**elem).clone()),
                _ => None,
            },
            Want::Any => self.list_elem_of(e.ty.as_deref()),
        };
        let Some(elem_ty) = elem else {
            let refs: Vec<&Expr> = items.iter().collect();
            let docs = self.ordered(&refs).into_iter().map(|v| v.doc);
            return Typed {
                code: list(a, "[]flickrt.Value{", docs, "}").into(),
                ty: None,
            };
        };
        self.register_go_type(&elem_ty);
        if items.is_empty() {
            return Typed {
                code: empty_list_doc(a, &elem_ty),
                ty: Some(GoType::List(Box::new(elem_ty))),
            };
        }
        let refs: Vec<&Expr> = items.iter().collect();
        let wants: Vec<Option<GoType>> = vec![Some(elem_ty.clone()); items.len()];
        let docs = self.ordered_into(&refs, &wants).into_iter().map(|v| v.doc);
        let go_elem = a.alloc_str(&elem_ty.go_type());
        Typed {
            code: list(a, docvec![a, "[]", go_elem, "{"], docs, "}").into(),
            ty: Some(GoType::List(Box::new(elem_ty))),
        }
    }

    pub(super) fn list_concat_typed(&mut self, lhs: &Expr, rhs: &Expr) -> Option<Typed<'a>> {
        let elem = self
            .list_elem_of(lhs.ty.as_deref())
            .or_else(|| self.list_elem_of(rhs.ty.as_deref()))
            .or_else(|| match self.predict_go_type(lhs, &[]) {
                Some(GoType::List(e)) => Some(*e),
                _ => None,
            })
            .or_else(|| match self.predict_go_type(rhs, &[]) {
                Some(GoType::List(e)) => Some(*e),
                _ => None,
            })?;
        self.register_go_type(&elem);
        let a = self.a;
        let list_gt = GoType::List(Box::new(elem.clone()));
        if let ExprKind::List(items) = &lhs.kind
            && items.len() == 1
        {
            let go = self.ordered_into(&[&items[0], rhs], &[Some(elem), Some(list_gt.clone())]);
            return Some(Typed {
                code: Code::call(call(a, "flickrt.ListConsSlice", [go[0].doc, go[1].doc])),
                ty: Some(list_gt),
            });
        }
        if let ExprKind::List(items) = &rhs.kind
            && items.len() == 1
        {
            let go = self.ordered_into(&[lhs, &items[0]], &[Some(list_gt.clone()), Some(elem)]);
            return Some(Typed {
                code: Code::call(call(a, "flickrt.ListAppendSlice", [go[1].doc, go[0].doc])),
                ty: Some(list_gt),
            });
        }
        let go = self.ordered_into(&[lhs, rhs], &[Some(list_gt.clone()), Some(list_gt.clone())]);
        Some(Typed {
            code: Code::call(call(a, "flickrt.ListConcatSlice", [go[0].doc, go[1].doc])),
            ty: Some(list_gt),
        })
    }

    pub(super) fn list_piped_arg_want(
        &self,
        head: &Expr,
        total_args: usize,
        piped_arg: &Expr,
    ) -> Option<GoType> {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        let (from, export) = self.builtin_list_foreign(module, name, 0)?;
        if list_op_arity(from, export)? != total_args {
            return None;
        }
        if (from, export) == ("flick:rt", "listRange") {
            return Some(GoType::Scalar(Native::Int));
        }
        if matches!(
            (from, export),
            ("flick:Array", "join") | ("flick:rt", "stringJoin")
        ) {
            return Some(GoType::List(Box::new(GoType::Scalar(Native::String))));
        }
        self.predict_go_type(piped_arg, &[])
            .or_else(|| self.go_type_of(piped_arg.ty.as_deref()))
            .filter(|gt| matches!(gt, GoType::List(_)))
    }

    pub(super) fn list_call_result_ty(
        &self,
        e: &Expr,
        head: &Expr,
        total_args: usize,
        last_arg: Option<&Expr>,
        extra: &[(&str, Option<GoType>)],
    ) -> Option<GoType> {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        let (from, export) = self.builtin_list_foreign(module, name, 0)?;
        if list_op_arity(from, export)? != total_args {
            return None;
        }
        if (from, export) == ("flick:rt", "listRange") {
            return Some(GoType::List(Box::new(GoType::Scalar(Native::Int))));
        }
        let has_typed_list = last_arg
            .and_then(|la| {
                self.predict_go_type(la, extra)
                    .or_else(|| self.go_type_of(la.ty.as_deref()))
            })
            .is_some_and(|gt| matches!(gt, GoType::List(_)))
            || matches!(self.go_type_of(e.ty.as_deref()), Some(GoType::List(_)));
        has_typed_list
            .then(|| self.go_type_of(e.ty.as_deref()))
            .flatten()
    }

    pub(super) fn try_typed_list_call(
        &mut self,
        e: &Expr,
        head: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        if args.iter().any(|(_, s)| *s != Stage::Pure)
            || piped.is_some_and(|(_, s)| *s != Stage::Pure)
        {
            return None;
        }
        let (from, export) = self.builtin_list_foreign(module, name, 0)?;
        if list_op_arity(from, export)? != args.len() + usize::from(piped.is_some()) {
            return None;
        }
        if is_callback_list_op(from, export) {
            return self.try_callback_list_call(e, from, export, args, piped);
        }
        self.try_plain_list_call(e, from, export, args, piped)
    }

    pub(super) fn eval_list_args(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        wants: &[Option<GoType>],
    ) -> Vec<Code<'a>> {
        let exprs: Vec<&Expr> = args.iter().map(|(x, _)| *x).collect();
        let mut out = self.ordered_into(&exprs, &wants[..exprs.len()]);
        if let Some((p_val, _)) = piped {
            let p_want = wants.get(exprs.len()).and_then(Option::as_ref);
            out.push(self.coerce(p_val.clone(), p_want));
        }
        out
    }

    pub(super) fn arg_expr_or_piped_ty<'b>(
        &self,
        idx: usize,
        args: &[(&'b Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<GoType> {
        if let Some((ex, _)) = args.get(idx) {
            self.predict_go_type(ex, &[])
                .or_else(|| self.go_type_of(ex.ty.as_deref()))
        } else if idx == args.len() {
            piped?.0.ty.clone()
        } else {
            None
        }
    }

    fn try_plain_list_call(
        &mut self,
        e: &Expr,
        from: &str,
        export: &str,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let a = self.a;
        let res_gt = self.go_type_of(e.ty.as_deref());
        match (from, export) {
            ("flick:rt", "listRange") => {
                let int_gt = Some(GoType::Scalar(Native::Int));
                let v = self.eval_list_args(args, piped, &[int_gt.clone(), int_gt]);
                Some(Typed {
                    code: Code::call(call(a, "flickrt.ListRangeSlice", [v[0].doc, v[1].doc])),
                    ty: Some(GoType::List(Box::new(GoType::Scalar(Native::Int)))),
                })
            }
            ("flick:rt", "listSingleton") => {
                let Some(GoType::List(elem)) = res_gt else {
                    return None;
                };
                self.register_go_type(&elem);
                let v = self.eval_list_args(args, piped, &[Some((*elem).clone())]);
                let ty_s = a.alloc_str(&elem.go_type());
                Some(Typed {
                    code: docvec![a, "[]", ty_s, "{", v[0].doc, "}"].into(),
                    ty: Some(GoType::List(elem)),
                })
            }
            ("flick:rt", "listRepeat") => {
                let Some(GoType::List(elem)) = res_gt else {
                    return None;
                };
                self.register_go_type(&elem);
                let v = self.eval_list_args(
                    args,
                    piped,
                    &[Some(GoType::Scalar(Native::Int)), Some((*elem).clone())],
                );
                Some(Typed {
                    code: Code::call(call(a, "flickrt.ListRepeatSlice", [v[0].doc, v[1].doc])),
                    ty: Some(GoType::List(elem)),
                })
            }
            ("flick:rt", "listLength") => {
                let GoType::List(elem) = self.arg_expr_or_piped_ty(0, args, piped)? else {
                    return None;
                };
                let v = self.eval_list_args(args, piped, &[Some(GoType::List(elem))]);
                Some(Typed {
                    code: Code::call(call(a, "int32", [call(a, "len", [v[0].doc])])),
                    ty: Some(GoType::Scalar(Native::Int)),
                })
            }
            ("flick:rt", "listReverse") => {
                let list_gt @ GoType::List(_) =
                    self.arg_expr_or_piped_ty(0, args, piped).or(res_gt)?
                else {
                    return None;
                };
                self.register_go_type(&list_gt);
                let v = self.eval_list_args(args, piped, &[Some(list_gt.clone())]);
                Some(Typed {
                    code: Code::call(call(a, "flickrt.ListReverseSlice", [v[0].doc])),
                    ty: Some(list_gt),
                })
            }
            ("flick:rt", "listConcat") => {
                let Some(GoType::List(elem)) = res_gt else {
                    return None;
                };
                let out_gt = GoType::List(elem.clone());
                self.register_go_type(&out_gt);
                let nested = GoType::List(Box::new(GoType::List(elem)));
                let v = self.eval_list_args(args, piped, &[Some(nested)]);
                Some(Typed {
                    code: Code::call(call(a, "flickrt.ListConcatAllSlice", [v[0].doc])),
                    ty: Some(out_gt),
                })
            }
            _ => self.try_more_plain_list_op(e, from, export, args, piped),
        }
    }
}

pub(super) fn emit_get_opt<'a>(
    a: &'a DocumentArena<'a>,
    idx: Document<'a>,
    xs: Document<'a>,
    elem: &GoType,
    repr: &OptRepr,
) -> Code<'a> {
    match repr {
        OptRepr::BoolSentinel => Code::call(call(a, "flickrt.ListGetBool", [idx, xs])),
        OptRepr::Flag(_) => slice_opt(a, call(a, "flickrt.ListGetOpt", [idx, xs]), elem, repr),
        OptRepr::RefSentinel => {
            let box_fn = elem_value_box_fn(elem);
            Code::call(call(
                a,
                "flickrt.ListGetRef",
                [idx, xs, a.text(a.alloc_str(&box_fn))],
            ))
        }
    }
}

/// `opt`, the `Opt[T]` a slice helper returns for an element of type `elem`,
/// in the representation `repr`. An `Option` of a scalar without a typed
/// payload of its own, such as `Int64`, holds the boxed element instead.
pub(super) fn slice_opt<'a>(
    a: &'a DocumentArena<'a>,
    opt: Document<'a>,
    elem: &GoType,
    repr: &OptRepr,
) -> Code<'a> {
    let OptRepr::Flag(OptPayload::Value) = repr else {
        return Code::call(opt);
    };
    let box_fn = a.text(a.alloc_str(&elem_value_box_fn(elem)));
    // `OptFlagMap` returns an unnamed struct of `Opt`'s layout; convert it back.
    let boxed = call(a, "flickrt.OptFlagMap", [opt, box_fn]);
    Code::call(call(a, "flickrt.Opt[flickrt.Value]", [boxed]))
}

pub(super) fn elem_value_box_fn(elem: &GoType) -> String {
    match elem {
        GoType::Scalar(_) | GoType::Record(_) => {
            format!("func(v {}) flickrt.Value {{ return v }}", elem.go_type())
        }
        GoType::Ordering => "flickrt.BoxOrdering".to_owned(),
        GoType::Adt(a) => a.box_fn(),
        GoType::Tuple(t) => t.box_fn(),
        GoType::Opt(r) => format!(
            "func(v {}) flickrt.Value {{ return {} }}",
            r.go_type(),
            super::slot_opt_ops::opt_box_expr("v", r)
        ),
        GoType::List(inner) => format!(
            "func(v {}) flickrt.Value {{ return {} }}",
            elem.go_type(),
            list_box_expr("v", inner)
        ),
    }
}

fn canonical_array_export(export: &str) -> &str {
    match export {
        "flickAppend" => "append",
        "flickAppendAll" => "appendAll",
        "flickTakeRight" => "takeRight",
        "flickDropRight" => "dropRight",
        "flickSplitAt" => "splitAt",
        "flickIntersperse" => "intersperse",
        "flickChunksOf" => "chunksOf",
        "flickSplit" => "split",
        "flickWindow" => "window",
        "flickRemove" => "remove",
        "flickRotate" => "rotate",
        "flickJoin" => "join",
        "flickCountBy" => "countBy",
        "flickFindLast" => "findLast",
        "flickFindLastIndex" => "findLastIndex",
        "flickTakeWhile" => "takeWhile",
        "flickDropWhile" => "dropWhile",
        "flickSpan" => "span",
        "flickPad" => "pad",
        "flickZipWith" => "zipWith",
        "flickMapAccum" => "mapAccum",
        other => other,
    }
}

pub(super) fn list_op_arity(from: &str, export: &str) -> Option<usize> {
    match (from, export) {
        (
            "flick:rt",
            "listSingleton" | "listLength" | "listReverse" | "listConcat" | "listUnzip",
        )
        | ("flick:Array", "tail" | "init") => Some(1),
        (
            "flick:rt",
            "listRange" | "listRepeat" | "listInitialize" | "listGet" | "listTake" | "listDrop"
            | "listZip" | "listMap" | "listMapIndexed" | "listFilter" | "listFilterMap"
            | "listFlatMap" | "listFind" | "listFindIndex" | "listAny" | "listAll"
            | "listPartition" | "listSortBy" | "listHash" | "listShow" | "stringJoin",
        )
        | (
            "flick:Array",
            "append" | "appendAll" | "takeRight" | "dropRight" | "splitAt" | "intersperse"
            | "chunksOf" | "split" | "window" | "remove" | "rotate" | "join" | "filter" | "countBy"
            | "findLast" | "findLastIndex" | "takeWhile" | "dropWhile" | "span",
        ) => Some(2),
        (
            "flick:rt",
            "listSet" | "listSlice" | "listFold" | "listFoldRight" | "listEquals" | "listCompare",
        )
        | ("flick:Array", "pad" | "zipWith" | "mapAccum") => Some(3),
        _ => None,
    }
}

fn is_callback_list_op(from: &str, export: &str) -> bool {
    matches!(
        (from, export),
        (
            "flick:rt",
            "listInitialize"
                | "listMap"
                | "listMapIndexed"
                | "listFilter"
                | "listFilterMap"
                | "listFlatMap"
                | "listFold"
                | "listFoldRight"
                | "listFind"
                | "listFindIndex"
                | "listAny"
                | "listAll"
                | "listPartition"
                | "listSortBy"
                | "listEquals"
                | "listCompare"
                | "listHash"
                | "listShow"
        ) | (
            "flick:Array",
            "filter"
                | "countBy"
                | "findLast"
                | "findLastIndex"
                | "takeWhile"
                | "dropWhile"
                | "span"
                | "zipWith"
                | "mapAccum"
        )
    )
}
