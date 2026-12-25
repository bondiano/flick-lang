//! Release-mode Go call-site lowering and local schema/codec tracking for
//! compiled typed `schema_json.go` helpers.

use std::collections::HashMap;

use flick_ir::{Expr, ExprKind, IrType, Stage};
use flick_pretty::docvec;

use super::arith::Native;
use super::go_type::{GoType, Typed};
use super::layout::{Code, StmtItem, call, if_else, statement};
use super::local_fun::LocalFunc;
use super::schema_plan::{SchemaJsonOps, SchemaPlan};
use super::schema_resolve::{global_call, strip_trivial_block};
use super::{Gen, Shape, names};

pub(super) struct LocalSchemaEnv<'a> {
    go_types: HashMap<String, GoType>,
    local_funcs: HashMap<String, LocalFunc<'a>>,
    local_schemas: HashMap<String, SchemaPlan>,
    local_codecs: HashMap<String, SchemaPlan>,
    json_stringified_locals: HashMap<String, &'a str>,
}

pub(super) fn plain_ref(e: &Expr) -> bool {
    matches!(
        strip_trivial_block(e).kind,
        ExprKind::Local(_) | ExprKind::Global { .. } | ExprKind::Lit(_)
    )
}

impl<'a> Gen<'a> {
    pub(super) fn clear_schema_locals(&mut self) {
        self.local_schemas.clear();
        self.local_codecs.clear();
        self.json_stringified_locals.clear();
    }

    pub(super) fn forget_schema_local(&mut self, name: &str) {
        self.local_schemas.remove(name);
        self.local_codecs.remove(name);
        self.json_stringified_locals.remove(name);
    }

    pub(super) fn record_local_schema_or_codec(&mut self, name: &str, value: &Expr) {
        if !self.expand_loops() {
            return;
        }
        if let Some(plan) = self.resolve_codec_plan(value) {
            self.local_codecs.insert(name.to_owned(), plan);
        } else if let Some(plan) = self.resolve_schema_plan(value) {
            self.local_schemas.insert(name.to_owned(), plan);
        }
    }

    pub(super) fn save_local_env(&self) -> LocalSchemaEnv<'a> {
        LocalSchemaEnv {
            go_types: self.go_types.clone(),
            local_funcs: self.local_funcs.clone(),
            local_schemas: self.local_schemas.clone(),
            local_codecs: self.local_codecs.clone(),
            json_stringified_locals: self.json_stringified_locals.clone(),
        }
    }

    pub(super) fn restore_local_env(&mut self, saved: LocalSchemaEnv<'a>) {
        self.go_types = saved.go_types;
        self.local_funcs = saved.local_funcs;
        self.local_schemas = saved.local_schemas;
        self.local_codecs = saved.local_codecs;
        self.json_stringified_locals = saved.json_stringified_locals;
    }

    pub(super) fn call_known_fn(
        &mut self,
        module: &str,
        name: &str,
        args: &[Typed<'a>],
    ) -> Typed<'a> {
        let (target_mod, target_name, types, ret) = match self.shape_of(module, name) {
            Shape::Func {
                types, alias_of, ..
            } => {
                let ret = types.result().cloned();
                let (tm, tn) = alias_of.unwrap_or_else(|| (module.to_owned(), name.to_owned()));
                (tm, tn, Some(types), ret)
            }
            Shape::Var(_) => (module.to_owned(), name.to_owned(), None, None),
        };
        self.reads(&target_mod);
        let mut go_args = Vec::with_capacity(args.len() + 1);
        go_args.push(self.context());
        for (i, arg) in args.iter().enumerate() {
            let want = types.as_ref().and_then(|t| t.param(i));
            go_args.push(self.coerce(arg.clone(), want).doc);
        }
        if let Some(ref gt) = ret {
            self.register_go_type(gt);
        }
        Typed {
            code: Code::call(call(
                self.a,
                names::func(&target_mod, &target_name),
                go_args,
            )),
            ty: ret,
        }
    }

    pub(super) fn predict_schema_json_call(&self, e: &Expr) -> Option<GoType> {
        let (module, name, args) = global_call(e)?;
        match (module, name, args.as_slice()) {
            ("Json", "stringify", [arg]) => {
                let arg = strip_trivial_block(arg);
                if let ExprKind::Local(n) = &arg.kind
                    && self.json_stringified_locals.contains_key(n)
                {
                    return Some(GoType::Scalar(Native::String));
                }
                if self.fiber.is_some()
                    && let Some(("Codec", "encode", enc_args)) = global_call(arg)
                    && enc_args.len() == 2
                    && self
                        .resolve_codec_plan(enc_args[0])
                        .is_some_and(|p| p.is_structured())
                {
                    return Some(GoType::Scalar(Native::String));
                }
                None
            }
            ("Codec", "decode", [wire_e, _]) if self.fiber.is_some() => self
                .resolve_codec_plan(wire_e)
                .filter(SchemaPlan::is_structured)
                .and_then(|p| p.go_type()),
            _ => None,
        }
    }

    pub(super) fn try_schema_json_call(
        &mut self,
        module: &str,
        name: &str,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        _e_ty: Option<&IrType>,
    ) -> Option<Typed<'a>> {
        if piped.is_some() {
            return None;
        }
        match (module, name) {
            ("Json", "stringify") if args.len() == 1 => self.lower_json_stringify(args[0].0),
            ("Http.ServerResponse", "schema_json") if args.len() == 3 && self.fiber.is_some() => {
                self.lower_http_schema_json(args[0].0, args[1].0, args[2].0)
            }
            ("Codec", "json") if args.len() == 1 => self.lower_codec_json(args[0].0),
            ("Codec", "decode") if args.len() == 2 && self.fiber.is_some() => {
                self.lower_codec_decode(args[0].0, args[1].0)
            }
            _ => None,
        }
    }

    fn lower_json_stringify(&mut self, arg_e: &Expr) -> Option<Typed<'a>> {
        let arg = strip_trivial_block(arg_e);
        if let ExprKind::Local(local_name) = &arg.kind
            && let Some(&t_str) = self.json_stringified_locals.get(local_name)
        {
            return Some(Typed {
                code: self.code(t_str),
                ty: Some(GoType::Scalar(Native::String)),
            });
        }
        if self.fiber.is_some()
            && let Some(("Codec", "encode", enc_args)) = global_call(arg)
            && enc_args.len() == 2
            && let Some(plan) = self
                .resolve_codec_plan(enc_args[0])
                .filter(SchemaPlan::is_structured)
        {
            return Some(self.emit_stringify_encode(enc_args[0], enc_args[1], &plan));
        }
        None
    }

    fn emit_stringify_encode(
        &mut self,
        wire_e: &Expr,
        val_e: &Expr,
        plan: &SchemaPlan,
    ) -> Typed<'a> {
        let a = self.a;
        let wire_eval = (!plain_ref(wire_e)).then(|| {
            let v = self.expr_typed(wire_e);
            self.spill_typed(v)
        });
        let val_gt = plan.go_type();
        let val_code = self.expr_into(val_e, val_gt.as_ref());
        let val_spilled = self.spill_typed(Typed {
            code: val_code,
            ty: val_gt,
        });
        self.register_schema_json(plan, SchemaJsonOps::ENCODE);
        let (res, t_str, t_ok) = (self.temp(), self.temp(), self.temp());
        self.emit(docvec![a, "var ", res, " string"]);
        self.emit_guard(res);
        let then_stmts: Vec<StmtItem<'a>> =
            vec![statement(a, docvec![a, res, " = ", t_str]).into()];
        let (else_stmts, ()) = self.block(|g| {
            let w = wire_eval.unwrap_or_else(|| g.expr_typed(wire_e));
            let enc = g.call_known_fn("Codec", "encode", &[w, val_spilled.clone()]);
            let s = g.call_known_fn("Json", "stringify", &[enc]);
            let s_str = g.coerce(s, Some(&GoType::Scalar(Native::String)));
            g.emit(docvec![a, res, " = ", s_str]);
        });
        let enc_call = call(a, plan.encode_fn(), [val_spilled.code.doc]);
        let cond = docvec![a, t_str, ", ", t_ok, " := ", enc_call, "; ", t_ok];
        self.emit(if_else(a, cond, then_stmts, else_stmts));
        Typed {
            code: self.code(res),
            ty: Some(GoType::Scalar(Native::String)),
        }
    }

    fn lower_http_schema_json(
        &mut self,
        wire_e: &Expr,
        val_e: &Expr,
        opts_e: &Expr,
    ) -> Option<Typed<'a>> {
        let a = self.a;
        let plan = self
            .resolve_codec_plan(wire_e)
            .filter(SchemaPlan::is_structured)?;
        let wire_eval = (!plain_ref(wire_e)).then(|| {
            let v = self.expr_typed(wire_e);
            self.spill_typed(v)
        });
        let val_gt = plan.go_type();
        let val_code = self.expr_into(val_e, val_gt.as_ref());
        let val_spilled = self.spill_typed(Typed {
            code: val_code,
            ty: val_gt,
        });
        let opts_val = self.expr_typed(opts_e);
        let opts_spilled = self.spill_typed(opts_val);
        self.register_schema_json(&plan, SchemaJsonOps::ENCODE);
        let (res, t_str, t_ok) = (self.temp(), self.temp(), self.temp());
        self.emit(docvec![a, "var ", res, " flickrt.Value"]);
        self.emit_guard(res);
        let opts_as_val = self.to_value(opts_spilled.clone());
        let then_stmts: Vec<StmtItem<'a>> = vec![
            statement(
                a,
                docvec![
                    a,
                    res,
                    " = flickrt.ResponseJsonString(",
                    t_str,
                    ", ",
                    opts_as_val,
                    ")"
                ],
            )
            .into(),
        ];
        let (else_stmts, ()) = self.block(|g| {
            let w = wire_eval.unwrap_or_else(|| g.expr_typed(wire_e));
            let fb = g.call_known_fn(
                "Http.ServerResponse",
                "schema_json",
                &[w, val_spilled.clone(), opts_spilled],
            );
            let fb_val = g.to_value(fb);
            g.emit(docvec![a, res, " = ", fb_val]);
        });
        let enc_call = call(a, plan.encode_fn(), [val_spilled.code.doc]);
        let cond = docvec![a, t_str, ", ", t_ok, " := ", enc_call, "; ", t_ok];
        self.emit(if_else(a, cond, then_stmts, else_stmts));
        Some(Typed {
            code: self.code(res),
            ty: None,
        })
    }

    fn lower_codec_json(&mut self, schema_e: &Expr) -> Option<Typed<'a>> {
        let a = self.a;
        let plan = self
            .resolve_schema_plan(schema_e)
            .filter(|p| p.is_structured() && p.is_direct_value())?;
        self.register_schema_json(&plan, SchemaJsonOps::WRITE_ANY);
        let schema_code = self.expr(schema_e);
        let write_any = a.alloc_str(&plan.write_any_fn());
        Some(Typed {
            code: Code::call(call(
                a,
                "flickrt.SchemaJsonCodecTyped",
                [schema_code.doc, a.text(write_any)],
            )),
            ty: None,
        })
    }

    fn lower_codec_decode(&mut self, wire_e: &Expr, doc_e: &Expr) -> Option<Typed<'a>> {
        let a = self.a;
        let plan = self
            .resolve_codec_plan(wire_e)
            .filter(SchemaPlan::is_structured)?;
        let wire_eval = (!plain_ref(wire_e)).then(|| {
            let v = self.expr_typed(wire_e);
            self.spill_typed(v)
        });
        let doc_val = self.expr_typed(doc_e);
        let doc_spilled = self.spill_typed(doc_val);
        self.register_schema_json(&plan, SchemaJsonOps::DECODE_VAL);
        let r_ty = plan.go_type();
        let (res, t_val, t_ok) = (self.temp(), self.temp(), self.temp());
        let go_ty = self.go_type_name(r_ty.as_ref());
        self.emit(docvec![a, "var ", res, " ", go_ty]);
        self.emit_guard(res);
        let then_stmts: Vec<StmtItem<'a>> =
            vec![statement(a, docvec![a, res, " = ", t_val]).into()];
        let (else_stmts, ()) = self.block(|g| {
            let w = wire_eval.unwrap_or_else(|| g.expr_typed(wire_e));
            let fb = g.call_known_fn("Codec", "decode", &[w, doc_spilled.clone()]);
            let fb_c = g.coerce(fb, r_ty.as_ref());
            g.emit(docvec![a, res, " = ", fb_c]);
        });
        let doc_as_val = self.to_value(doc_spilled);
        let dec_call = call(a, plan.decode_val_fn(), [doc_as_val.doc]);
        let cond = docvec![a, t_val, ", ", t_ok, " := ", dec_call, "; ", t_ok];
        self.emit(if_else(a, cond, then_stmts, else_stmts));
        Some(Typed {
            code: self.code(res),
            ty: r_ty,
        })
    }
}
