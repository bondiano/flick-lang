//! Emission of fused Schema JSON `match` expressions (`EncodeStringify`,
//! `ParseDecodeResult`, `ParseDecodeEffect`, `DecodeResult`) onto `schema_json.go`.

use std::slice;

use flick_ir::{Arm, Expr, Pat};
use flick_pretty::docvec;

use super::Gen;
use super::arith::Native;
use super::decide::ArmOut;
use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, block, call, if_else};
use super::schema_json_call::plain_ref;
use super::schema_json_match::SchemaMatch;
use super::schema_plan::{SchemaJsonOps, SchemaPlan};

impl<'a> Gen<'a> {
    pub(super) fn try_schema_json_match(
        &mut self,
        e: &Expr,
        scrutinee: &Expr,
        arms: &[Arm],
        want: Want<'_>,
    ) -> Option<Typed<'a>> {
        let matched = self.classify_schema_match(scrutinee, arms)?;
        let r_ty = match want {
            Want::Exact(gt) => Some(gt.clone()),
            Want::Value => match self.match_go_type(e, None, arms, &[]) {
                Some(gt @ (GoType::Scalar(_) | GoType::Record(_))) => Some(gt),
                _ => None,
            },
            Want::Any => match &matched {
                SchemaMatch::ParseDecodeEffect { plan, .. } => self
                    .match_go_type(e, None, arms, &[])
                    .or_else(|| plan.go_type()),
                _ => self.match_go_type(e, None, arms, &[]),
            },
        };
        if let Some(gt) = &r_ty {
            self.register_go_type(gt);
        }
        let r = self.temp();
        let go_ty = self.go_type_name(r_ty.as_ref());
        self.emit(docvec![self.a, "var ", r, " ", go_ty]);
        self.emit_guard(r);
        let target = ArmOut::Assign(r, r_ty.clone());
        self.emit_schema_match(matched, arms, &target);
        Some(Typed {
            code: self.code(r),
            ty: r_ty,
        })
    }

    pub(super) fn try_schema_json_match_tail(&mut self, scrutinee: &Expr, arms: &[Arm]) -> bool {
        let Some(matched) = self.classify_schema_match(scrutinee, arms) else {
            return false;
        };
        self.emit_schema_match(matched, arms, &ArmOut::Return);
        true
    }

    fn emit_arm_out(&mut self, body: &Expr, target: &ArmOut<'a>) {
        match target {
            ArmOut::Return => self.tail_expr(body),
            ArmOut::Assign(r, ty) => {
                let v = self.expr_into(body, ty.as_ref());
                self.emit(docvec![self.a, *r, " = ", v]);
            }
            ArmOut::Discard => self.discard(body),
            ArmOut::Linear(..) => unreachable!("schema match never runs in linear mode"),
        }
    }

    fn emit_err_arm_branch(&mut self, arm: &Arm, result_var: &'a str, target: &ArmOut<'a>) {
        let saved = self.save_local_env();
        if let Pat::Con(_, fields) = &arm.pat
            && let Some(Pat::Bind(name)) = fields.first()
        {
            let payload = Code::call(call(
                self.a,
                "flickrt.Get",
                [self.a.text(result_var), self.a.text("0")],
            ));
            self.bind_typed(name, payload, None);
        }
        self.emit_arm_out(&arm.body, target);
        self.restore_local_env(saved);
    }

    fn emit_schema_match(&mut self, matched: SchemaMatch<'_>, arms: &[Arm], target: &ArmOut<'a>) {
        match matched {
            SchemaMatch::EncodeStringify {
                wire_e,
                val_e,
                plan,
                json_name,
                ok_arm,
                err_arm,
                err_ignores_payload,
            } => self.emit_encode_stringify(
                wire_e,
                val_e,
                &plan,
                json_name,
                ok_arm,
                err_arm,
                err_ignores_payload,
                arms,
                target,
            ),
            SchemaMatch::ParseDecodeResult {
                text_e,
                parse_err_arm,
                wire_e,
                plan,
                back_pat,
                ok_arm,
                decode_err_arm,
            } => self.emit_parse_decode_result(
                text_e,
                parse_err_arm,
                wire_e,
                &plan,
                back_pat,
                ok_arm,
                decode_err_arm,
                target,
            ),
            SchemaMatch::ParseDecodeEffect { text_e, plan } => {
                self.emit_parse_decode_effect(text_e, &plan, arms, target);
            }
            SchemaMatch::DecodeResult {
                wire_e,
                input_e,
                plan,
                back_pat,
                ok_arm,
                err_arm,
            } => self.emit_decode_result(wire_e, input_e, &plan, back_pat, ok_arm, err_arm, target),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_encode_stringify(
        &mut self,
        wire_e: &Expr,
        val_e: &Expr,
        plan: &SchemaPlan,
        json_name: &str,
        ok_arm: &Arm,
        err_arm: &Arm,
        err_ignores_payload: bool,
        arms: &[Arm],
        target: &ArmOut<'a>,
    ) {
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
        let (t_str, t_ok) = (self.temp(), self.temp());
        let (then_stmts, ()) = self.block(|g| {
            let saved = g.save_local_env();
            g.json_stringified_locals
                .insert(json_name.to_owned(), t_str);
            g.emit_arm_out(&ok_arm.body, target);
            g.restore_local_env(saved);
        });
        let (else_stmts, ()) = self.block(|g| {
            let saved = g.save_local_env();
            if err_ignores_payload {
                g.emit_arm_out(&err_arm.body, target);
            } else {
                let w = wire_eval.unwrap_or_else(|| g.expr_typed(wire_e));
                let fb = g.call_known_fn("Codec", "encode_result", &[w, val_spilled.clone()]);
                let fb = g.spill_typed(fb);
                g.arms(fb.code.doc, fb.ty.as_ref(), arms, target);
            }
            g.restore_local_env(saved);
        });
        let enc_call = call(a, plan.encode_fn(), [val_spilled.code.doc]);
        let cond = docvec![a, t_str, ", ", t_ok, " := ", enc_call, "; ", t_ok];
        self.emit(if_else(a, cond, then_stmts, else_stmts));
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_parse_decode_result(
        &mut self,
        text_e: &Expr,
        parse_err_arm: &Arm,
        wire_e: &Expr,
        plan: &SchemaPlan,
        back_pat: &Pat,
        ok_arm: &Arm,
        decode_err_arm: &Arm,
        target: &ArmOut<'a>,
    ) {
        let a = self.a;
        let text_code = self.expr_into(text_e, Some(&GoType::Scalar(Native::String)));
        let text_spilled = self.spill_typed(Typed {
            code: text_code,
            ty: Some(GoType::Scalar(Native::String)),
        });
        self.register_schema_json(plan, SchemaJsonOps::PARSE_DECODE);
        let val_ty = plan.go_type();
        let (t_val, t_ok) = (self.temp(), self.temp());
        let parse_call = call(a, plan.parse_decode_fn(), [text_spilled.code.doc]);
        self.emit(docvec![a, t_val, ", ", t_ok, " := ", parse_call]);
        self.emit_guard(t_val);
        let is_ret = matches!(target, ArmOut::Return);
        let (fallback_stmts, ()) = self.block(|g| {
            let parsed_res = g.call_known_fn("Json", "parse", &[text_spilled]);
            let parsed_v = g.to_value(parsed_res);
            let parsed_var = g.temp();
            g.emit(docvec![
                a,
                "var ",
                parsed_var,
                " flickrt.Value = ",
                parsed_v
            ]);
            let (p_err, ()) = g.block(|g| g.emit_err_arm_branch(parse_err_arm, parsed_var, target));
            let (p_ok, ()) = g.block(|g| {
                let w = g.expr_typed(wire_e);
                let p_payload = Typed {
                    code: Code::call(call(a, "flickrt.Get", [a.text(parsed_var), a.text("0")])),
                    ty: None,
                };
                let dec_res = g.call_known_fn("Codec", "decode_result", &[w, p_payload]);
                let dec_v = g.to_value(dec_res);
                let dec_var = g.temp();
                g.emit(docvec![a, "var ", dec_var, " flickrt.Value = ", dec_v]);
                let (d_err, ()) =
                    g.block(|g| g.emit_err_arm_branch(decode_err_arm, dec_var, target));
                let (d_ok, ()) = g.block(|g| {
                    let ok_raw = Typed {
                        code: Code::call(call(a, "flickrt.Get", [a.text(dec_var), a.text("0")])),
                        ty: None,
                    };
                    let coerced = g.coerce(ok_raw, val_ty.as_ref());
                    g.emit(docvec![a, t_val, " = ", coerced]);
                    if !is_ret {
                        g.emit(docvec![a, t_ok, " = true"]);
                    }
                });
                g.emit(if_else(
                    a,
                    docvec![a, "flickrt.IsTag(", dec_var, ", \"Failure\")"],
                    d_err,
                    d_ok,
                ));
            });
            g.emit(if_else(
                a,
                docvec![a, "flickrt.IsTag(", parsed_var, ", \"Failure\")"],
                p_err,
                p_ok,
            ));
        });
        self.emit(docvec![a, "if !", t_ok, " ", block(a, fallback_stmts)]);
        let (ok_stmts, ()) = self.block(|g| {
            let saved = g.save_local_env();
            if let Pat::Bind(name) = back_pat {
                g.bind_typed(name, g.code(t_val), val_ty);
            }
            g.emit_arm_out(&ok_arm.body, target);
            g.restore_local_env(saved);
        });
        if is_ret {
            self.buf.extend(ok_stmts);
        } else {
            self.emit(docvec![a, "if ", t_ok, " ", block(a, ok_stmts)]);
        }
    }

    fn emit_parse_decode_effect(
        &mut self,
        text_e: &Expr,
        plan: &SchemaPlan,
        arms: &[Arm],
        target: &ArmOut<'a>,
    ) {
        let a = self.a;
        let text_code = self.expr_into(text_e, Some(&GoType::Scalar(Native::String)));
        let text_spilled = self.spill_typed(Typed {
            code: text_code,
            ty: Some(GoType::Scalar(Native::String)),
        });
        self.register_schema_json(plan, SchemaJsonOps::PARSE_DECODE);
        let val_ty = plan.go_type();
        let (t_val, t_ok) = (self.temp(), self.temp());
        let (then_stmts, ()) = self.block(|g| {
            let tv = Typed {
                code: g.code(t_val),
                ty: val_ty,
            };
            match target {
                ArmOut::Return => {
                    let ret = g.returns.clone();
                    let v = g.coerce(tv, ret.as_ref());
                    g.emit(docvec![a, "return ", v]);
                }
                ArmOut::Assign(r, ty) => {
                    let v = g.coerce(tv, ty.as_ref());
                    g.emit(docvec![a, *r, " = ", v]);
                }
                ArmOut::Discard => g.emit(docvec![a, "_ = ", t_val]),
                ArmOut::Linear(..) => unreachable!("schema match never runs in linear mode"),
            }
        });
        let (else_stmts, ()) = self.block(|g| {
            let saved = g.save_local_env();
            let t_p = g.call_known_fn("Json", "parse", slice::from_ref(&text_spilled));
            let t_p = g.spill_typed(t_p);
            g.arms(t_p.code.doc, t_p.ty.as_ref(), arms, target);
            g.restore_local_env(saved);
        });
        let parse_call = call(a, plan.parse_decode_fn(), [text_spilled.code.doc]);
        let cond = docvec![a, t_val, ", ", t_ok, " := ", parse_call, "; ", t_ok];
        self.emit(if_else(a, cond, then_stmts, else_stmts));
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_decode_result(
        &mut self,
        wire_e: &Expr,
        input_e: &Expr,
        plan: &SchemaPlan,
        back_pat: &Pat,
        ok_arm: &Arm,
        err_arm: &Arm,
        target: &ArmOut<'a>,
    ) {
        let a = self.a;
        let wire_eval = (!plain_ref(wire_e)).then(|| {
            let v = self.expr_typed(wire_e);
            self.spill_typed(v)
        });
        let in_val = self.expr_typed(input_e);
        let in_spilled = self.spill_typed(in_val);
        self.register_schema_json(plan, SchemaJsonOps::DECODE_VAL);
        let val_ty = plan.go_type();
        let (t_val, t_ok) = (self.temp(), self.temp());
        let in_as_val = self.to_value(in_spilled.clone());
        let dec_call = call(a, plan.decode_val_fn(), [in_as_val.doc]);
        self.emit(docvec![a, t_val, ", ", t_ok, " := ", dec_call]);
        self.emit_guard(t_val);
        let is_ret = matches!(target, ArmOut::Return);
        let (fallback_stmts, ()) = self.block(|g| {
            let w = wire_eval.unwrap_or_else(|| g.expr_typed(wire_e));
            let t_d_val = g.call_known_fn("Codec", "decode_result", &[w, in_spilled]);
            let t_d_v = g.to_value(t_d_val);
            let t_d_name = g.temp();
            g.emit(docvec![a, "var ", t_d_name, " flickrt.Value = ", t_d_v]);
            let (d_err, ()) = g.block(|g| g.emit_err_arm_branch(err_arm, t_d_name, target));
            let (d_ok, ()) = g.block(|g| {
                let ok_raw = Typed {
                    code: Code::call(call(a, "flickrt.Get", [a.text(t_d_name), a.text("0")])),
                    ty: None,
                };
                let coerced = g.coerce(ok_raw, val_ty.as_ref());
                g.emit(docvec![a, t_val, " = ", coerced]);
                if !is_ret {
                    g.emit(docvec![a, t_ok, " = true"]);
                }
            });
            g.emit(if_else(
                a,
                docvec![a, "flickrt.IsTag(", t_d_name, ", \"Failure\")"],
                d_err,
                d_ok,
            ));
        });
        self.emit(docvec![a, "if !", t_ok, " ", block(a, fallback_stmts)]);
        let (ok_stmts, ()) = self.block(|g| {
            let saved = g.save_local_env();
            if let Pat::Bind(name) = back_pat {
                g.bind_typed(name, g.code(t_val), val_ty);
            }
            g.emit_arm_out(&ok_arm.body, target);
            g.restore_local_env(saved);
        });
        if is_ret {
            self.buf.extend(ok_stmts);
        } else {
            self.emit(docvec![a, "if ", t_ok, " ", block(a, ok_stmts)]);
        }
    }
}
