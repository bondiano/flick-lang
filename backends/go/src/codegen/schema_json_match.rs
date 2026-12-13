//! Pattern recognition for fused `Codec.encode_result` / `Json.stringify`,
//! `Json.parse` / `Codec.decode_result`, `Json.parse` / `Codec.decode`, and
//! standalone `Codec.decode_result` matches.

use flick_backend_support::names as js_names;
use flick_ir::{Arm, Expr, ExprKind, Pat, Stmt};

use super::Gen;
use super::schema_plan::SchemaPlan;
use super::schema_resolve::{global_call, strip_trivial_block};

pub(super) enum SchemaMatch<'e> {
    EncodeStringify {
        wire_e: &'e Expr,
        val_e: &'e Expr,
        plan: SchemaPlan,
        json_name: &'e str,
        ok_arm: &'e Arm,
        err_arm: &'e Arm,
        err_ignores_payload: bool,
    },
    ParseDecodeResult {
        text_e: &'e Expr,
        parse_err_arm: &'e Arm,
        wire_e: &'e Expr,
        plan: SchemaPlan,
        back_pat: &'e Pat,
        ok_arm: &'e Arm,
        decode_err_arm: &'e Arm,
    },
    ParseDecodeEffect {
        text_e: &'e Expr,
        plan: SchemaPlan,
    },
    DecodeResult {
        wire_e: &'e Expr,
        input_e: &'e Expr,
        plan: SchemaPlan,
        back_pat: &'e Pat,
        ok_arm: &'e Arm,
        err_arm: &'e Arm,
    },
}

fn pat_binds_name(pat: &Pat, target: &str) -> bool {
    let mut binders = Vec::new();
    pat.binders(&mut binders);
    binders.contains(&target)
}

fn expr_mentions_local(e: &Expr, target: &str) -> bool {
    match &e.kind {
        ExprKind::Local(n) | ExprKind::Var(n) => n == target,
        ExprKind::Block(stmts, res) => {
            for stmt in stmts {
                match stmt {
                    Stmt::Let { pat, value, .. } => {
                        if expr_mentions_local(value, target) {
                            return true;
                        }
                        if pat_binds_name(pat, target) {
                            return false;
                        }
                    }
                    Stmt::Var { name, value, .. } => {
                        if expr_mentions_local(value, target) {
                            return true;
                        }
                        if name == target {
                            return false;
                        }
                    }
                    Stmt::Fun { name, value, .. } => {
                        if name == target {
                            return false;
                        }
                        if expr_mentions_local(value, target) {
                            return true;
                        }
                    }
                    Stmt::Assign(lhs, value) => {
                        if lhs == target || expr_mentions_local(value, target) {
                            return true;
                        }
                    }
                    Stmt::Expr(v) => {
                        if expr_mentions_local(v, target) {
                            return true;
                        }
                    }
                }
            }
            expr_mentions_local(res, target)
        }
        ExprKind::Lambda { params, body } => {
            !params.iter().any(|p| pat_binds_name(&p.pat, target))
                && expr_mentions_local(body, target)
        }
        ExprKind::Match(scrut, arms) => {
            expr_mentions_local(scrut, target)
                || arms.iter().any(|arm| {
                    !pat_binds_name(&arm.pat, target)
                        && (arm
                            .guard
                            .as_ref()
                            .is_some_and(|g| expr_mentions_local(g, target))
                            || expr_mentions_local(&arm.body, target))
                })
        }
        _ => {
            let mut found = false;
            e.each_child(&mut |c| {
                if !found && expr_mentions_local(c, target) {
                    found = true;
                }
            });
            found
        }
    }
}

fn only_used_as_json_stringify(e: &Expr, target: &str) -> bool {
    let mut count = 0usize;
    check_stringify_uses(e, target, &mut count) && count > 0
}

fn check_stringify_uses(e: &Expr, target: &str, count: &mut usize) -> bool {
    if let Some(("Json", "stringify", args)) = global_call(e)
        && args.len() == 1
        && matches!(&strip_trivial_block(args[0]).kind, ExprKind::Local(n) if n == target)
    {
        *count += 1;
        return true;
    }
    match &e.kind {
        ExprKind::Local(n) | ExprKind::Var(n) => n != target,
        ExprKind::Block(stmts, res) => {
            for stmt in stmts {
                match stmt {
                    Stmt::Let { pat, value, .. } => {
                        if !check_stringify_uses(value, target, count) {
                            return false;
                        }
                        if pat_binds_name(pat, target) {
                            return true;
                        }
                    }
                    Stmt::Var { name, value, .. } => {
                        if !check_stringify_uses(value, target, count) {
                            return false;
                        }
                        if name == target {
                            return true;
                        }
                    }
                    Stmt::Fun { name, value, .. } => {
                        if name == target {
                            return true;
                        }
                        if expr_mentions_local(value, target) {
                            return false;
                        }
                    }
                    Stmt::Assign(lhs, value) => {
                        if lhs == target || !check_stringify_uses(value, target, count) {
                            return false;
                        }
                    }
                    Stmt::Expr(v) => {
                        if !check_stringify_uses(v, target, count) {
                            return false;
                        }
                    }
                }
            }
            check_stringify_uses(res, target, count)
        }
        ExprKind::Lambda { params, body } => {
            params.iter().any(|p| pat_binds_name(&p.pat, target))
                || !expr_mentions_local(body, target)
        }
        ExprKind::Task(body) => !expr_mentions_local(body, target),
        ExprKind::Match(scrut, arms) => {
            check_stringify_uses(scrut, target, count)
                && arms.iter().all(|arm| {
                    pat_binds_name(&arm.pat, target)
                        || (arm
                            .guard
                            .as_ref()
                            .is_none_or(|g| check_stringify_uses(g, target, count))
                            && check_stringify_uses(&arm.body, target, count))
                })
        }
        _ => {
            let mut ok = true;
            e.each_child(&mut |c| {
                if ok && !check_stringify_uses(c, target, count) {
                    ok = false;
                }
            });
            ok
        }
    }
}

fn simple_payload(pat: &Pat) -> Option<&Pat> {
    matches!(pat, Pat::Wild | Pat::Bind(_)).then_some(pat)
}

impl Gen<'_> {
    fn split_result_arms<'e>(
        &self,
        arms: &'e [Arm],
    ) -> Option<(&'e Arm, &'e Pat, &'e Arm, Option<&'e Pat>)> {
        if arms.len() != 2 || arms.iter().any(|a| a.guard.is_some()) {
            return None;
        }
        let classify = |arm: &'e Arm| match &arm.pat {
            Pat::Con(c, fields) if fields.len() == 1 => {
                match js_names::native(self.input.lang, c) {
                    Some(js_names::Native::Ok) => Some((true, Some(&fields[0]))),
                    Some(js_names::Native::Err) => Some((false, Some(&fields[0]))),
                    _ => None,
                }
            }
            Pat::Wild => Some((false, None)),
            _ => None,
        };
        let (a0, p0) = classify(&arms[0])?;
        let (a1, p1) = classify(&arms[1])?;
        match (a0, a1) {
            (true, false) => Some((&arms[0], p0?, &arms[1], p1)),
            (false, true) => Some((&arms[1], p1?, &arms[0], p0)),
            _ => None,
        }
    }

    pub(super) fn classify_schema_match<'e>(
        &self,
        scrutinee: &'e Expr,
        arms: &'e [Arm],
    ) -> Option<SchemaMatch<'e>> {
        let (module, name, args) = global_call(scrutinee)?;
        match (module, name, args.as_slice()) {
            ("Codec", "encode_result", [wire_e, val_e]) => {
                let plan = self
                    .resolve_codec_plan(wire_e)
                    .filter(SchemaPlan::is_structured)?;
                let (ok_arm, ok_pat, err_arm, err_pat) = self.split_result_arms(arms)?;
                let Pat::Bind(json_name) = ok_pat else {
                    return None;
                };
                if !only_used_as_json_stringify(&ok_arm.body, json_name) {
                    return None;
                }
                Some(SchemaMatch::EncodeStringify {
                    wire_e,
                    val_e,
                    plan,
                    json_name,
                    ok_arm,
                    err_arm,
                    err_ignores_payload: matches!(err_pat, None | Some(Pat::Wild)),
                })
            }
            ("Json", "parse", [text_e]) => self.classify_parse_match(text_e, arms),
            ("Codec", "decode_result", [wire_e, input_e]) => {
                let plan = self
                    .resolve_codec_plan(wire_e)
                    .filter(SchemaPlan::is_structured)?;
                let (ok_arm, ok_pat, err_arm, err_pat) = self.split_result_arms(arms)?;
                let back_pat = simple_payload(ok_pat)?;
                if err_pat.is_some_and(|p| simple_payload(p).is_none()) {
                    return None;
                }
                Some(SchemaMatch::DecodeResult {
                    wire_e,
                    input_e,
                    plan,
                    back_pat,
                    ok_arm,
                    err_arm,
                })
            }
            _ => None,
        }
    }

    fn classify_parse_match<'e>(
        &self,
        text_e: &'e Expr,
        arms: &'e [Arm],
    ) -> Option<SchemaMatch<'e>> {
        let (outer_ok, outer_ok_pat, parse_err_arm, parse_err_pat) =
            self.split_result_arms(arms)?;
        let Pat::Bind(input_name) = outer_ok_pat else {
            return None;
        };
        let ok_body = strip_trivial_block(&outer_ok.body);
        if let ExprKind::Match(inner_scrut, inner_arms) = &ok_body.kind
            && let Some(("Codec", "decode_result", iargs)) = global_call(inner_scrut)
            && iargs.len() == 2
            && matches!(&strip_trivial_block(iargs[1]).kind, ExprKind::Local(n) if n == input_name)
            && !expr_mentions_local(iargs[0], input_name)
            && let Some(plan) = self
                .resolve_codec_plan(iargs[0])
                .filter(SchemaPlan::is_structured)
            && let Some((ok_arm, ok_pat, decode_err_arm, decode_err_pat)) =
                self.split_result_arms(inner_arms)
            && let Some(back_pat) = simple_payload(ok_pat)
            && parse_err_pat.is_none_or(|p| simple_payload(p).is_some())
            && decode_err_pat.is_none_or(|p| simple_payload(p).is_some())
            && !expr_mentions_local(&ok_arm.body, input_name)
            && !expr_mentions_local(&decode_err_arm.body, input_name)
        {
            return Some(SchemaMatch::ParseDecodeResult {
                text_e,
                parse_err_arm,
                wire_e: iargs[0],
                plan,
                back_pat,
                ok_arm,
                decode_err_arm,
            });
        }
        if self.fiber.is_some()
            && let Some(("Codec", "decode", dargs)) = global_call(ok_body)
            && dargs.len() == 2
            && matches!(&strip_trivial_block(dargs[1]).kind, ExprKind::Local(n) if n == input_name)
            && !expr_mentions_local(dargs[0], input_name)
            && let Some(plan) = self
                .resolve_codec_plan(dargs[0])
                .filter(SchemaPlan::is_structured)
        {
            return Some(SchemaMatch::ParseDecodeEffect { text_e, plan });
        }
        None
    }
}
