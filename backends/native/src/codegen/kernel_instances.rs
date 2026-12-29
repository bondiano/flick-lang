//! Direct zero-allocation lowering for hot canonical `Instances` methods
//! (`Show Int`, `Show (Option Int)`, `Ord (Option Int)`, literal `Ord (List _)`)
//! and ASCII-prefix `"prefix" ++ show i` string concatenation fusion.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecDict, SpecExpr, SpecExprKind, SymbolId};
use flick_ir::{IrType, Lang, Lit, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::kernel_list::strip_wrappers;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::types::{AggId, LlvmType, lang_of};
use super::unboxed::{AggKind, emit_extract_unboxed_field, emit_test_unboxed_tag};

impl FnLower<'_> {
    /// Attempts to lower saturated calls to hot specialized `Instances.*` methods
    /// directly without cross-CGU dispatch or temporary heap allocations.
    pub(super) fn try_lower_instance_direct_call(
        &mut self,
        target: &SymbolId,
        dicts: &[SpecDict],
        args: &[&SpecExpr],
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if !dicts.is_empty() {
            return Ok(None);
        }
        let Some(def) = self.specialized.definitions.get(target) else {
            return Ok(None);
        };
        let Some(((inst_mod, inst_name), method, _)) = def.direct_method.as_ref() else {
            return Ok(None);
        };
        if inst_mod != "Instances" {
            return Ok(None);
        }
        let (inst_name, method) = (inst_name.as_str(), method.as_str());
        if inst_name == "Show Int" && method == "show" && args.len() == 1 {
            let v = self.lower_expr_live(args[0], live_after)?;
            let iv = self.coerce(v, LlvmType::I32);
            return Ok(Some(self.emit_utf16_from_i32_val(&iv)));
        }
        if inst_name == "Show (Option a)"
            && method == "show"
            && args.len() == 1
            && let Some(agg_id) = self.unboxed_option_int_agg(args[0].ty.as_ref())
        {
            let v = self.lower_expr_live(args[0], live_after)?;
            let cv = self.coerce(v, LlvmType::Agg(agg_id));
            return Ok(Some(self.emit_show_option_int(&cv, agg_id)));
        }
        if inst_name == "Ord (Option a)"
            && method == "compare"
            && args.len() == 2
            && let Some(agg_id) = self.unboxed_option_int_agg(args[0].ty.as_ref())
        {
            let mut l_live = live_after.clone();
            collect_used_locals(args[1], &self.direct_closures, &mut l_live);
            let lv = self.lower_expr_live(args[0], &l_live)?;
            let rv = self.lower_expr_live(args[1], live_after)?;
            let lc = self.coerce(lv, LlvmType::Agg(agg_id));
            let rc = self.coerce(rv, LlvmType::Agg(agg_id));
            return Ok(Some(self.emit_compare_option_int(&lc, &rc, agg_id)));
        }
        if inst_name == "Ord (List a)"
            && method == "compare"
            && args.len() == 2
            && let SpecExprKind::List(la) = &strip_wrappers(args[0]).kind
            && let SpecExprKind::List(rb) = &strip_wrappers(args[1]).kind
            && la.len() == rb.len()
            && (1..=4).contains(&la.len())
            && let Some(elem_ty) = super::collections::collection_item_type(args[0].ty.as_ref())
            && let Some(agg_id) = self.unboxed_option_int_agg(Some(elem_ty))
        {
            return self
                .lower_literal_list_compare_opt_int(la, rb, agg_id, live_after)
                .map(Some);
        }
        Ok(None)
    }

    /// Inline lowering of `Option.with_default default opt` avoiding cross-CGU calls.
    pub(super) fn lower_option_with_default_fast(
        &mut self,
        def_expr: &SpecExpr,
        opt_expr: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut def_live = live_after.clone();
        collect_used_locals(opt_expr, &self.direct_closures, &mut def_live);
        let ret_ty = whole.ty.as_ref().map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let def_raw = self.lower_expr_live(def_expr, &def_live)?;
        let def_v = self.coerce(def_raw, ret_ty);
        let opt_v = self.lower_expr_live(opt_expr, live_after)?;
        let some_tag = self.option_ctor_tag_pub("Some").unwrap_or(0);
        if let LlvmType::Agg(agg_id) = opt_v.ty {
            let is_some =
                emit_test_unboxed_tag(self.catalog, &mut self.fw, &opt_v, agg_id, some_tag);
            let l_some = self.fw.fresh_label("owd.s");
            let l_none = self.fw.fresh_label("owd.n");
            let l_join = self.fw.fresh_label("owd.j");
            self.fw.emit_term(&format!(
                "br i1 {}, label %{l_some}, label %{l_none}",
                is_some.repr
            ));
            self.fw.start_block(&l_some);
            let pay =
                emit_extract_unboxed_field(self.catalog, &mut self.fw, &opt_v, agg_id, some_tag, 0);
            let pay_c = self.coerce(pay, ret_ty);
            if self.catalog.is_managed(def_v.ty) {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &def_v);
            }
            let sb = self.fw.current_block.clone();
            self.fw.emit_term(&format!("br label %{l_join}"));
            self.fw.start_block(&l_none);
            let nb = self.fw.current_block.clone();
            self.fw.emit_term(&format!("br label %{l_join}"));
            self.fw.start_block(&l_join);
            let res = self.fw.fresh_reg("owd.r");
            self.fw.emit(&format!(
                "{res} = phi {} [ {}, %{sb} ], [ {}, %{nb} ]",
                ret_ty.ir_name(),
                pay_c.repr,
                def_v.repr
            ));
            return Ok(LlvmVal::new(ret_ty, res));
        }
        let tg = self.rt.emit_load_ctor_tag(&mut self.fw, &opt_v);
        let is_some = self.fw.fresh_reg("owd.c");
        self.fw
            .emit(&format!("{is_some} = icmp eq i32 {}, {some_tag}", tg.repr));
        let l_some = self.fw.fresh_label("owd.s");
        let l_none = self.fw.fresh_label("owd.n");
        let l_join = self.fw.fresh_label("owd.j");
        self.fw.emit_term(&format!(
            "br i1 {is_some}, label %{l_some}, label %{l_none}"
        ));
        self.fw.start_block(&l_some);
        let raw_pay = self.rt.emit_load_aggregate_field(
            &mut self.fw,
            self.catalog,
            &opt_v,
            &[LlvmType::Ptr],
            0,
        );
        let pay = if ret_ty == LlvmType::Ptr {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw_pay);
            raw_pay
        } else {
            super::unboxed::emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &raw_pay,
                ret_ty,
                false,
            )
        };
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &opt_v);
        if self.catalog.is_managed(def_v.ty) {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &def_v);
        }
        let sb = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_join}"));
        self.fw.start_block(&l_none);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &opt_v);
        let nb = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_join}"));
        self.fw.start_block(&l_join);
        let res = self.fw.fresh_reg("owd.r");
        self.fw.emit(&format!(
            "{res} = phi {} [ {}, %{sb} ], [ {}, %{nb} ]",
            ret_ty.ir_name(),
            pay.repr,
            def_v.repr
        ));
        Ok(LlvmVal::new(ret_ty, res))
    }

    /// Fuses `"ascii-prefix" ++ show (x : Int)` into a single allocation via
    /// `flick_utf16_prefix_i64` (zero intermediate string or cross-CGU call).
    pub(super) fn try_lower_prefix_show_int_concat(
        &mut self,
        lhs: &SpecExpr,
        rhs: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if self.active_arena_for(whole).is_some() {
            return Ok(None);
        }
        let SpecExprKind::Lit(Lit::String(prefix)) = &strip_wrappers(lhs).kind else {
            return Ok(None);
        };
        if !prefix.is_ascii() {
            return Ok(None);
        }
        let Some(int_arg) = self.extract_show_int_arg(rhs) else {
            return Ok(None);
        };
        let v = self.lower_expr_live(int_arg, live_after)?;
        let iv = self.coerce(v, LlvmType::I32);
        Ok(Some(self.emit_utf16_prefix_i32_val(prefix, &iv)))
    }

    fn extract_show_int_arg<'e>(&self, expr: &'e SpecExpr) -> Option<&'e SpecExpr> {
        let stripped = strip_wrappers(expr);
        let SpecExprKind::App { func, arg, .. } = &stripped.kind else {
            return None;
        };
        let SpecExprKind::CallDirect { target, dicts } = &strip_wrappers(func).kind else {
            return None;
        };
        if !dicts.is_empty() {
            return None;
        }
        let def = self.specialized.definitions.get(target)?;
        let is_show_int = def
            .direct_method
            .as_ref()
            .is_some_and(|((m, i), meth, _)| m == "Instances" && i == "Show Int" && meth == "show");
        is_show_int.then_some(arg.as_ref())
    }

    fn unboxed_option_int_agg(&mut self, ty: Option<&TypeRef>) -> Option<AggId> {
        let t = ty?;
        let IrType::Named { module, name, args } = &**t else {
            return None;
        };
        if lang_of(self.program, module, name) != Some(Lang::Option) {
            return None;
        }
        let [inner] = args.as_slice() else {
            return None;
        };
        let IrType::Named {
            module: im,
            name: iname,
            args: iargs,
        } = &**inner
        else {
            return None;
        };
        if !iargs.is_empty() || lang_of(self.program, im, iname) != Some(Lang::Int) {
            return None;
        }
        let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t) else {
            return None;
        };
        matches!(
            self.catalog.get(agg_id).kind,
            AggKind::OptionTag {
                payload_ty: LlvmType::I32,
                ..
            }
        )
        .then_some(agg_id)
    }

    fn emit_utf16_from_i32_val(&mut self, iv: &LlvmVal) -> LlvmVal {
        self.rt.require_utf16(self.mw);
        let ext = self.fw.fresh_reg("si.ext");
        let out = self.fw.fresh_reg("si.str");
        self.fw
            .emit(&format!("{ext} = sext i32 {} to i64", iv.repr));
        self.fw.emit(&format!(
            "{out} = call ptr @flick_utf16_from_i64(i64 {ext})"
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }

    fn emit_utf16_prefix_i32_val(&mut self, prefix: &str, iv: &LlvmVal) -> LlvmVal {
        self.rt.require_utf16(self.mw);
        self.mw.declare_extern(
            "flick_utf16_prefix_i64",
            "declare noalias ptr @flick_utf16_prefix_i64(ptr nocapture readonly, i32, i64) nounwind willreturn",
        );
        let cstr = self.intern_cstr(prefix);
        let ext = self.fw.fresh_reg("spi.ext");
        let out = self.fw.fresh_reg("spi.str");
        self.fw
            .emit(&format!("{ext} = sext i32 {} to i64", iv.repr));
        self.fw.emit(&format!(
            "{out} = call ptr @flick_utf16_prefix_i64(ptr {cstr}, i32 {}, i64 {ext})",
            prefix.len()
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }

    fn emit_show_option_int(&mut self, opt: &LlvmVal, agg_id: AggId) -> LlvmVal {
        let some_tag = self.option_ctor_tag_pub("Some").unwrap_or(0);
        let is_some = emit_test_unboxed_tag(self.catalog, &mut self.fw, opt, agg_id, some_tag);
        let l_some = self.fw.fresh_label("soi.s");
        let l_none = self.fw.fresh_label("soi.n");
        let l_join = self.fw.fresh_label("soi.j");
        self.fw.emit_term(&format!(
            "br i1 {}, label %{l_some}, label %{l_none}",
            is_some.repr
        ));
        self.fw.start_block(&l_some);
        let pay = emit_extract_unboxed_field(self.catalog, &mut self.fw, opt, agg_id, some_tag, 0);
        let some_str = self.emit_utf16_prefix_i32_val("Some ", &pay);
        let sb = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_join}"));
        self.fw.start_block(&l_none);
        let none_str = self.rt.emit_utf16_literal(self.mw, &mut self.fw, "None");
        let nb = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_join}"));
        self.fw.start_block(&l_join);
        let res = self.fw.fresh_reg("soi.res");
        self.fw.emit(&format!(
            "{res} = phi ptr [ {}, %{sb} ], [ {}, %{nb} ]",
            some_str.repr, none_str.repr
        ));
        LlvmVal::new(LlvmType::Ptr, res)
    }

    fn emit_compare_option_int(&mut self, a: &LlvmVal, b: &LlvmVal, agg_id: AggId) -> LlvmVal {
        let some_tag = self.option_ctor_tag_pub("Some").unwrap_or(0);
        let a_ok = emit_test_unboxed_tag(self.catalog, &mut self.fw, a, agg_id, some_tag);
        let b_ok = emit_test_unboxed_tag(self.catalog, &mut self.fw, b, agg_id, some_tag);
        let av = emit_extract_unboxed_field(self.catalog, &mut self.fw, a, agg_id, some_tag, 0);
        let bv = emit_extract_unboxed_field(self.catalog, &mut self.fw, b, agg_id, some_tag, 0);
        // Tag compare first: None (false=0) < Some (true=1).
        let t_less = self.fw.fresh_reg("coi.tlt");
        let t_more = self.fw.fresh_reg("coi.tgt");
        let v_less = self.fw.fresh_reg("coi.vlt");
        let v_more = self.fw.fresh_reg("coi.vgt");
        let val_eg = self.fw.fresh_reg("coi.veg");
        let val_cmp = self.fw.fresh_reg("coi.vcmp");
        let both_some = self.fw.fresh_reg("coi.bs");
        let eq_tags = self.fw.fresh_reg("coi.st");
        let non_lt = self.fw.fresh_reg("coi.nlt");
        let res = self.fw.fresh_reg("coi.res");
        self.fw.emit(&format!(
            "{t_less} = icmp ult i1 {}, {}",
            a_ok.repr, b_ok.repr
        ));
        self.fw.emit(&format!(
            "{t_more} = icmp ugt i1 {}, {}",
            a_ok.repr, b_ok.repr
        ));
        self.fw
            .emit(&format!("{v_less} = icmp slt i32 {}, {}", av.repr, bv.repr));
        self.fw
            .emit(&format!("{v_more} = icmp sgt i32 {}, {}", av.repr, bv.repr));
        self.fw
            .emit(&format!("{val_eg} = select i1 {v_more}, i32 2, i32 1"));
        self.fw.emit(&format!(
            "{val_cmp} = select i1 {v_less}, i32 0, i32 {val_eg}"
        ));
        self.fw.emit(&format!(
            "{both_some} = and i1 {}, {}",
            a_ok.repr, b_ok.repr
        ));
        self.fw.emit(&format!(
            "{eq_tags} = select i1 {both_some}, i32 {val_cmp}, i32 1"
        ));
        self.fw.emit(&format!(
            "{non_lt} = select i1 {t_more}, i32 2, i32 {eq_tags}"
        ));
        self.fw
            .emit(&format!("{res} = select i1 {t_less}, i32 0, i32 {non_lt}"));
        LlvmVal::new(LlvmType::I32, res)
    }

    fn lower_literal_list_compare_opt_int(
        &mut self,
        la: &[SpecExpr],
        rb: &[SpecExpr],
        agg_id: AggId,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        // Evaluate elements in left-to-right order (preserving exact evaluation order)
        // then combine comparisons lexicographically without heap list allocations.
        let n = la.len();
        let mut lvals = Vec::with_capacity(n);
        let mut rvals = Vec::with_capacity(n);
        for i in 0..n {
            let mut lv = live_after.clone();
            for e in &la[i + 1..] {
                collect_used_locals(e, &self.direct_closures, &mut lv);
            }
            for e in rb {
                collect_used_locals(e, &self.direct_closures, &mut lv);
            }
            let v = self.lower_expr_live(&la[i], &lv)?;
            lvals.push(self.coerce(v, LlvmType::Agg(agg_id)));
        }
        for i in 0..n {
            let mut lv = live_after.clone();
            for e in &rb[i + 1..] {
                collect_used_locals(e, &self.direct_closures, &mut lv);
            }
            let v = self.lower_expr_live(&rb[i], &lv)?;
            rvals.push(self.coerce(v, LlvmType::Agg(agg_id)));
        }
        let mut acc = self.emit_compare_option_int(&lvals[n - 1], &rvals[n - 1], agg_id);
        for i in (0..n - 1).rev() {
            let c = self.emit_compare_option_int(&lvals[i], &rvals[i], agg_id);
            let is_eq = self.fw.fresh_reg("llc.eq");
            let sel = self.fw.fresh_reg("llc.s");
            self.fw
                .emit(&format!("{is_eq} = icmp eq i32 {}, 1", c.repr));
            self.fw.emit(&format!(
                "{sel} = select i1 {is_eq}, i32 {}, i32 {}",
                acc.repr, c.repr
            ));
            acc = LlvmVal::new(LlvmType::I32, sel);
        }
        Ok(acc)
    }
}
