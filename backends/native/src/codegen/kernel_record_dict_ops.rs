//! Higher-order `Record.ReadonlyRecord` operations (`replace`, `modify`,
//! `isSubrecordBy`, `flickMakeEquivalence`) and shared dict helpers.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::closure::lower_closure_call;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::LlvmType;
use super::unboxed::{emit_box_value, emit_extract_unboxed_field, emit_unbox_value};

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches higher-order ReadonlyRecord update and equivalence kernels"
    )]
    pub(super) fn try_lower_record_dict_ext_foreign(
        &mut self,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> Option<LlvmVal> {
        match fname {
            "replace" if evaled.len() == 3 => {
                let k = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let v = self.ro_box_if_needed(&evaled[1]);
                let d = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let h = self.fw.fresh_reg("rorp.h");
                let ok = self.fw.fresh_reg("rorp.b");
                self.fw.emit(&format!(
                    "{h} = call i32 @flick_dict_ro_has(ptr {}, ptr {})",
                    d.repr, k.repr
                ));
                self.fw.emit(&format!("{ok} = icmp ne i32 {h}, 0"));
                let out = self.emit_cond_option(&ok, ret_ty, |this| {
                    let nd = this.fw.fresh_reg("rorp.d");
                    this.fw.emit(&format!(
                        "{nd} = call ptr @flick_dict_ro_clone_set(ptr {}, ptr {}, ptr {})",
                        d.repr, k.repr, v.repr
                    ));
                    LlvmVal::new(LlvmType::Ptr, nd)
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &k);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                Some(out)
            }
            "modify" if evaled.len() == 3 => {
                let k = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let f = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let d = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let raw = self.fw.fresh_reg("rom.p");
                let ok = self.fw.fresh_reg("rom.ok");
                self.fw.emit(&format!(
                    "{raw} = call ptr @flick_dict_ro_get(ptr {}, ptr {})",
                    d.repr, k.repr
                ));
                self.fw.emit(&format!("{ok} = icmp ne ptr {raw}, null"));
                let (fp, fr) = self.resolve_cb_param_ret(raw_args[1], LlvmType::Ptr, LlvmType::Ptr);
                let out = self.emit_cond_option(&ok, ret_ty, |this| {
                    let old_v =
                        this.ro_unbox_if_needed(LlvmVal::new(LlvmType::Ptr, raw.clone()), fp);
                    let new_v = lower_closure_call(this, &f, &[old_v], fr);
                    let nb = this.ro_box_if_needed(&new_v);
                    let nd = this.fw.fresh_reg("rom.d");
                    this.fw.emit(&format!(
                        "{nd} = call ptr @flick_dict_ro_clone_set(ptr {}, ptr {}, ptr {})",
                        d.repr, k.repr, nb.repr
                    ));
                    emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, &nb);
                    LlvmVal::new(LlvmType::Ptr, nd)
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &k);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &f);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                Some(out)
            }
            "isSubrecordBy" | "flickMakeEquivalence" if evaled.len() == 3 => {
                let same = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let (lhs, rhs) = if fname == "isSubrecordBy" {
                    (
                        self.coerce(evaled[2].clone(), LlvmType::Ptr),
                        self.coerce(evaled[1].clone(), LlvmType::Ptr),
                    )
                } else {
                    (
                        self.coerce(evaled[1].clone(), LlvmType::Ptr),
                        self.coerce(evaled[2].clone(), LlvmType::Ptr),
                    )
                };
                let (p0, p1, fr) = raw_args[0].ty.as_ref().map_or(
                    (LlvmType::Ptr, LlvmType::Ptr, LlvmType::I1),
                    |fty| {
                        let (ps, r) = super::types::split_fun_type(fty, 2);
                        let t0 = ps.first().map_or(LlvmType::Ptr, |t| {
                            self.catalog.resolve_type(self.program, t)
                        });
                        let t1 = ps.get(1).map_or(LlvmType::Ptr, |t| {
                            self.catalog.resolve_type(self.program, t)
                        });
                        (t0, t1, self.catalog.resolve_type(self.program, &r))
                    },
                );
                let nl = self.fw.fresh_reg("roeq.nl");
                let nr = self.fw.fresh_reg("roeq.nr");
                self.fw.emit(&format!(
                    "{nl} = call i32 @flick_dict_ro_len(ptr {})",
                    lhs.repr
                ));
                self.fw.emit(&format!(
                    "{nr} = call i32 @flick_dict_ro_len(ptr {})",
                    rhs.repr
                ));
                let ok_slot = self.fw.fresh_reg("roeq.ok");
                self.fw.emit_alloca(&ok_slot, "i1");
                if fname == "flickMakeEquivalence" {
                    let eq_n = self.fw.fresh_reg("roeq.en");
                    self.fw.emit(&format!("{eq_n} = icmp eq i32 {nl}, {nr}"));
                    self.fw.emit(&format!("store i1 {eq_n}, ptr {ok_slot}"));
                } else {
                    self.fw.emit(&format!("store i1 true, ptr {ok_slot}"));
                }
                self.emit_ro_idx_loop(&nl, |this, i| {
                    let cur_ok = this.fw.fresh_reg("roeq.c");
                    this.fw.emit(&format!("{cur_ok} = load i1, ptr {ok_slot}"));
                    let l_chk = this.fw.fresh_label("roeq.chk");
                    let l_skp = this.fw.fresh_label("roeq.skp");
                    this.fw
                        .emit_term(&format!("br i1 {cur_ok}, label %{l_chk}, label %{l_skp}"));
                    this.fw.start_block(&l_chk);
                    let k = this.fw.fresh_reg("roeq.k");
                    let vr = this.fw.fresh_reg("roeq.vr");
                    this.fw.emit(&format!(
                        "{k} = call ptr @flick_dict_ro_key_at(ptr {}, i32 {i})",
                        lhs.repr
                    ));
                    this.fw.emit(&format!(
                        "{vr} = call ptr @flick_dict_ro_get(ptr {}, ptr {k})",
                        rhs.repr
                    ));
                    emit_release_val(
                        this.catalog,
                        this.mw,
                        this.rt,
                        &mut this.fw,
                        &LlvmVal::new(LlvmType::Ptr, k),
                    );
                    let found = this.fw.fresh_reg("roeq.f");
                    this.fw.emit(&format!("{found} = icmp ne ptr {vr}, null"));
                    let l_hit = this.fw.fresh_label("roeq.hit");
                    let l_mis = this.fw.fresh_label("roeq.mis");
                    this.fw
                        .emit_term(&format!("br i1 {found}, label %{l_hit}, label %{l_mis}"));
                    this.fw.start_block(&l_hit);
                    let vl = this.fw.fresh_reg("roeq.vl");
                    this.fw.emit(&format!(
                        "{vl} = call ptr @flick_dict_ro_val_at(ptr {}, i32 {i})",
                        lhs.repr
                    ));
                    let al = this.ro_unbox_if_needed(LlvmVal::new(LlvmType::Ptr, vl), p0);
                    let ar = this.ro_unbox_if_needed(LlvmVal::new(LlvmType::Ptr, vr), p1);
                    let eq_v = lower_closure_call(this, &same, &[al, ar], fr);
                    let eq_b = this.coerce(eq_v, LlvmType::I1);
                    this.fw
                        .emit(&format!("store i1 {}, ptr {ok_slot}", eq_b.repr));
                    this.fw.emit_term(&format!("br label %{l_skp}"));
                    this.fw.start_block(&l_mis);
                    this.fw.emit(&format!("store i1 false, ptr {ok_slot}"));
                    this.fw.emit_term(&format!("br label %{l_skp}"));
                    this.fw.start_block(&l_skp);
                });
                let res = self.fw.fresh_reg("roeq.res");
                self.fw.emit(&format!("{res} = load i1, ptr {ok_slot}"));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &same);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lhs);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rhs);
                Some(LlvmVal::new(LlvmType::I1, res))
            }
            _ => None,
        }
    }

    pub(super) fn ro_box_if_needed(&mut self, val: &LlvmVal) -> LlvmVal {
        if val.ty == LlvmType::Ptr {
            val.clone()
        } else {
            emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, val)
        }
    }

    pub(super) fn ro_unbox_if_needed(&mut self, val: LlvmVal, target: LlvmType) -> LlvmVal {
        if target == LlvmType::Ptr {
            val
        } else {
            emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &val,
                target,
                true,
            )
        }
    }

    pub(super) fn ro_val_type(&mut self, ty: Option<&TypeRef>) -> LlvmType {
        if let Some(IrType::Named { args, .. }) = ty.map(|t| &**t)
            && let Some(vt) = args.last()
        {
            return self.catalog.resolve_type(self.program, vt);
        }
        LlvmType::Ptr
    }

    pub(super) fn ro_extract_pair_kv(&mut self, pair: &LlvmVal) -> (LlvmVal, LlvmVal) {
        if let LlvmType::Agg(aid) = pair.ty {
            let k = emit_extract_unboxed_field(self.catalog, &mut self.fw, pair, aid, 0, 0);
            let v = emit_extract_unboxed_field(self.catalog, &mut self.fw, pair, aid, 0, 1);
            if self.catalog.is_managed(k.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &k);
            }
            if self.catalog.is_managed(v.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
            }
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, pair);
            (k, v)
        } else {
            let ft = [LlvmType::Ptr, LlvmType::Ptr];
            let k = self
                .rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, pair, &ft, 0);
            let v = self
                .rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, pair, &ft, 1);
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &k);
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, pair);
            (k, v)
        }
    }

    pub(super) fn emit_ro_idx_loop(&mut self, len_reg: &str, body: impl FnOnce(&mut Self, &str)) {
        let islot = self.fw.fresh_reg("rol.i");
        self.fw.emit_alloca(&islot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {islot}"));
        let lc = self.fw.fresh_label("rol.c");
        let lb = self.fw.fresh_label("rol.b");
        let ld = self.fw.fresh_label("rol.d");
        self.fw.emit_term(&format!("br label %{lc}"));
        self.fw.start_block(&lc);
        let i = self.fw.fresh_reg("rol.iv");
        let cmp = self.fw.fresh_reg("rol.lt");
        self.fw.emit(&format!("{i} = load i32, ptr {islot}"));
        self.fw
            .emit(&format!("{cmp} = icmp ult i32 {i}, {len_reg}"));
        self.fw
            .emit_term(&format!("br i1 {cmp}, label %{lb}, label %{ld}"));
        self.fw.start_block(&lb);
        body(self, &i);
        let ni = self.fw.fresh_reg("rol.ni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {islot}"));
        self.fw.emit_term(&format!("br label %{lc}"));
        self.fw.start_block(&ld);
    }
}
