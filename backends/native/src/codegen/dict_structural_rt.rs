//! First-class runtime dictionary materialization for `SpecDict::Structural`
//! (`Show`, `Eq`, `Ord`, `Hash`) when passed to polymorphic functions.
//!
//! Works uniformly over both `FLICK_TAG_DICT` boxed records and uniformly-boxed
//! `TAG_ADT` tuples via `flick_struct_{is_dict,key_utf16,field_at}`.

use std::collections::BTreeSet;
use std::slice;

use flick_backend_support::specialize::SpecDict;
use flick_ir::Span;

use super::CodegenError;
use super::closure::emit_curried_closure_call_in_fw;
use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::LlvmType;
use super::unboxed::{emit_box_value, emit_unbox_value};

impl FnLower<'_> {
    /// Materializes `SpecDict::Structural { class, fields }` as an owned `flick_dict_t*`
    /// carrying boxed method closures (`show`, `eq`, `compare` + `$Eq`, `hash`).
    pub(super) fn lower_structural_runtime_dict(
        &mut self,
        class: &str,
        fields: &[SpecDict],
        live_after: &BTreeSet<String>,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        self.rt.require_dict(self.mw);
        let mut fdicts = Vec::with_capacity(fields.len());
        for f in fields {
            fdicts.push(self.lower_spec_dict(f, live_after, span)?);
        }
        let cap = if matches!(class, "Ord" | "Hash") {
            2u32
        } else {
            1u32
        };
        let d = self.fw.fresh_reg("sdict.rt");
        self.fw
            .emit(&format!("{d} = call ptr @flick_dict_new(i32 {cap})"));
        let set_entry = |this: &mut Self, key: &str, val: &LlvmVal| {
            let k = this.intern_cstr(key);
            this.fw.emit(&format!(
                "call void @flick_dict_set(ptr {d}, ptr {k}, ptr {})",
                val.repr
            ));
            emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, val);
        };
        match class {
            "Show" => {
                let cl = self.emit_rt_struct_show_closure(&fdicts);
                set_entry(self, "show", &cl);
            }
            "Eq" => {
                let cl = self.emit_rt_struct_binary_cmp(&fdicts, false);
                set_entry(self, "eq", &cl);
            }
            "Ord" => {
                let cl = self.emit_rt_struct_binary_cmp(&fdicts, true);
                set_entry(self, "compare", &cl);
                let eq_fields: Vec<SpecDict> = fields
                    .iter()
                    .map(|f| SpecDict::Super {
                        dict: Box::new(f.clone()),
                        class: "Eq".to_owned(),
                    })
                    .collect();
                let eq_dict =
                    self.lower_structural_runtime_dict("Eq", &eq_fields, live_after, span)?;
                set_entry(self, "$Eq", &eq_dict);
            }
            "Hash" => {
                let cl = self.emit_rt_struct_hash_closure(&fdicts);
                set_entry(self, "hash", &cl);
                let eq_fields: Vec<SpecDict> = fields
                    .iter()
                    .map(|f| SpecDict::Super {
                        dict: Box::new(f.clone()),
                        class: "Eq".to_owned(),
                    })
                    .collect();
                let eq_dict =
                    self.lower_structural_runtime_dict("Eq", &eq_fields, live_after, span)?;
                set_entry(self, "$Eq", &eq_dict);
            }
            _ => {
                for fd in &fdicts {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, fd);
                }
            }
        }
        Ok(LlvmVal::new(LlvmType::Ptr, d))
    }

    fn call_struct_field_method(
        &mut self,
        fw: &mut FuncWriter,
        cl: &LlvmVal,
        env_tys: &[LlvmType],
        idx: usize,
        key_sym: &str,
        args: &[LlvmVal],
    ) -> LlvmVal {
        let fd = self
            .rt
            .emit_load_aggregate_field(fw, self.catalog, cl, env_tys, idx + 1);
        let mfn = fw.fresh_reg("sm.fn");
        fw.emit(&format!(
            "{mfn} = call ptr @flick_dict_get(ptr {}, ptr {key_sym})",
            fd.repr
        ));
        let mfn_v = LlvmVal::new(LlvmType::Ptr, mfn);
        let out = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            fw,
            &mfn_v,
            args,
            LlvmType::Ptr,
        );
        emit_release_val(self.catalog, self.mw, self.rt, fw, &mfn_v);
        out
    }

    fn append_acc_utf16(&mut self, fw: &mut FuncWriter, acc_slot: &str, rhs: &LlvmVal) {
        let cur = fw.fresh_reg("ss.c");
        fw.emit(&format!("{cur} = load ptr, ptr {acc_slot}"));
        let nxt =
            self.rt
                .emit_utf16_concat_owned(self.mw, fw, &LlvmVal::new(LlvmType::Ptr, cur), rhs);
        fw.emit(&format!("store ptr {}, ptr {acc_slot}", nxt.repr));
    }

    fn emit_rt_struct_show_closure(&mut self, fdicts: &[LlvmVal]) -> LlvmVal {
        let n = fdicts.len();
        let name = format!("__flick_struct_show_n{n}");
        if self.mw.emitted_helpers.insert(name.clone()) {
            let mut fw = FuncWriter::new();
            fw.start_block("entry");
            let is_d = fw.fresh_reg("ss.isd");
            let is_rec = fw.fresh_reg("ss.rec");
            fw.emit(&format!(
                "{is_d} = call i32 @flick_struct_is_dict(ptr %p.0)"
            ));
            fw.emit(&format!("{is_rec} = icmp ne i32 {is_d}, 0"));
            let p0 = LlvmVal::new(LlvmType::Ptr, "%p.0");
            if n == 0 {
                let r_emp = self.rt.emit_utf16_literal(self.mw, &mut fw, "{  }");
                let t_emp = self.rt.emit_utf16_literal(self.mw, &mut fw, "()");
                let out = fw.fresh_reg("ss.z");
                fw.emit(&format!(
                    "{out} = select i1 {is_rec}, ptr {}, ptr {}",
                    r_emp.repr, t_emp.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &p0);
                fw.emit_term(&format!("ret ptr {out}"));
            } else {
                let env_tys = vec![LlvmType::Ptr; 1 + n];
                let cl = LlvmVal::new(LlvmType::Ptr, "%cl.env");
                let ropen = self.rt.emit_utf16_literal(self.mw, &mut fw, "{ ");
                let topen = self.rt.emit_utf16_literal(self.mw, &mut fw, "(");
                let open_sel = fw.fresh_reg("ss.op");
                fw.emit(&format!(
                    "{open_sel} = select i1 {is_rec}, ptr {}, ptr {}",
                    ropen.repr, topen.repr
                ));
                let acc_slot = fw.fresh_reg("ss.acc");
                fw.emit_alloca(&acc_slot, "ptr");
                fw.emit(&format!("store ptr {open_sel}, ptr {acc_slot}"));
                let comma = self.rt.emit_utf16_literal(self.mw, &mut fw, ", ");
                let eq_sep = self.rt.emit_utf16_literal(self.mw, &mut fw, " = ");
                let k_show = self.intern_cstr("show");

                for i in 0..n {
                    if i > 0 {
                        self.append_acc_utf16(&mut fw, &acc_slot, &comma);
                    }
                    let l_rk = fw.fresh_label("ss.rk");
                    let l_nf = fw.fresh_label("ss.nf");
                    fw.emit_term(&format!("br i1 {is_rec}, label %{l_rk}, label %{l_nf}"));
                    fw.start_block(&l_rk);
                    let key_u = fw.fresh_reg("ss.ku");
                    fw.emit(&format!(
                        "{key_u} = call ptr @flick_struct_key_utf16(ptr %p.0, i32 {i})"
                    ));
                    let kv = LlvmVal::new(LlvmType::Ptr, key_u);
                    self.append_acc_utf16(&mut fw, &acc_slot, &kv);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &kv);
                    self.append_acc_utf16(&mut fw, &acc_slot, &eq_sep);
                    fw.emit_term(&format!("br label %{l_nf}"));

                    fw.start_block(&l_nf);
                    let fld = fw.fresh_reg("ss.f");
                    fw.emit(&format!(
                        "{fld} = call ptr @flick_struct_field_at(ptr %p.0, i32 {i})"
                    ));
                    let shown = self.call_struct_field_method(
                        &mut fw,
                        &cl,
                        &env_tys,
                        i,
                        &k_show,
                        &[LlvmVal::new(LlvmType::Ptr, fld)],
                    );
                    self.append_acc_utf16(&mut fw, &acc_slot, &shown);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &shown);
                }
                let rclose = self.rt.emit_utf16_literal(self.mw, &mut fw, " }");
                let tclose = self.rt.emit_utf16_literal(self.mw, &mut fw, ")");
                let close_sel = fw.fresh_reg("ss.cl");
                fw.emit(&format!(
                    "{close_sel} = select i1 {is_rec}, ptr {}, ptr {}",
                    rclose.repr, tclose.repr
                ));
                self.append_acc_utf16(&mut fw, &acc_slot, &LlvmVal::new(LlvmType::Ptr, close_sel));
                let done = fw.fresh_reg("ss.dn");
                fw.emit(&format!("{done} = load ptr, ptr {acc_slot}"));
                emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &p0);
                fw.emit_term(&format!("ret ptr {done}"));
            }
            self.mw.push_function(&format!(
                "define internal ptr @{name}(ptr %cl.env, ptr %p.0) {{\n{fw}}}"
            ));
        }
        let entry = LlvmVal::new(LlvmType::Ptr, format!("@{name}"));
        self.rt
            .emit_closure_heap_aggregate(self.mw, &mut self.fw, self.catalog, &entry, fdicts)
    }

    fn emit_rt_struct_binary_step1(&mut self, step2_sym: &str, fdicts: &[LlvmVal]) -> LlvmVal {
        let n = fdicts.len();
        let name = format!("__flick_struct_bin1_{step2_sym}");
        if self.mw.emitted_helpers.insert(name.clone()) {
            let mut fw = FuncWriter::new();
            fw.start_block("entry");
            let env_tys = vec![LlvmType::Ptr; 1 + n];
            let cl = LlvmVal::new(LlvmType::Ptr, "%cl.env");
            let mut caps = Vec::with_capacity(n + 1);
            for i in 0..n {
                let fd =
                    self.rt
                        .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &env_tys, i + 1);
                emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &fd);
                caps.push(fd);
            }
            caps.push(LlvmVal::new(LlvmType::Ptr, "%p.0"));
            let entry2 = LlvmVal::new(LlvmType::Ptr, format!("@{step2_sym}"));
            let out =
                self.rt
                    .emit_closure_heap_aggregate(self.mw, &mut fw, self.catalog, &entry2, &caps);
            fw.emit_term(&format!("ret ptr {}", out.repr));
            self.mw.push_function(&format!(
                "define internal ptr @{name}(ptr %cl.env, ptr %p.0) {{\n{fw}}}"
            ));
        }
        let entry1 = LlvmVal::new(LlvmType::Ptr, format!("@{name}"));
        self.rt
            .emit_closure_heap_aggregate(self.mw, &mut self.fw, self.catalog, &entry1, fdicts)
    }

    fn emit_rt_struct_binary_cmp(&mut self, fdicts: &[LlvmVal], is_ord: bool) -> LlvmVal {
        let n = fdicts.len();
        let (tag, key, slot_ty, init_lit) = if is_ord {
            ("struct_ord2", "compare", LlvmType::I32, "1")
        } else {
            ("struct_eq2", "eq", LlvmType::I1, "false")
        };
        let step2 = format!("__flick_{tag}_n{n}");
        if self.mw.emitted_helpers.insert(step2.clone()) {
            let mut fw = FuncWriter::new();
            fw.start_block("entry");
            let env_tys = vec![LlvmType::Ptr; 2 + n];
            let cl = LlvmVal::new(LlvmType::Ptr, "%cl.env");
            let lhs =
                self.rt
                    .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &env_tys, 1 + n);
            let rhs = LlvmVal::new(LlvmType::Ptr, "%p.0");
            let res_slot = fw.fresh_reg("sc.r");
            fw.emit_alloca(&res_slot, &slot_ty.ir_name());
            fw.emit(&format!(
                "store {} {init_lit}, ptr {res_slot}",
                slot_ty.ir_name()
            ));
            let lbl_done = fw.fresh_label("sc.done");
            let k_sym = self.intern_cstr(key);
            for i in 0..n {
                let lf = fw.fresh_reg("sc.lf");
                let rf = fw.fresh_reg("sc.rf");
                fw.emit(&format!(
                    "{lf} = call ptr @flick_struct_field_at(ptr {}, i32 {i})",
                    lhs.repr
                ));
                fw.emit(&format!(
                    "{rf} = call ptr @flick_struct_field_at(ptr %p.0, i32 {i})"
                ));
                let boxed_res = self.call_struct_field_method(
                    &mut fw,
                    &cl,
                    &env_tys,
                    i,
                    &k_sym,
                    &[
                        LlvmVal::new(LlvmType::Ptr, lf),
                        LlvmVal::new(LlvmType::Ptr, rf),
                    ],
                );
                let unboxed = emit_unbox_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut fw,
                    &boxed_res,
                    slot_ty,
                    true,
                );
                let cont_cond = if is_ord {
                    fw.emit(&format!("store i32 {}, ptr {res_slot}", unboxed.repr));
                    let is_eq = fw.fresh_reg("sc.eq");
                    fw.emit(&format!("{is_eq} = icmp eq i32 {}, 1", unboxed.repr));
                    is_eq
                } else {
                    unboxed.repr
                };
                let lbl_next = fw.fresh_label("sc.nxt");
                fw.emit_term(&format!(
                    "br i1 {cont_cond}, label %{lbl_next}, label %{lbl_done}"
                ));
                fw.start_block(&lbl_next);
            }
            if !is_ord {
                fw.emit(&format!("store i1 true, ptr {res_slot}"));
            }
            fw.emit_term(&format!("br label %{lbl_done}"));
            fw.start_block(&lbl_done);
            emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &rhs);
            let out_v = fw.fresh_reg("sc.out");
            fw.emit(&format!(
                "{out_v} = load {}, ptr {res_slot}",
                slot_ty.ir_name()
            ));
            let boxed = emit_box_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut fw,
                &LlvmVal::new(slot_ty, out_v),
            );
            fw.emit_term(&format!("ret ptr {}", boxed.repr));
            self.mw.push_function(&format!(
                "define internal ptr @{step2}(ptr %cl.env, ptr %p.0) {{\n{fw}}}"
            ));
        }
        self.emit_rt_struct_binary_step1(&step2, fdicts)
    }

    fn emit_rt_struct_hash_closure(&mut self, fdicts: &[LlvmVal]) -> LlvmVal {
        let n = fdicts.len();
        let name = format!("__flick_struct_hash_n{n}");
        if self.mw.emitted_helpers.insert(name.clone()) {
            let mut fw = FuncWriter::new();
            fw.start_block("entry");
            let env_tys = vec![LlvmType::Ptr; 1 + n];
            let cl = LlvmVal::new(LlvmType::Ptr, "%cl.env");
            let p0 = LlvmVal::new(LlvmType::Ptr, "%p.0");
            let k_hash = self.intern_cstr("hash");
            let mut h = LlvmVal::new(LlvmType::I32, "11");
            for i in 0..n {
                let fld = fw.fresh_reg("sh.f");
                fw.emit(&format!(
                    "{fld} = call ptr @flick_struct_field_at(ptr %p.0, i32 {i})"
                ));
                let boxed_h = self.call_struct_field_method(
                    &mut fw,
                    &cl,
                    &env_tys,
                    i,
                    &k_hash,
                    slice::from_ref(&LlvmVal::new(LlvmType::Ptr, fld)),
                );
                let fh = emit_unbox_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut fw,
                    &boxed_h,
                    LlvmType::I32,
                    true,
                );
                let mul = fw.fresh_reg("sh.mul");
                let add = fw.fresh_reg("sh.add");
                fw.emit(&format!("{mul} = mul i32 {}, 31", h.repr));
                fw.emit(&format!("{add} = add i32 {mul}, {}", fh.repr));
                h = LlvmVal::new(LlvmType::I32, add);
            }
            emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &p0);
            let boxed = emit_box_value(self.catalog, self.mw, self.rt, &mut fw, &h);
            fw.emit_term(&format!("ret ptr {}", boxed.repr));
            self.mw.push_function(&format!(
                "define internal ptr @{name}(ptr %cl.env, ptr %p.0) {{\n{fw}}}"
            ));
        }
        let entry = LlvmVal::new(LlvmType::Ptr, format!("@{name}"));
        self.rt
            .emit_closure_heap_aggregate(self.mw, &mut self.fw, self.catalog, &entry, fdicts)
    }
}
