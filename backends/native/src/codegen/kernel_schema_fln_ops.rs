//! Exact `Fln.Value` bridge table (`@__flick_fln_ops`) constructors and runtime
//! FLN codec encode/decode calls for `flick/native`.

use std::fmt::Write as _;
use std::mem;

use flick_ir::{IrType, TypeRef};

use super::collections::collection_elem_layout;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::{TAG_ADT, TAG_LIST};
use super::types::LlvmType;
use super::unboxed::emit_construct_unboxed;

impl FnLower<'_> {
    fn ensure_fln_ops_global(&mut self) -> Option<String> {
        self.registry.lookup("Fln", "Unit")?;
        let sym = "__flick_fln_ops".to_owned();
        if !self.mw.emitted_helpers.insert(sym.clone()) {
            return Some(sym);
        }
        self.rt.require_schema_rt(self.mw);
        self.emit_fln_ops_helpers();
        let _ = writeln!(
            self.mw.globals,
            "@{sym} = internal constant [11 x ptr] [ptr @__fln_mk_unit, ptr @__fln_mk_bool, ptr @__fln_mk_int, ptr @__fln_mk_bigint, ptr @__fln_mk_float, ptr @__fln_mk_string, ptr @__fln_mk_tuple, ptr @__fln_mk_list, ptr @__fln_mk_record, ptr @__fln_mk_ctor, ptr @__fln_inspect]"
        );
        Some(sym)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "emits all Fln.Value constructor helpers matching exact catalog layouts"
    )]
    fn emit_fln_ops_helpers(&mut self) {
        let opt_suf_ty = self
            .registry
            .lookup("Fln", "Int")
            .and_then(|c| c.field_types.get(1).copied())
            .unwrap_or(LlvmType::Ptr);
        let pair_ty_ref = TypeRef::new(IrType::Tuple(vec![
            TypeRef::new(IrType::Named {
                module: "Prelude".into(),
                name: "String".into(),
                args: Vec::new(),
            }),
            TypeRef::new(IrType::Named {
                module: "Fln".into(),
                name: "Value".into(),
                args: Vec::new(),
            }),
        ]));
        let (pair_ty, pair_sz, pair_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            Some(&pair_ty_ref),
            self.rt.profile.pointer_bits,
        );

        let build_opt_suf = |this: &mut Self, suf_reg: &str| -> LlvmVal {
            if let LlvmType::Agg(agg_id) = opt_suf_ty {
                let is_some = this.fw.fresh_reg("fs.is");
                this.fw
                    .emit(&format!("{is_some} = icmp sge i32 {suf_reg}, 0"));
                let s0 = this.fw.fresh_reg("fs.s0");
                let s1 = this.fw.fresh_reg("fs.s1");
                let an = LlvmType::Agg(agg_id).ir_name();
                this.fw.emit(&format!(
                    "{s0} = insertvalue {an} zeroinitializer, i1 {is_some}, 0"
                ));
                this.fw
                    .emit(&format!("{s1} = insertvalue {an} {s0}, i32 {suf_reg}, 1"));
                LlvmVal::new(opt_suf_ty, s1)
            } else {
                let is_some = this.fw.fresh_reg("fs.is");
                this.fw
                    .emit(&format!("{is_some} = icmp sge i32 {suf_reg}, 0"));
                this.emit_cond_phi(
                    &is_some,
                    LlvmType::Ptr,
                    "fs",
                    |t| {
                        let b = super::unboxed::emit_box_value(
                            t.catalog,
                            t.mw,
                            t.rt,
                            &mut t.fw,
                            &LlvmVal::new(LlvmType::I32, suf_reg),
                        );
                        t.rt.emit_heap_aggregate(t.mw, &mut t.fw, t.catalog, TAG_ADT, 1, &[b])
                    },
                    |t| {
                        t.rt.emit_heap_aggregate(t.mw, &mut t.fw, t.catalog, TAG_ADT, 0, &[])
                    },
                )
            }
        };

        let saved = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let u = self
            .rt
            .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, 0, &[]);
        self.fw.emit_term(&format!("ret ptr {}", u.repr));
        let b0 = mem::replace(&mut self.fw, saved).into_body();
        self.mw
            .push_function(&format!("define internal ptr @__fln_mk_unit() {{\n{b0}}}"));

        let saved = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let b1 = self.fw.fresh_reg("fb");
        self.fw.emit(&format!("{b1} = icmp ne i32 %b, 0"));
        let b_ftys = self
            .registry
            .lookup("Fln", "Bool")
            .map_or(LlvmType::I1, |c| c.field_types[0]);
        let bv = self.coerce(LlvmVal::new(LlvmType::I1, b1), b_ftys);
        let obj =
            self.rt
                .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, 1, &[bv]);
        self.fw.emit_term(&format!("ret ptr {}", obj.repr));
        let b1_ir = mem::replace(&mut self.fw, saved).into_body();
        self.mw.push_function(&format!(
            "define internal ptr @__fln_mk_bool(i32 %b) {{\n{b1_ir}}}"
        ));

        let saved = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let opt = build_opt_suf(self, "%suf");
        let obj = self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            2,
            &[LlvmVal::new(LlvmType::Ptr, "%bi"), opt],
        );
        self.fw.emit_term(&format!("ret ptr {}", obj.repr));
        let b2 = mem::replace(&mut self.fw, saved).into_body();
        self.mw.push_function(&format!(
            "define internal ptr @__fln_mk_int(ptr %bi, i32 %suf) {{\n{b2}}}"
        ));

        for (fn_name, tag) in [
            ("__fln_mk_bigint", 3u32),
            ("__fln_mk_string", 5),
            ("__fln_mk_tuple", 6),
            ("__fln_mk_list", 7),
        ] {
            let saved = mem::take(&mut self.fw);
            self.fw.start_block("entry");
            let obj = self.rt.emit_heap_aggregate(
                self.mw,
                &mut self.fw,
                self.catalog,
                TAG_ADT,
                tag,
                &[LlvmVal::new(LlvmType::Ptr, "%p")],
            );
            self.fw.emit_term(&format!("ret ptr {}", obj.repr));
            let b = mem::replace(&mut self.fw, saved).into_body();
            self.mw
                .push_function(&format!("define internal ptr @{fn_name}(ptr %p) {{\n{b}}}"));
        }

        let saved = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let opt = build_opt_suf(self, "%suf");
        let obj = self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            4,
            &[LlvmVal::new(LlvmType::F64, "%d"), opt],
        );
        self.fw.emit_term(&format!("ret ptr {}", obj.repr));
        let b4 = mem::replace(&mut self.fw, saved).into_body();
        self.mw.push_function(&format!(
            "define internal ptr @__fln_mk_float(double %d, i32 %suf) {{\n{b4}}}"
        ));

        let saved = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let n = self.fw.fresh_reg("fr.n");
        self.fw
            .emit(&format!("{n} = call i32 @flick_array_len(ptr %ks)"));
        let out_arr =
            self.emit_array_new_for_layout(&n, &n, pair_ty, pair_sz, pair_kind, TAG_LIST, "fr.arr");
        let out_av = LlvmVal::new(LlvmType::Ptr, out_arr);
        let ip = self.fw.fresh_reg("fr.ip");
        self.fw.emit_alloca(&ip, "i32");
        self.fw.emit(&format!("store i32 0, ptr {ip}"));
        let lc = self.fw.fresh_label("fr.c");
        let lb = self.fw.fresh_label("fr.b");
        let le = self.fw.fresh_label("fr.e");
        self.fw.emit_term(&format!("br label %{lc}"));
        self.fw.start_block(&lc);
        let i = self.fw.fresh_reg("fr.i");
        let lt = self.fw.fresh_reg("fr.lt");
        self.fw.emit(&format!("{i} = load i32, ptr {ip}"));
        self.fw.emit(&format!("{lt} = icmp slt i32 {i}, {n}"));
        self.fw
            .emit_term(&format!("br i1 {lt}, label %{lb}, label %{le}"));
        self.fw.start_block(&lb);
        let kv = self.fw.fresh_reg("fr.k");
        let vv = self.fw.fresh_reg("fr.v");
        self.fw.emit(&format!(
            "{kv} = call ptr @flick_array_load_ptr_retained(ptr %ks, i32 {i})"
        ));
        self.fw.emit(&format!(
            "{vv} = call ptr @flick_array_load_ptr_retained(ptr %vs, i32 {i})"
        ));
        let pair = if let LlvmType::Agg(agg_id) = pair_ty {
            emit_construct_unboxed(
                self.catalog,
                &mut self.fw,
                agg_id,
                0,
                &[
                    LlvmVal::new(LlvmType::Ptr, kv),
                    LlvmVal::new(LlvmType::Ptr, vv),
                ],
            )
        } else {
            self.rt.emit_heap_aggregate(
                self.mw,
                &mut self.fw,
                self.catalog,
                TAG_ADT,
                0,
                &[
                    LlvmVal::new(LlvmType::Ptr, kv),
                    LlvmVal::new(LlvmType::Ptr, vv),
                ],
            )
        };
        super::collections::emit_array_element_store(
            self,
            &out_av,
            &LlvmVal::new(LlvmType::I32, i.clone()),
            pair,
            pair_ty,
            pair_sz,
            pair_kind,
        );
        let ni = self.fw.fresh_reg("fr.ni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {ip}"));
        self.fw.emit_term(&format!("br label %{lc}"));
        self.fw.start_block(&le);
        emit_release_val(
            self.catalog,
            self.mw,
            self.rt,
            &mut self.fw,
            &LlvmVal::new(LlvmType::Ptr, "%ks"),
        );
        emit_release_val(
            self.catalog,
            self.mw,
            self.rt,
            &mut self.fw,
            &LlvmVal::new(LlvmType::Ptr, "%vs"),
        );
        let rec =
            self.rt
                .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, 8, &[out_av]);
        self.fw.emit_term(&format!("ret ptr {}", rec.repr));
        let b8 = mem::replace(&mut self.fw, saved).into_body();
        self.mw.push_function(&format!(
            "define internal ptr @__fln_mk_record(ptr %ks, ptr %vs) {{\n{b8}}}"
        ));

        let saved = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let ptr_sz = u32::from(self.rt.profile.pointer_bits / 8);
        let empty_path =
            self.emit_array_new_for_layout("0", "0", LlvmType::Ptr, ptr_sz, 1, TAG_LIST, "fc.ep");
        let obj = self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            9,
            &[
                LlvmVal::new(LlvmType::Ptr, empty_path),
                LlvmVal::new(LlvmType::Ptr, "%name"),
                LlvmVal::new(LlvmType::Ptr, "%args"),
            ],
        );
        self.fw.emit_term(&format!("ret ptr {}", obj.repr));
        let b9 = mem::replace(&mut self.fw, saved).into_body();
        self.mw.push_function(&format!(
            "define internal ptr @__fln_mk_ctor(ptr %name, ptr %args) {{\n{b9}}}"
        ));

        self.emit_fln_inspect_helper(opt_suf_ty, pair_ty, pair_sz, pair_kind);
    }

    pub(super) fn emit_rt_fln_encode_call(
        &mut self,
        codec: &LlvmVal,
        val: &LlvmVal,
        val_ty: Option<&TypeRef>,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_schema_rt(self.mw);
        let Some(ops) = self.ensure_fln_ops_global() else {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, codec);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
            let msg = self
                .rt
                .emit_utf16_literal(self.mw, &mut self.fw, "Fln.Value missing");
            return self.emit_schema_error_result(msg, "(root)", ret_ty);
        };
        let cp = self.coerce(codec.clone(), LlvmType::Ptr);
        let boxed = self.emit_box_large_agg_if_needed(val.clone(), val_ty);
        let os = self.fw.fresh_reg("fe.o");
        let ps = self.fw.fresh_reg("fe.p");
        let ms = self.fw.fresh_reg("fe.m");
        self.fw.emit_alloca(&os, "ptr");
        self.fw.emit_alloca(&ps, "ptr");
        self.fw.emit_alloca(&ms, "ptr");
        self.fw.emit(&format!("store ptr null, ptr {os}"));
        self.fw.emit(&format!("store ptr null, ptr {ps}"));
        self.fw.emit(&format!("store ptr null, ptr {ms}"));
        let ok = self.fw.fresh_reg("fe.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @flick_codec_rt_encode_fln(ptr {}, ptr {}, ptr @{ops}, ptr {os}, ptr {ps}, ptr {ms})",
            cp.repr, boxed.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cp);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &boxed);
        self.emit_rt_codec_result(&ok, &os, &ps, &ms, None, ret_ty)
    }

    pub(super) fn emit_rt_fln_decode_call(
        &mut self,
        codec: &LlvmVal,
        input: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_schema_rt(self.mw);
        let Some(ops) = self.ensure_fln_ops_global() else {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, codec);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, input);
            let msg = self
                .rt
                .emit_utf16_literal(self.mw, &mut self.fw, "Fln.Value missing");
            return self.emit_schema_error_result(msg, "(root)", ret_ty);
        };
        let cp = self.coerce(codec.clone(), LlvmType::Ptr);
        let inp = self.coerce(input.clone(), LlvmType::Ptr);
        let os = self.fw.fresh_reg("fd.o");
        let ps = self.fw.fresh_reg("fd.p");
        let ms = self.fw.fresh_reg("fd.m");
        self.fw.emit_alloca(&os, "ptr");
        self.fw.emit_alloca(&ps, "ptr");
        self.fw.emit_alloca(&ms, "ptr");
        self.fw.emit(&format!("store ptr null, ptr {os}"));
        self.fw.emit(&format!("store ptr null, ptr {ps}"));
        self.fw.emit(&format!("store ptr null, ptr {ms}"));
        let ok = self.fw.fresh_reg("fd.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @flick_codec_rt_decode_fln(ptr {}, ptr {}, ptr @{ops}, ptr {os}, ptr {ps}, ptr {ms})",
            cp.repr, inp.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cp);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &inp);
        let ok_ty = ret_ty.and_then(|t| match &*self.unfold_ty(t) {
            IrType::Named { args, .. } if args.len() == 2 => Some(args[1].clone()),
            _ => None,
        });
        self.emit_rt_codec_result(&ok, &os, &ps, &ms, ok_ty.as_ref(), ret_ty)
    }
}
