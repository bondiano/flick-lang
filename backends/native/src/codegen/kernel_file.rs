//! Scoped POSIX file I/O (`fileOpen`, `fileReadHandle`, `fileRead`, `fileWrite`)
//! kernel lowering for `flick/native`.

use flick_backend_support::specialize::SpecExpr;

use super::CodegenError;
use super::expr::FnLower;
use super::kernel_par_tramp::pack_to_i64;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::TAG_ADT;
use super::types::LlvmType;

impl FnLower<'_> {
    pub(super) fn try_lower_file_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if fmod != "flick:rt" {
            return Ok(None);
        }
        match fname {
            "fileOpen" | "fileReadHandle" | "fileRead" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let (sym, err_ctor) = match fname {
                    "fileOpen" => ("flick_file_open", "OpenError"),
                    "fileReadHandle" => ("flick_file_read_handle", "ReadError"),
                    _ => ("flick_file_read", "ReadError"),
                };
                self.mw.declare_extern(
                    sym,
                    &format!("declare ptr @{sym}(ptr, ptr nocapture writeonly) nounwind"),
                );
                let arg = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let err_slot = self.fw.fresh_reg("fl.es");
                self.fw.emit_alloca(&err_slot, "ptr");
                self.fw.emit(&format!("store ptr null, ptr {err_slot}"));
                let res = self.fw.fresh_reg("fl.res");
                self.fw.emit(&format!(
                    "{res} = call ptr @{sym}(ptr {}, ptr {err_slot})",
                    arg.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arg);
                let is_null = self.fw.fresh_reg("fl.nil");
                self.fw
                    .emit(&format!("{is_null} = icmp eq ptr {res}, null"));
                self.emit_file_throw_if(&is_null, &err_slot, err_ctor);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, res)))
            }
            "fileWrite" if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                self.mw.declare_extern(
                    "flick_file_write",
                    "declare i32 @flick_file_write(ptr, ptr, ptr nocapture writeonly) nounwind",
                );
                let path = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let text = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let err_slot = self.fw.fresh_reg("flw.es");
                self.fw.emit_alloca(&err_slot, "ptr");
                self.fw.emit(&format!("store ptr null, ptr {err_slot}"));
                let ok = self.fw.fresh_reg("flw.ok");
                self.fw.emit(&format!(
                    "{ok} = call i32 @flick_file_write(ptr {}, ptr {}, ptr {err_slot})",
                    path.repr, text.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &path);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &text);
                let fail = self.fw.fresh_reg("flw.fl");
                self.fw.emit(&format!("{fail} = icmp eq i32 {ok}, 0"));
                self.emit_file_throw_if(&fail, &err_slot, "WriteError");
                Ok(Some(LlvmVal::unit()))
            }
            _ => Ok(None),
        }
    }

    fn emit_file_throw_if(&mut self, cond_reg: &str, err_slot: &str, ctor_name: &str) {
        let l_err = self.fw.fresh_label("fl.err");
        let l_ok = self.fw.fresh_label("fl.ok");
        self.fw
            .emit_term(&format!("br i1 {cond_reg}, label %{l_err}, label %{l_ok}"));
        self.fw.start_block(&l_err);
        let msg = self.fw.fresh_reg("fl.msg");
        self.fw.emit(&format!("{msg} = load ptr, ptr {err_slot}"));
        let tag = self.registry.lookup("File", ctor_name).map_or(0, |c| c.tag);
        let err_obj = self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            tag,
            &[LlvmVal::new(LlvmType::Ptr, msg)],
        );
        let (eb, ep) = pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &err_obj);
        self.fw
            .emit(&format!("call void @flick_err_throw(i64 {eb}, i32 {ep})"));
        self.fw.emit_term("unreachable");
        self.fw.start_block(&l_ok);
    }
}
