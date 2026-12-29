//! Native POSIX `Gen.*` and `Test.*` kernel foreign lowering (`flick test --target native`).

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecDict, SpecExpr};

use super::CodegenError;
use super::collections::collection_item_type;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::types::LlvmType;

impl FnLower<'_> {
    fn require_test_decls(&mut self) {
        self.rt.require_test(self.mw);
        for (name, sig) in [
            ("flick_gen_constant", "declare ptr @flick_gen_constant(ptr)"),
            (
                "flick_gen_number",
                "declare ptr @flick_gen_number(double, double)",
            ),
            ("flick_gen_int", "declare ptr @flick_gen_int(i32, i32)"),
            ("flick_gen_bool", "declare ptr @flick_gen_bool()"),
            ("flick_gen_string", "declare ptr @flick_gen_string(i32)"),
            ("flick_gen_list", "declare ptr @flick_gen_list(i32, ptr)"),
            ("flick_gen_one_of", "declare ptr @flick_gen_one_of(ptr)"),
            ("flick_gen_pair", "declare ptr @flick_gen_pair(ptr, ptr)"),
            ("flick_gen_map", "declare ptr @flick_gen_map(ptr, ptr)"),
            (
                "flick_gen_function",
                "declare ptr @flick_gen_function(ptr, ptr)",
            ),
            ("flick_test_at", "declare ptr @flick_test_at(ptr, ptr)"),
            ("flick_test_pure", "declare ptr @flick_test_pure(ptr, ptr)"),
            (
                "flick_test_effect",
                "declare ptr @flick_test_effect(ptr, ptr)",
            ),
            (
                "flick_test_clock",
                "declare ptr @flick_test_clock(ptr, ptr)",
            ),
            (
                "flick_test_property",
                "declare ptr @flick_test_property(ptr, ptr, ptr)",
            ),
            (
                "flick_test_group",
                "declare ptr @flick_test_group(ptr, ptr)",
            ),
            (
                "flick_test_suite",
                "declare ptr @flick_test_suite(ptr, ptr, ptr)",
            ),
            ("flick_test_skip", "declare ptr @flick_test_skip(ptr)"),
            ("flick_test_only", "declare ptr @flick_test_only(ptr)"),
            ("flick_test_serial", "declare ptr @flick_test_serial(ptr)"),
            (
                "flick_test_timeout",
                "declare ptr @flick_test_timeout(double, ptr)",
            ),
            (
                "flick_test_before_all",
                "declare ptr @flick_test_before_all(ptr)",
            ),
            (
                "flick_test_before_each",
                "declare ptr @flick_test_before_each(ptr)",
            ),
            (
                "flick_test_after_each",
                "declare ptr @flick_test_after_each(ptr)",
            ),
            (
                "flick_test_after_all",
                "declare ptr @flick_test_after_all(ptr)",
            ),
            (
                "flick_test_fixture",
                "declare ptr @flick_test_fixture(ptr, ptr, ptr, i32)",
            ),
            (
                "flick_test_shared",
                "declare ptr @flick_test_shared(ptr, ptr, ptr, i32)",
            ),
            ("flick_test_share", "declare ptr @flick_test_share(ptr)"),
            ("flick_test_use", "declare ptr @flick_test_use(ptr)"),
            (
                "flick_test_adjust",
                "declare void @flick_test_adjust(double)",
            ),
            (
                "flick_test_set_time",
                "declare void @flick_test_set_time(double)",
            ),
        ] {
            self.mw.declare_extern(name, sig);
        }
    }

    #[expect(
        clippy::too_many_lines,
        clippy::too_many_arguments,
        reason = "dispatches all 10 Gen.* and 21 Test.* runtime intrinsics with class dicts"
    )]
    pub(super) fn try_lower_test_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        dicts: &[SpecDict],
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if fmod != "flick:rt" {
            return Ok(None);
        }
        let is_test_fn = matches!(
            fname,
            "genConstant"
                | "genNumber"
                | "genInt"
                | "genBool"
                | "genString"
                | "genList"
                | "genOneOf"
                | "genPair"
                | "genMap"
                | "genFunction"
                | "testAt"
                | "testPure"
                | "testEffect"
                | "testClock"
                | "testProperty"
                | "testGroup"
                | "testSuite"
                | "testSkip"
                | "testOnly"
                | "testSerial"
                | "testTimeout"
                | "testBeforeAll"
                | "testBeforeEach"
                | "testAfterEach"
                | "testAfterAll"
                | "testFixture"
                | "testShared"
                | "testShare"
                | "testUse"
                | "testAdjust"
                | "testSetTime"
        );
        if !is_test_fn {
            return Ok(None);
        }
        self.ensure_posix_par(whole.span)?;
        self.require_test_decls();

        let out = match fname {
            "genConstant" if evaled.len() == 1 => {
                let v = self.emit_box_test_val(evaled[0].clone(), raw_args[0].ty.as_ref());
                self.emit_test_call_ptr("flick_gen_constant", &[v])
            }
            "genNumber" if evaled.len() == 2 => {
                let lo = self.coerce(evaled[0].clone(), LlvmType::F64);
                let hi = self.coerce(evaled[1].clone(), LlvmType::F64);
                self.emit_test_call_ptr("flick_gen_number", &[lo, hi])
            }
            "genInt" if evaled.len() == 2 => {
                let lo = self.coerce(evaled[0].clone(), LlvmType::I32);
                let hi = self.coerce(evaled[1].clone(), LlvmType::I32);
                self.emit_test_call_ptr("flick_gen_int", &[lo, hi])
            }
            "genBool" if evaled.is_empty() => self.emit_test_call_ptr("flick_gen_bool", &[]),
            "genString" if evaled.len() == 1 => {
                let max = self.coerce(evaled[0].clone(), LlvmType::I32);
                self.emit_test_call_ptr("flick_gen_string", &[max])
            }
            "genList" if evaled.len() == 2 => {
                let max = self.coerce(evaled[0].clone(), LlvmType::I32);
                let g = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_gen_list", &[max, g])
            }
            "genOneOf" if evaled.len() == 1 => {
                let xs = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let boxed_xs = if let Some(elem_ref) =
                    collection_item_type(raw_args[0].ty.as_ref()).cloned()
                {
                    self.emit_box_list_to_ptrs(xs, &elem_ref)
                } else {
                    xs
                };
                self.emit_test_call_ptr("flick_gen_one_of", &[boxed_xs])
            }
            "genPair" if evaled.len() == 2 => {
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let b = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_gen_pair", &[a, b])
            }
            "genMap" if evaled.len() == 2 => {
                let f_cl = self.emit_box_test_unary_cb(&evaled[0], raw_args[0]);
                let g = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_gen_map", &[f_cl, g])
            }
            "genFunction" if evaled.len() == 1 && !dicts.is_empty() => {
                let hash_dict = self.lower_spec_dict(&dicts[0], live_after, whole.span)?;
                let g = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_gen_function", &[hash_dict, g])
            }
            "genFunction" if evaled.len() == 2 => {
                let hash_dict = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let g = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_gen_function", &[hash_dict, g])
            }
            "testAt" if evaled.len() == 2 => {
                let place = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let t = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_at", &[place, t])
            }
            "testPure" if evaled.len() == 2 => {
                let nm = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let body = self.emit_box_test_unary_cb(&evaled[1], raw_args[1]);
                self.emit_test_call_ptr("flick_test_pure", &[nm, body])
            }
            "testEffect" if evaled.len() == 2 => {
                let nm = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let task = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_effect", &[nm, task])
            }
            "testClock" if evaled.len() == 2 => {
                let nm = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let task = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_clock", &[nm, task])
            }
            "testProperty" if evaled.len() == 3 => {
                let nm = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let gen_v = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let check = self.emit_box_test_unary_cb(&evaled[2], raw_args[2]);
                self.emit_test_call_ptr("flick_test_property", &[nm, gen_v, check])
            }
            "testGroup" if evaled.len() == 2 => {
                let nm = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let xs = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_group", &[nm, xs])
            }
            "testSuite" if evaled.len() == 3 => {
                let nm = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let lyr = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let xs = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_suite", &[nm, lyr, xs])
            }
            "testSkip" if evaled.len() == 1 => {
                let t = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_skip", &[t])
            }
            "testOnly" if evaled.len() == 1 => {
                let t = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_only", &[t])
            }
            "testSerial" if evaled.len() == 1 => {
                let t = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_serial", &[t])
            }
            "testTimeout" if evaled.len() == 2 => {
                let ms = self.coerce(evaled[0].clone(), LlvmType::F64);
                let t = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_timeout", &[ms, t])
            }
            "testBeforeAll" if evaled.len() == 1 => {
                let task = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_before_all", &[task])
            }
            "testBeforeEach" if evaled.len() == 1 => {
                let task = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_before_each", &[task])
            }
            "testAfterEach" if evaled.len() == 1 => {
                let task = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_after_each", &[task])
            }
            "testAfterAll" if evaled.len() == 1 => {
                let task = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_after_all", &[task])
            }
            "testFixture" | "testShared" if evaled.len() == 2 => {
                let key = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let init_cl = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let val_ty = self.resolve_eff_value_ty(raw_args[1], LlvmType::Ptr);
                let tr = self.emit_eff_thunk_tramp(val_ty);
                let is_ptr = u32::from(matches!(val_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let callee = if fname == "testShared" {
                    "flick_test_shared"
                } else {
                    "flick_test_fixture"
                };
                let r = self.fw.fresh_reg("tfx");
                self.fw.emit(&format!(
                    "{r} = call ptr @{callee}(ptr {}, ptr @{tr}, ptr {}, i32 {is_ptr})",
                    key.repr, init_cl.repr
                ));
                LlvmVal::new(LlvmType::Ptr, r)
            }
            "testShare" if evaled.len() == 1 => {
                let fx = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_share", &[fx])
            }
            "testUse" if evaled.len() == 1 => {
                let fx = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.emit_test_call_ptr("flick_test_use", &[fx])
            }
            "testAdjust" if evaled.len() == 1 => {
                let ms = self.emit_unbox_duration_ms(&evaled[0]);
                self.fw
                    .emit(&format!("call void @flick_test_adjust(double {})", ms.repr));
                LlvmVal::unit()
            }
            "testSetTime" if evaled.len() == 1 => {
                let ms = self.coerce(evaled[0].clone(), LlvmType::F64);
                self.fw.emit(&format!(
                    "call void @flick_test_set_time(double {})",
                    ms.repr
                ));
                LlvmVal::unit()
            }
            _ => return Ok(None),
        };
        Ok(Some(out))
    }

    fn emit_test_call_ptr(&mut self, sym: &str, args: &[LlvmVal]) -> LlvmVal {
        let mut s = String::new();
        for (i, a) in args.iter().enumerate() {
            if i > 0 {
                s.push_str(", ");
            }
            s.push_str(&a.ty.ir_name());
            s.push(' ');
            s.push_str(&a.repr);
        }
        let r = self.fw.fresh_reg("tst");
        self.fw.emit(&format!("{r} = call ptr @{sym}({s})"));
        LlvmVal::new(LlvmType::Ptr, r)
    }
}
