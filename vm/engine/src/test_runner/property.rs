//! Seeded 100-case property-test execution for the Engine test runner.

use flick_vm_core::flat::{FlatHeap, FlatVal};
use flick_vm_core::{Error, TestCaseResult};
use flick_vm_kernel::value::KernelLanguageExit;
use flick_vm_stdlib::primitives;
use flick_vm_stdlib::test_helpers::{TestDeadline, format_timeout_message};

use crate::flat_cold_boundary::flat_eval_cold;

use super::super::machine::{End, Machine};
use super::execution::FlatRunWithTimeout;

impl Machine<'_, '_> {
    #[expect(
        clippy::cast_possible_wrap,
        reason = "exact 32-bit seed stride matching JS/Go property runner"
    )]
    pub(super) fn exec_property_test(
        &mut self,
        name: String,
        gen_fn: FlatVal,
        check_fn: FlatVal,
        seed: i32,
        fuel: u64,
        timeout_ms: Option<f64>,
    ) -> Result<TestCaseResult, Error> {
        let deadline = TestDeadline::start(timeout_ms, None);
        let mut outcome: Result<Option<String>, Error> = Ok(None);
        for case_idx in 0_i32..100 {
            if let Some(d) = deadline
                && d.is_wall_expired(None)
            {
                outcome = Ok(Some(format_timeout_message(d.timeout_ms())));
                break;
            }
            let case_seed = seed.wrapping_add(case_idx.wrapping_mul(0x9e37_79b9_u32 as i32));
            match self
                .run_property_case(&name, gen_fn, check_fn, case_idx, case_seed, fuel, deadline)
            {
                Ok(None) => {}
                Ok(Some(msg)) => {
                    outcome = Ok(Some(msg));
                    break;
                }
                Err(err) => {
                    outcome = Err(err);
                    break;
                }
            }
        }
        let drop_res = self.heap.drop_values(vec![gen_fn, check_fn]);
        let failure_msg = outcome?;
        drop_res?;
        Ok(TestCaseResult {
            name,
            place: None,
            passed: failure_msg.is_none(),
            skipped: false,
            message: failure_msg,
        })
    }

    #[expect(clippy::too_many_arguments, reason = "single seeded property case")]
    fn run_property_case(
        &mut self,
        name: &str,
        gen_fn: FlatVal,
        check_fn: FlatVal,
        case_idx: i32,
        case_seed: i32,
        fuel: u64,
        deadline: Option<TestDeadline>,
    ) -> Result<Option<String>, Error> {
        let g = self.heap.dup(gen_fn)?;
        self.reset_test_state(fuel);
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        let prev_wall = self.arm_wall_deadline(deadline);
        let gen_res = self
            .apply_reg(g, FlatVal::from_int(case_seed), End::Top, false)
            .and_then(|()| self.run_with_timeout(deadline));
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        {
            self.test_wall_deadline = prev_wall;
        }
        let gen_exit = match gen_res? {
            FlatRunWithTimeout::Finished(exit) => exit,
            FlatRunWithTimeout::TimedOut(ms) => return Ok(Some(format_timeout_message(ms))),
        };
        let pair = match gen_exit {
            KernelLanguageExit::Success(val) => val,
            KernelLanguageExit::Failure(cause) => {
                let msg = self.describe_test_failure(&cause)?;
                self.heap.drop_cause(cause)?;
                return Ok(Some(format!("generator failed at case {case_idx}: {msg}")));
            }
        };
        let drawn = match FlatHeap::project(self.heap, pair, 1) {
            Ok(v) => v,
            Err(err) => {
                self.heap.drop_val(pair)?;
                return Err(err);
            }
        };
        self.heap.drop_val(pair)?;

        let drawn_copy = match self.heap.dup(drawn) {
            Ok(v) => v,
            Err(err) => {
                self.heap.drop_val(drawn)?;
                return Err(err);
            }
        };
        let c = match self.heap.dup(check_fn) {
            Ok(v) => v,
            Err(err) => {
                self.heap.drop_values(vec![drawn, drawn_copy])?;
                return Err(err);
            }
        };
        self.reset_test_state(fuel);
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        let prev_wall = self.arm_wall_deadline(deadline);
        let check_res = self
            .apply_reg(c, drawn, End::Top, false)
            .and_then(|()| self.run_with_timeout(deadline));
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        {
            self.test_wall_deadline = prev_wall;
        }
        let check_exit = match check_res {
            Ok(FlatRunWithTimeout::Finished(exit)) => exit,
            Ok(FlatRunWithTimeout::TimedOut(ms)) => {
                self.heap.drop_val(drawn_copy)?;
                return Ok(Some(format_timeout_message(ms)));
            }
            Err(err) => {
                self.heap.drop_val(drawn_copy)?;
                return Err(err);
            }
        };
        let case_outcome = match self.collect_assertion_outcome(name.to_owned(), check_exit) {
            Ok(outcome) => outcome,
            Err(err) => {
                self.heap.drop_val(drawn_copy)?;
                return Err(err);
            }
        };
        if case_outcome.passed {
            self.heap.drop_val(drawn_copy)?;
            Ok(None)
        } else {
            let shown = flat_eval_cold(self.heap, &[drawn_copy], |cold, args| {
                primitives::preview_property_value(cold, &args[0])
            });
            self.heap.drop_val(drawn_copy)?;
            let shown = shown?;
            Ok(Some(format!(
                "{} (case {case_idx}: {shown})",
                case_outcome.message.unwrap_or_default()
            )))
        }
    }
}
