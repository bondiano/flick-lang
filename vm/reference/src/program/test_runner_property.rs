// Seeded 100-case property-test execution for the Reference test runner.

impl Machine<'_, '_> {
    #[expect(
        clippy::cast_possible_wrap,
        reason = "exact 32-bit seed stride matching JS/Go property runner"
    )]
    fn exec_property_test(
        &mut self,
        name: String,
        gen_fn: Value,
        check_fn: Value,
        seed: i32,
        fuel: u64,
        timeout_ms: Option<f64>,
    ) -> Result<TestCaseResult, Error> {
        let host_start = self.host_monotonic_ns();
        let deadline = test_helpers::TestDeadline::start_with_host(timeout_ms, None, host_start);
        let mut failure_msg = None;
        for case_idx in 0_i32..100 {
            let host_now = self.host_monotonic_ns();
            if let Some(d) = deadline
                && d.is_wall_expired(host_now)
            {
                failure_msg = Some(test_helpers::format_timeout_message(d.timeout_ms()));
                break;
            }
            let case_seed = seed.wrapping_add(case_idx.wrapping_mul(0x9e37_79b9_u32 as i32));
            match self
                .run_property_case(&name, &gen_fn, &check_fn, case_idx, case_seed, fuel, deadline)
            {
                Ok(None) => {}
                Ok(Some(msg)) => {
                    failure_msg = Some(msg);
                    break;
                }
                Err(err) => {
                    self.heap.drop_values(vec![gen_fn, check_fn])?;
                    return Err(err);
                }
            }
        }
        self.heap.drop_values(vec![gen_fn, check_fn])?;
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
        gen_fn: &Value,
        check_fn: &Value,
        case_idx: i32,
        case_seed: i32,
        fuel: u64,
        deadline: Option<test_helpers::TestDeadline>,
    ) -> Result<Option<String>, Error> {
        let g = self.heap.dup(gen_fn)?;
        self.reset_test_state(fuel);
        self.scratch.extend([g, Value::Int(case_seed)]);
        self.apply_fresh(Destination::Top)?;
        let gen_exit = match self.run_with_timeout(deadline)? {
            test_helpers::RunWithTimeout::Finished(exit) => exit,
            test_helpers::RunWithTimeout::TimedOut(ms) => {
                return Ok(Some(test_helpers::format_timeout_message(ms)));
            }
        };
        let pair = match gen_exit {
            LanguageExit::Success(val) => val,
            LanguageExit::Failure(cause) => {
                let msg = self.describe_test_failure(&cause)?;
                self.heap.drop_cause(cause)?;
                return Ok(Some(format!("generator failed at case {case_idx}: {msg}")));
            }
        };
        let drawn = match self.heap.project(&pair, 1) {
            Ok(v) => v,
            Err(err) => {
                self.heap.drop_value(pair)?;
                return Err(err);
            }
        };
        self.heap.drop_value(pair)?;

        let drawn_copy = match self.heap.dup(&drawn) {
            Ok(v) => v,
            Err(err) => {
                self.heap.drop_value(drawn)?;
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
        self.scratch.extend([c, drawn]);
        self.apply_fresh(Destination::Top)?;
        let check_exit = match self.run_with_timeout(deadline) {
            Ok(test_helpers::RunWithTimeout::Finished(exit)) => exit,
            Ok(test_helpers::RunWithTimeout::TimedOut(ms)) => {
                self.heap.drop_value(drawn_copy)?;
                return Ok(Some(test_helpers::format_timeout_message(ms)));
            }
            Err(err) => {
                self.heap.drop_value(drawn_copy)?;
                return Err(err);
            }
        };
        let case_outcome = match self.collect_assertion_outcome(name.to_owned(), check_exit) {
            Ok(outcome) => outcome,
            Err(err) => {
                self.heap.drop_value(drawn_copy)?;
                return Err(err);
            }
        };
        if case_outcome.passed {
            self.heap.drop_value(drawn_copy)?;
            Ok(None)
        } else {
            let shown = primitives::preview_property_value(self.heap, &drawn_copy);
            self.heap.drop_value(drawn_copy)?;
            let shown = shown?;
            Ok(Some(format!(
                "{} (case {case_idx}: {shown})",
                case_outcome.message.unwrap_or_default()
            )))
        }
    }
}
