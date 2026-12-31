//! A client that controls `main` over the attach protocol: what it stops on,
//! and that the program never waits for a client that is not there.

use std::io::BufReader;
use std::net::TcpStream;
use std::sync::atomic::Ordering;
use std::time::Duration;

use flick_core::repl::framing::read_json_frame;
use flick_vm::attach::AttachConfig;
use flick_vm::session::ExecutionTier;
use serde_json::{Value, json};

use super::attach_client::{DESK, SPIN, free, run};
use super::debugger_support::{TIERS, compile};

/// The first line of each stop of `main` at a step.
const STEPS: [&str; 16] = [
    "event Add 0",
    "refused GuardFailed",
    "event Add 3",
    "accepted Open Dirty { bytes = 3 }",
    "event Add 4",
    "accepted Open Dirty { bytes = 7 }",
    "event Close",
    "refused Denied Busy",
    "event Save",
    "accepted Open Dirty { bytes = 7 }",
    "internal event Saved 7",
    "accepted Open Clean { bytes = 7 }",
    "event Close",
    "accepted Closed { bytes = 7 }",
    "event Save",
    "refused Terminal",
];

#[test]
fn a_controlled_run_decides_and_prints_what_a_free_one_does() {
    let compiled = compile(DESK);
    for tier in TIERS {
        let expected = free(&compiled, tier);
        assert!(expected.contains("again 7\nkeep 7\n"), "{expected}");
        let (ran, stops) = run(
            &compiled,
            tier,
            |config| config,
            |mut client, ready, _| {
                client.claim_steps();
                ready.send(()).expect("start");
                client.stops()
            },
        );
        assert_eq!(ran.stdout, expected, "{tier:?}");
        assert_eq!(ran.status, Ok(()));
        let told: Vec<&str> = (stops.iter())
            .map(|stop| {
                let lines = || stop.lines().map(str::trim);
                let decided =
                    |line: &&str| line.starts_with("accepted") || line.starts_with("refused");
                (lines().find(decided))
                    .or(lines().nth(1))
                    .unwrap_or_default()
            })
            .collect();
        assert_eq!(told, STEPS, "{tier:?}");
        assert!(stops[0].contains("(src/Main.fl:13)"), "{}", stops[0]);
        assert!(
            stops[3].ends_with("by the rule at src/Main.fl:29"),
            "{}",
            stops[3]
        );
        let ended = "[flick-attach] control ended: the program ended";
        assert!(
            ran.events.iter().any(|event| event == ended),
            "{:?}",
            ran.events
        );
    }
}

#[test]
fn a_stop_has_the_step_as_data_and_the_text_that_its_places_are_in() {
    let compiled = compile(DESK);
    let (_, (claimed, steps)) = run(
        &compiled,
        ExecutionTier::Engine,
        |config| config,
        |mut client, ready, _| {
            client.claim_steps();
            ready.send(()).expect("start");
            let claimed = client.call("debug/claim", &json!({})).expect("control");
            let mut steps = Vec::new();
            for _ in 0..4 {
                client.stopped().expect("a stop");
                let answer = client.call("debug/state", &json!({})).expect("a stop");
                steps.push(answer["state"]["Paused"]["step"].clone());
                (client.command(&json!({ "Resume": "Continue" }))).expect("goes on");
            }
            (claimed, steps)
        },
    );
    let source = json!({ "path": "src/Main.fl", "digest": "0a" });
    assert_eq!(
        claimed["machines"],
        json!([{ "module": "Main", "source": source }])
    );
    let before = json!({ "phase": "Open Clean", "path": "Open.Clean", "data": "{ bytes = 0 }" });
    assert_eq!(steps[0]["kind"], "event");
    assert_eq!(steps[0]["input"], "Add 0");
    assert_eq!(steps[0]["state"], before);
    // the view takes a field that is there for a value
    assert!(steps[0].get("decision").is_none());
    assert_eq!(
        steps[1]["decision"],
        json!({ "is": "refused", "reason": "GuardFailed" })
    );
    let after = json!({ "phase": "Open Dirty", "path": "Open.Dirty", "data": "{ bytes = 3 }" });
    assert_eq!(
        steps[3]["decision"],
        json!({ "is": "accepted", "state": after, "commands": ["Flush"], "raised": [] })
    );
    let place = |at: &str| {
        let at = steps[3]["rule"][at].as_u64().expect("a place");
        usize::try_from(at).expect("an offset")
    };
    let rule = &DESK[place("start")..place("end")];
    assert!(rule.starts_with("on Clean + Add n"), "{rule}");
}

#[test]
fn a_program_runs_on_when_its_controller_leaves_at_a_stop() {
    let compiled = compile(DESK);
    for tier in TIERS {
        let expected = free(&compiled, tier);
        let (ran, ()) = run(
            &compiled,
            tier,
            |config| config,
            |mut client, ready, _| {
                client.claim_steps();
                ready.send(()).expect("start");
                for _ in 0..3 {
                    client.stopped().expect("a stop");
                    (client.command(&json!({ "Resume": "Continue" }))).expect("goes on");
                }
                client.stopped().expect("a stop");
            },
        );
        assert_eq!(ran.stdout, expected, "{tier:?}");
        let ended = "[flick-attach] control ended: its client left";
        assert!(
            ran.events.iter().any(|event| event == ended),
            "{:?}",
            ran.events
        );
    }
}

#[test]
fn a_program_that_withdraws_control_runs_on_and_gives_none() {
    let compiled = compile(SPIN);
    for tier in TIERS {
        let (ran, told) = run(
            &compiled,
            tier,
            |config| config,
            |mut client, ready, host| {
                ready.send(()).expect("start");
                let claimed = client.call("debug/claim", &json!({})).expect("control");
                assert_eq!(claimed["lines"], true);
                assert_eq!(claimed["machines"], json!([]));
                client.command(&json!("Pause")).expect("a pause");
                let paused = client.stopped().expect("a stop");
                host.control.store(false, Ordering::Release);
                let lost = client.stopped();
                let command = client.command(&json!("Breaks"));
                let claim = client.call("debug/claim", &json!({}));
                let state = client.call("debug/state", &json!({}));
                host.interrupt.store(true, Ordering::Release);
                (paused, lost, command, claim, state)
            },
        );
        let (paused, lost, command, claim, state) = told;
        assert!(paused.starts_with("stopped in "), "{paused}");
        let withdrawn = "the control of the program ended: the program withdrew it";
        assert_eq!(lost, Err(withdrawn.to_owned()));
        assert_eq!(command, Err("claim control first".to_owned()));
        assert_eq!(
            claim,
            Err("this program lets no client control it".to_owned())
        );
        assert_eq!(state.expect("the state")["state"], "Running");
        assert!(ran.status.is_err(), "it was interrupted: {:?}", ran.status);
    }
}

#[test]
fn a_pause_without_a_command_ends_after_the_limit() {
    let compiled = compile(DESK);
    let expected = free(&compiled, ExecutionTier::Engine);
    let short = |config: AttachConfig| config.with_pause_limit(Duration::from_millis(400));
    let (ran, ()) = run(
        &compiled,
        ExecutionTier::Engine,
        short,
        |mut client, ready, _| {
            client.claim_steps();
            ready.send(()).expect("start");
            client.stopped().expect("a stop");
            while client.stopped().is_ok() {}
        },
    );
    assert_eq!(ran.stdout, expected);
    let ended = "[flick-attach] control ended: no command came for";
    assert!(
        ran.events.iter().any(|event| event.starts_with(ended)),
        "{:?}",
        ran.events
    );
}

#[test]
fn a_program_asked_to_end_does_not_wait_for_its_controller() {
    let compiled = compile(DESK);
    for tier in TIERS {
        let (ran, ()) = run(
            &compiled,
            tier,
            |config| config,
            |mut client, ready, host| {
                client.claim_steps();
                ready.send(()).expect("start");
                client.stopped().expect("a stop");
                host.interrupt.store(true, Ordering::Release);
                // The connection stays open until the program has ended.
                while client.stopped().is_ok() {}
            },
        );
        assert!(ran.status.is_err(), "{tier:?}: {:?}", ran.status);
        let ended = "[flick-attach] control ended: the program was asked to end";
        assert!(
            ran.events.iter().any(|event| event == ended),
            "{:?}",
            ran.events
        );
    }
}

#[test]
fn only_the_client_that_claimed_control_has_it() {
    let compiled = compile(SPIN);
    let refused = |config: AttachConfig| config.with_control(false);
    let (_, ()) = run(
        &compiled,
        ExecutionTier::Engine,
        refused,
        |mut client, ready, host| {
            ready.send(()).expect("start");
            let claim = client.call("debug/claim", &json!({}));
            assert_eq!(
                claim,
                Err("this program lets no client control it".to_owned())
            );
            let pause = client.command(&json!("Pause"));
            assert_eq!(pause, Err("claim control first".to_owned()));
            host.control.store(true, Ordering::Release);
            client.call("debug/claim", &json!({})).expect("control");
            let mut other = TcpStream::connect(host.at.0).expect("connect");
            let frame: Value = read_json_frame(&mut BufReader::new(&mut other))
                .expect("read the refusal")
                .expect("a refusal");
            assert_eq!(frame["error"]["message"], "attach session already active");
            let release = client.call("debug/release", &json!({})).expect("release");
            assert_eq!(release["state"], "Running");
            host.interrupt.store(true, Ordering::Release);
        },
    );
}

#[test]
fn a_paused_program_steps_shows_its_values_and_answers_requests() {
    let compiled = compile(SPIN);
    for tier in TIERS {
        run(
            &compiled,
            tier,
            |config| config,
            |mut client, ready, host| {
                ready.send(()).expect("start");
                client.call("debug/claim", &json!({})).expect("control");
                let line =
                    |line: u32| json!({ "Break": { "Line": { "file": "Main.fl", "line": line } } });
                let set = client.command(&line(5)).expect("a line");
                assert_eq!(set["output"], "breakpoint 1 at Main.fl:5");
                let other = json!({ "Break": { "Line": { "file": "Other.fl", "line": 1 } } });
                let unknown = client.command(&other);
                assert_eq!(
                    unknown,
                    Err("no module of the program was read from `Other.fl`".to_owned())
                );
                let first = client.stopped().expect("a stop");
                assert!(
                    first.starts_with("stopped at breakpoint 1 in Main.spin"),
                    "{first}"
                );
                let locals = client.command(&json!("Locals")).expect("the values");
                let locals = locals["output"].as_str().expect("values").to_owned();
                assert!(locals.contains("total = "), "{locals}");
                client.command(&json!({ "Delete": 1 })).expect("deleted");
                client
                    .command(&json!({ "Resume": "Next" }))
                    .expect("a step");
                let next = client.stopped().expect("a stop");
                assert!(next.contains("src/Main.fl:6"), "{next}");
                let globals = client.call("listGlobals", &json!({})).expect("an answer");
                assert!(globals["globals"].is_array());
                let abort = client.command(&json!("Abort"));
                assert!(abort.is_err_and(|why| why.contains("`:continue`")));
                client
                    .command(&json!({ "Resume": "Continue" }))
                    .expect("goes on");
                let step = client.command(&json!({ "Resume": "Step" }));
                assert_eq!(step, Err("the program is not paused".to_owned()));
                host.interrupt.store(true, Ordering::Release);
            },
        );
    }
}
