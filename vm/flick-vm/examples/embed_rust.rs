//! Rust embedding example for `flick-vm` (#993).
//!
//! Loads a compiled `.fvm` image of `examples/embed-rust`, registers a
//! deterministic Rust host callback (`"host"` / `"turn_bonus"`), calls an
//! exported rule taking a Flick record across two turns, and drives a longer
//! computation cooperatively with `step(fuel)` without blocking.

use std::env;
use std::path::PathBuf;
use std::process;

use flick_vm::embed::{CallOutcome, EmbedStepOutcome, EmbedValue, EmbeddedVm, HostCallOutcome};
use flick_vm::sandbox::SandboxConfig;

fn main() {
    if let Err(err) = run() {
        eprintln!("embed_rust failed: {err}");
        process::exit(1);
    }
}

fn run() -> Result<(), String> {
    let image_path = env::args().nth(1).map_or_else(
        || PathBuf::from("target/embed-examples/rust/Game.Rules.fvm"),
        PathBuf::from,
    );

    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());

    // Register a deterministic host callback before loading the image so the VM
    // validates the declared Flick signature against the image on load.
    vm.register_host_fn("host", "turn_bonus", "() ->{IO} Int", |_ctx, args| {
        if args != [EmbedValue::Unit] {
            return Err("expected Unit argument to turn_bonus".to_owned());
        }
        Ok(HostCallOutcome::Ready(EmbedValue::Int(1)))
    })
    .map_err(|err| format!("register_host_fn: {err}"))?;

    vm.load_image_file(&image_path)
        .map_err(|err| format!("load_image_file({}): {err}", image_path.display()))?;

    let apply_turn = vm
        .lookup_export("Game.Rules", "apply_turn")
        .map_err(|err| format!("lookup_export(apply_turn): {err}"))?;
    println!("export Game.Rules.apply_turn : {}", apply_turn.display_type);

    // Turn 1: score = 0, points = 2, bonus = 1 -> 3
    let turn1 = EmbedValue::record([
        ("score", EmbedValue::Int(0)),
        ("points", EmbedValue::Int(2)),
    ]);
    let score1 = match vm
        .call(&apply_turn, &[turn1])
        .map_err(|err| format!("turn 1 call: {err}"))?
    {
        CallOutcome::Returned(EmbedValue::Int(score)) => score,
        other => return Err(format!("unexpected turn 1 outcome: {other:?}")),
    };
    assert_eq!(score1, 3);
    println!("turn 1 score: {score1}");

    // Turn 2: score = 3, points = 4, bonus = 1 -> 8
    let turn2 = EmbedValue::record([
        ("score", EmbedValue::Int(score1)),
        ("points", EmbedValue::Int(4)),
    ]);
    let score2 = match vm
        .call(&apply_turn, &[turn2])
        .map_err(|err| format!("turn 2 call: {err}"))?
    {
        CallOutcome::Returned(EmbedValue::Int(score)) => score,
        other => return Err(format!("unexpected turn 2 outcome: {other:?}")),
    };
    assert_eq!(score2, 8);
    println!("turn 2 score: {score2}");

    // Cooperative frame-interleaving loop using `start_call` + `step(fuel)`.
    let step_work = vm
        .lookup_export("Game.Rules", "step_work")
        .map_err(|err| format!("lookup_export(step_work): {err}"))?;
    let _handle = vm
        .start_call(&step_work, &[EmbedValue::Int(40)])
        .map_err(|err| format!("start_call(step_work): {err}"))?;

    let mut frames = 0usize;
    let total = loop {
        match vm
            .step(25)
            .map_err(|err| format!("step(step_work): {err}"))?
        {
            EmbedStepOutcome::Yielded { .. } => {
                frames += 1;
            }
            EmbedStepOutcome::Idle { .. } => {
                return Err("pure step_work unexpectedly parked idle".to_owned());
            }
            EmbedStepOutcome::Completed(CallOutcome::Returned(EmbedValue::Int(sum))) => {
                break sum;
            }
            EmbedStepOutcome::Completed(other) => {
                return Err(format!("unexpected step_work outcome: {other:?}"));
            }
        }
    };
    assert!(frames >= 2, "expected multiple cooperative frame yields");
    assert_eq!(total, 820);
    println!("step_work(40) = {total} across {frames} yielded frames");

    vm.shutdown().map_err(|err| format!("shutdown: {err}"))?;
    Ok(())
}
