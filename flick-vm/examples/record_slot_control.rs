//! Builds the name-lookup control for the closed-record benchmark and counts reads.
//!
//! The input is a cold benchmark image. The output receives the same program
//! with its static slot hints removed.

use std::{
    env,
    error::Error,
    fs,
    hint::black_box,
    io::Write,
    mem,
    path::{Path, PathBuf},
    time::Instant,
};

use flick_core::ir::Lit;
use flick_core::ir::memory::{
    Block, Exit, Function, Global, Instruction, Name, Operation, Program,
};
use flick_core::repl::{PrintLimits, TypePrintContext};
use flick_vm::engine;
use flick_vm::image::{VmImage, build_static_image};
use flick_vm::reference::HostMode;
use flick_vm::sandbox::ResourceLimits;
use flick_vm::session::{PrintableEvalOutcome, VmSession};
use serde_json::{Value, json};

fn remove_hints(block: &mut Block) -> usize {
    let mut count = 0;
    for instruction in &mut block.instructions {
        if let Instruction::Let { value, .. } = instruction
            && let Operation::FieldSlot { object, field, .. } = value
        {
            *value = Operation::Field {
                object: *object,
                field: mem::take(field),
            };
            count += 1;
        }
    }
    if let Exit::Branch { then_, else_, .. } = &mut block.exit {
        count += remove_hints(then_) + remove_hints(else_);
    }
    count
}

fn counts(image: &VmImage) -> Result<Value, Box<dyn Error>> {
    let entry = image.entry().ok_or("benchmark image has no entry")?;
    let mut program = image.program().clone();
    // The session measures a global value. Apply main to Unit in a fresh initializer.
    let wrapper = Name::new("$benchmark", "run");
    let code = program
        .functions
        .last_key_value()
        .ok_or("empty program")?
        .0
        .checked_add(1)
        .ok_or("no available code ID")?;
    let operations = [
        Operation::Global(entry.clone()),
        Operation::Literal(Lit::Unit),
        Operation::Apply {
            function: 0,
            argument: 1,
        },
    ];
    let instructions = (0..)
        .zip(operations)
        .map(|(binding, value)| Instruction::Let { binding, value })
        .collect();
    program.functions.insert(
        code,
        Function {
            params: vec![],
            body: Block {
                instructions,
                exit: Exit::Return(2),
            },
        },
    );
    program.globals.push(Global {
        name: wrapper.clone(),
        initializer: code,
    });

    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_limits(ResourceLimits::unlimited());
    let report = session.measure_time(
        &program,
        &wrapper,
        None,
        &TypePrintContext::default(),
        &PrintLimits::default(),
        image.root_layer(),
        false,
        None,
    );
    let PrintableEvalOutcome::Value { stdout, .. } = report.outcome else {
        return Err(format!("benchmark execution failed: {:?}", report.outcome).into());
    };
    let metrics = report.metrics.ok_or("benchmark requires the Engine")?;
    Ok(json!({
        "slotReads": metrics.record_slot_reads, "fallbacks": metrics.record_slot_fallbacks,
        "nameReads": metrics.record_name_reads, "dispatches": metrics.dispatches, "frames": metrics.frames,
        "stdout": stdout,
    }))
}

// Alternate which program is prepared first. Each call owns a fresh Prepared.
fn preparation_ns(image: &VmImage, control_program: &Program) -> Result<Value, Box<dyn Error>> {
    let entry = image.entry().ok_or("benchmark image has no entry")?;
    let root = image.root_layer();
    let elapsed = |program: &Program| -> Result<u128, engine::PrepareError> {
        let start = Instant::now();
        let prepared = match root {
            Some(root) => engine::prepare_rooted(program, entry, root)?,
            None => engine::prepare(program, entry)?,
        };
        let ns = start.elapsed().as_nanos();
        drop(black_box(prepared));
        Ok(ns)
    };
    let mut slots = Vec::new();
    let mut names = Vec::new();
    for i in 0..7 {
        if i % 2 == 0 {
            slots.push(elapsed(image.program())?);
            names.push(elapsed(control_program)?);
        } else {
            names.push(elapsed(control_program)?);
            slots.push(elapsed(image.program())?);
        }
    }
    Ok(json!({ "slots": slots, "names": names }))
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<PathBuf> = env::args_os().skip(1).map(PathBuf::from).collect();
    let (input, output) = match args.as_slice() {
        [flag, input] if flag == Path::new("--prepare-only") => (input, None),
        [input, output] => (input, Some(output)),
        _ => {
            return Err(
                "usage: record_slot_control [--prepare-only] <image> [name-control.fvm]".into(),
            );
        }
    };
    let image = VmImage::decode(&fs::read(input)?)?;
    let mut program = image.program().clone();
    let converted: usize = program
        .functions
        .values_mut()
        .map(|f| remove_hints(&mut f.body))
        .sum();
    let preparation = preparation_ns(&image, &program)?;
    let Some(output) = output else {
        println!("{preparation}");
        return Ok(());
    };
    let interfaces = image
        .interfaces()
        .iter()
        .map(|m| m.interface.clone())
        .collect();
    let control = build_static_image(
        program,
        interfaces,
        image.entry().cloned(),
        image.root_layer().cloned(),
    )?;
    let slots = counts(&image)?;
    let names = counts(&control)?;
    if slots["stdout"] != names["stdout"] {
        return Err("slot and name controls produced different deterministic output".into());
    }
    let bytes = control.encode()?;
    fs::File::create_new(output)?.write_all(&bytes)?;
    println!(
        "{}",
        json!({ "converted": converted, "slots": slots, "names": names, "preparationNs": preparation })
    );
    Ok(())
}
