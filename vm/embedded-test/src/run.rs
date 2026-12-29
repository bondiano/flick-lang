use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use flick_vm::embed::device::{
    MEMORY, Manifest, Memory, PINS, SENSOR, SERIAL, Service, TIMER, Usage,
};
use flick_vm::embed::{CallOutcome, EmbedError, EmbedStepOutcome, EmbedValue, EmbeddedVm};
use flick_vm::image::VmImage;
use flick_vm::sandbox::SandboxConfig;
use serde::Serialize;

use crate::board::{Answer, Board, SLOTS};
use crate::scenario::{RegionSetup, Scenario, Setup, Step};
use crate::trace::Trace;

/// What a run left behind.
#[derive(Debug, Serialize)]
pub struct Report {
    pub scenario: String,
    /// Always `simulated`: the times are those of the scenario.
    pub timing: &'static str,
    pub trace: Vec<String>,
    /// The most bytes that blocks took of each region.
    pub peak_bytes: BTreeMap<String, usize>,
}

struct Run<'a> {
    vm: EmbeddedVm,
    board: Rc<RefCell<Board>>,
    memory: Option<Memory>,
    setup: &'a Setup,
    image: &'a VmImage,
    trace: Trace,
    /// How much a program does before the host looks again.
    fuel: u64,
    running: bool,
    ended: Option<String>,
}

/// Runs a scenario in slices of `fuel`. `Err` says what differs from it.
pub fn run(image: &VmImage, scenario: &Scenario, fuel: u64) -> Result<Report, String> {
    let mut run = Run::new(image, &scenario.board, Trace::default(), fuel)?;
    for (at, step) in scenario.steps.iter().enumerate() {
        run.step(step)
            .map_err(|error| format!("step {at}, {step:?}: {error}"))?;
    }
    let (trace, peak_bytes) = run.finish()?;
    if let Some(at) = first_difference(&trace, &scenario.trace) {
        let line = |lines: &[String]| {
            lines
                .get(at)
                .map_or("the end".into(), |it| format!("`{it}`"))
        };
        return Err(format!(
            "line {at} of the trace is {}, expected {}; the whole trace:\n{}",
            line(&trace),
            line(&scenario.trace),
            trace.join("\n")
        ));
    }
    Ok(Report {
        scenario: scenario.name.clone(),
        timing: "simulated",
        trace,
        peak_bytes,
    })
}

fn first_difference(left: &[String], right: &[String]) -> Option<usize> {
    (0..left.len().max(right.len())).find(|&at| left.get(at) != right.get(at))
}

impl<'a> Run<'a> {
    fn new(image: &'a VmImage, setup: &'a Setup, trace: Trace, fuel: u64) -> Result<Self, String> {
        let memory = (!setup.regions.is_empty())
            .then(|| Memory::new(setup.regions.iter().map(RegionSetup::region).collect()))
            .transpose()?;
        let board = Board::new(setup.clone(), memory.clone(), trace.clone());
        let board = Rc::new(RefCell::new(board));
        let vm = boot(image, setup, &board, memory.clone())?;
        Ok(Self {
            vm,
            board,
            memory,
            setup,
            image,
            trace,
            fuel,
            running: false,
            ended: None,
        })
    }

    fn step(&mut self, step: &Step) -> Result<(), String> {
        if let (Some(ended), false) = (&self.ended, matches!(step, Step::End(_))) {
            return Err(format!("the call `{ended}`, and no step expects it"));
        }
        match step {
            Step::Start(export) => return self.start(export),
            Step::End(expected) => {
                let ended = self.ended.take().ok_or("the call has not ended")?;
                if ended != *expected {
                    return Err(format!("the call `{ended}`"));
                }
            }
            Step::Advance(micros) => return self.advance(*micros),
            Step::Send(bytes) => {
                let answers = self.board.borrow_mut().send(*bytes)?;
                return self.go_on(answers);
            }
            Step::Receive(text) => {
                let answers = self.board.borrow_mut().receive(text.as_bytes());
                return self.go_on(answers);
            }
            Step::Drive { pin, high } => {
                let answers = self.board.borrow_mut().drive(*pin, *high)?;
                return self.go_on(answers);
            }
            Step::Block(from) => {
                let answers = self.board.borrow_mut().block(*from)?;
                return self.go_on(answers);
            }
            Step::Fail { device, problem } => {
                let answers = self.board.borrow_mut().fail(device, problem)?;
                return self.go_on(answers);
            }
            Step::Stop => {
                self.vm.abandon_call().map_err(|error| error.to_string())?;
                self.running = false;
                self.trace.add("call given up");
            }
            // a reset runs no cleanup of the program
            Step::Reset => {
                self.trace.add("reset");
                let trace = self.trace.after_reset();
                *self = Self::new(self.image, self.setup, trace, self.fuel)?;
            }
        }
        Ok(())
    }

    fn start(&mut self, export: &str) -> Result<(), String> {
        let (module, name) = export.rsplit_once('.').ok_or("an export has a module")?;
        let export = self.vm.lookup_export(module, name);
        let export = export.map_err(|error| error.to_string())?;
        match self.vm.start_call(&export, &[EmbedValue::Unit]) {
            Ok(_) => {
                self.running = true;
                self.settle()
            }
            Err(EmbedError::MissingService { service, .. }) => {
                self.ended = Some(format!("refused without {service}"));
                Ok(())
            }
            Err(error) => Err(error.to_string()),
        }
    }

    /// Moves the clock from one deadline to the next, as a program may set a
    /// new one on the way.
    fn advance(&mut self, micros: i64) -> Result<(), String> {
        let until = self.trace.now() + micros;
        loop {
            let deadline = self.board.borrow().next_deadline();
            let Some(deadline) = deadline.filter(|&it| it <= until) else {
                break;
            };
            self.trace.set_now(deadline);
            let answers = self.board.borrow_mut().reached(deadline);
            self.go_on(answers)?;
        }
        self.trace.set_now(until);
        Ok(())
    }

    /// Gives the program its answers and lets it run until it waits again.
    fn go_on(&mut self, answers: Vec<Answer>) -> Result<(), String> {
        for answer in answers {
            // the slot is the sensor's until it has stopped
            if let Some((lease, bytes)) = &answer.filled {
                self.vm
                    .complete_lease(lease, bytes)
                    .map_err(|error| error.to_string())?;
            }
            let told = match &answer.result {
                Ok(value) => self.vm.wake_host_task(answer.task, value),
                Err(problem) => {
                    let error = problem.clone().error();
                    self.vm.fail_host_task(answer.task, &error)
                }
            };
            match (told, answer.late) {
                (Ok(()), false) => {}
                (Err(EmbedError::UnknownHostTask(_)), true) => {
                    self.trace.add("late answer refused");
                }
                (Ok(()), true) => return Err("the program took a late answer".into()),
                (Err(error), _) => return Err(error.to_string()),
            }
        }
        self.settle()
    }

    fn settle(&mut self) -> Result<(), String> {
        while self.running {
            match self.vm.step(self.fuel).map_err(|error| error.to_string())? {
                EmbedStepOutcome::Yielded { .. } => {}
                EmbedStepOutcome::Idle {
                    pending_host_tasks, ..
                } => {
                    let waiting = self.board.borrow().requests();
                    if pending_host_tasks != waiting {
                        return Err(format!(
                            "the program waits for {pending_host_tasks:?}, the board works on {waiting:?}"
                        ));
                    }
                    if waiting.is_empty() {
                        return Err("the program waits for no device of the board".into());
                    }
                    return Ok(());
                }
                EmbedStepOutcome::Completed(outcome) => {
                    self.running = false;
                    self.ended = Some(told(&outcome));
                }
            }
        }
        Ok(())
    }

    /// Whether the program gave everything back.
    fn shut_down(&mut self) -> Result<(), String> {
        self.vm.shutdown().map_err(|error| error.to_string())?;
        self.board.borrow().is_idle()
    }

    fn finish(mut self) -> Result<(Vec<String>, BTreeMap<String, usize>), String> {
        if let Some(ended) = &self.ended {
            return Err(format!("the call `{ended}`, and no step expects it"));
        }
        if self.running {
            return Err("the call has not ended".into());
        }
        self.shut_down()?;
        let mut peaks = BTreeMap::new();
        for region in self.setup.regions.iter().map(|it| it.region().name) {
            let memory = self.memory.as_ref();
            let Usage {
                live,
                peak,
                padding,
            } = memory.and_then(|it| it.usage(&region)).unwrap_or_default();
            if live + padding > 0 {
                return Err(format!("{live} bytes of {region} were not given back"));
            }
            peaks.insert(region, peak);
        }
        Ok((self.trace.take(), peaks))
    }
}

/// A machine with the image and the devices of the board.
fn boot(
    image: &VmImage,
    setup: &Setup,
    board: &Rc<RefCell<Board>>,
    memory: Option<Memory>,
) -> Result<EmbeddedVm, String> {
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    let known = [SERIAL, TIMER, PINS, SENSOR, SLOTS];
    let named = |service: &Service| {
        service
            .namespace
            .trim_start_matches("host:device/")
            .to_owned()
    };
    if let Some(unknown) = (setup.without.iter()).find(|it| {
        !known
            .iter()
            .chain([&MEMORY])
            .any(|service| named(service) == **it)
    }) {
        return Err(format!("no service `{unknown}` to leave out"));
    }
    let services: Vec<Service> = (known.into_iter())
        .filter(|service| !setup.without.contains(&named(service)))
        .collect();
    for service in &services {
        for &(name, signature) in service.functions {
            let board = Rc::clone(board);
            vm.register_host_fn(service.namespace, name, signature, move |context, args| {
                board.borrow_mut().call(context, args)
            })
            .map_err(|error| error.to_string())?;
        }
    }
    let listener = Rc::clone(board);
    vm.on_host_task_cancelled(move |task| listener.borrow_mut().cancel(task));
    vm.set_manifest(Manifest { services, memory })
        .map_err(|error| error.to_string())?;
    vm.load_image(image).map_err(|error| error.to_string())?;
    Ok(vm)
}

fn told(outcome: &CallOutcome) -> String {
    match outcome {
        CallOutcome::Returned(EmbedValue::String(text)) => format!("returned {text}"),
        CallOutcome::TypedError(EmbedValue::Variant { fields, .. }) => match fields.as_slice() {
            [EmbedValue::Variant { tag, .. }] => {
                format!("failed {}", tag.rsplit('.').next().unwrap_or(tag))
            }
            _ => format!("failed {outcome:?}"),
        },
        other => format!("{other:?}"),
    }
}
