use std::collections::{BTreeMap, VecDeque};

use flick_vm::embed::device::{Event, Memory, Problem, Service};
use flick_vm::embed::memory::Direction;
use flick_vm::embed::{EmbedValue, HostCallContext, HostCallOutcome, HostLease, HostTaskId};

use crate::scenario::Setup;
use crate::trace::Trace;

/// A device this board has besides those of the package: a sensor that fills a
/// slot the program has leased. A program that holds a lease cannot fail, so the
/// function has no errors.
pub(crate) const SLOTS: Service = Service {
    namespace: "host:board/slots",
    functions: &[(
        "fill_slot",
        "forall t m n. Lease t m n UInt8 ->{Async, IO} Unit",
    )],
};

/// What the board tells a program that waits.
pub(crate) struct Answer {
    pub(crate) task: HostTaskId,
    pub(crate) result: Result<EmbedValue, Problem>,
    /// Whether the program had given up waiting.
    pub(crate) late: bool,
    /// The slot the sensor has stopped writing to, and what it wrote.
    pub(crate) filled: Option<(HostLease, Vec<u8>)>,
}

/// The devices. Each request of a program is answered at once or when a step
/// of the scenario makes it so.
pub(crate) struct Board {
    setup: Setup,
    memory: Option<Memory>,
    trace: Trace,
    serial: Serial,
    waits: Vec<(i64, HostTaskId)>,
    pins: BTreeMap<i32, Pin>,
    reading: Option<Reading>,
    /// A block the sensor was asked for and nobody waits for any more.
    given_up: Option<Reading>,
}

#[derive(Default)]
struct Serial {
    queued: usize,
    flushes: Vec<HostTaskId>,
    input: VecDeque<u8>,
    lost: bool,
    read: Option<(HostTaskId, usize)>,
}

#[derive(Default)]
struct Pin {
    high: bool,
    taken: bool,
    /// Who waits for another level than this one.
    watch: Option<(HostTaskId, bool)>,
}

struct Reading {
    task: HostTaskId,
    into: Place,
}

/// Where the sensor puts its next block.
enum Place {
    Copy,
    /// A block of the memory of the board, by its number.
    Block(i32),
    Slot(HostLease),
}

type Outcome = Result<EmbedValue, Problem>;

impl Board {
    pub(crate) fn new(setup: Setup, memory: Option<Memory>, trace: Trace) -> Self {
        if let Some(memory) = &memory {
            let trace = trace.clone();
            memory.on_event(move |event| trace.add(line(&event)));
        }
        Self {
            setup,
            memory,
            trace,
            serial: Serial::default(),
            waits: Vec::new(),
            pins: BTreeMap::new(),
            reading: None,
            given_up: None,
        }
    }

    /// The requests that have no answer yet, in the order they were made.
    pub(crate) fn requests(&self) -> Vec<HostTaskId> {
        let mut tasks: Vec<_> = (self.serial.flushes.iter().copied())
            .chain(self.serial.read.map(|(task, _)| task))
            .chain(self.waits.iter().map(|(_, task)| *task))
            .chain(self.pins.values().filter_map(|pin| Some(pin.watch?.0)))
            .chain(self.reading.as_ref().map(|reading| reading.task))
            .collect();
        tasks.sort_unstable();
        tasks
    }

    /// `Err` names what a program left behind.
    pub(crate) fn is_idle(&self) -> Result<(), String> {
        if let Some((pin, _)) = self.pins.iter().find(|(_, pin)| pin.taken) {
            return Err(format!("pin {pin} was not given back"));
        }
        if self.given_up.is_some() {
            return Err("the sensor still works on a block nobody waits for".into());
        }
        Ok(())
    }

    pub(crate) fn call(
        &mut self,
        context: &mut HostCallContext<'_>,
        args: &[EmbedValue],
    ) -> Result<HostCallOutcome, String> {
        let function = context.name().to_owned();
        let task = context.next_task_id();
        // `None` when the program has to wait
        let answer = match (function.as_str(), args) {
            ("write", [EmbedValue::Bytes(bytes)]) => Some(self.write(bytes)),
            ("flush", _) => self.flush(task),
            ("read", [EmbedValue::Int(most)]) => self.read(task, *most),
            ("now", _) => Some(Ok(EmbedValue::Int64(self.trace.now()))),
            ("wait_until", [EmbedValue::Int64(deadline)]) => self.wait(task, *deadline),
            ("take_output", [EmbedValue::Int(pin), level]) => {
                let taken = self.take_pin(*pin, "output");
                Some(taken.map(|()| self.set_pin(*pin, is_high(level))))
            }
            ("take_input", [EmbedValue::Int(pin)]) => {
                Some(self.take_pin(*pin, "input").map(|()| EmbedValue::Unit))
            }
            ("give_back", [EmbedValue::Int(pin)]) => {
                self.trace.add(format!("pin {pin} given back"));
                self.pins.entry(*pin).or_default().taken = false;
                Some(Ok(EmbedValue::Unit))
            }
            ("write_level", [EmbedValue::Int(pin), level]) => {
                Some(Ok(self.set_pin(*pin, is_high(level))))
            }
            ("read_level", [EmbedValue::Int(pin)]) => {
                Some(Ok(level(self.pins.entry(*pin).or_default().high)))
            }
            ("wait_change", [EmbedValue::Int(pin), from]) => self.watch(task, *pin, is_high(from)),
            ("read_block", [EmbedValue::Int(bytes)]) => self.ask_sensor(task, *bytes, Place::Copy),
            ("fill_block", [EmbedValue::Int(block)]) => self.fill(task, *block),
            ("fill_slot", [EmbedValue::Lease(lease)]) => {
                let bytes = i32::try_from(lease.bytes().len()).unwrap_or(i32::MAX);
                match self.ask_sensor(task, bytes, Place::Slot(lease.clone())) {
                    Some(Err(problem)) => return Err(format!("no slot to fill: {problem:?}")),
                    answer => answer,
                }
            }
            _ => return Err(format!("`{function}` got {args:?}")),
        };
        Ok(answer.map_or(HostCallOutcome::Suspend(task), HostCallOutcome::from))
    }

    /// The program gave up waiting for `task`.
    pub(crate) fn cancel(&mut self, task: HostTaskId) {
        let device = if self.waits.iter().any(|(_, it)| *it == task) {
            self.waits.retain(|(_, it)| *it != task);
            "timer"
        } else if self.reading.as_ref().is_some_and(|it| it.task == task) {
            self.given_up = self.reading.take();
            "sensor"
        } else if self.serial.read.is_some_and(|(it, _)| it == task) {
            self.serial.read = None;
            "serial read"
        } else if self.serial.flushes.contains(&task) {
            self.serial.flushes.retain(|it| *it != task);
            "serial flush"
        } else {
            for pin in self.pins.values_mut() {
                pin.watch = pin.watch.filter(|(it, _)| *it != task);
            }
            "pin"
        };
        self.trace.add(format!("{device} cancelled"));
    }

    fn write(&mut self, bytes: &[u8]) -> Outcome {
        let size = bytes.len();
        if size > self.setup.serial_queue {
            self.trace.add(format!("serial refuses {size}"));
            let most = self.setup.serial_queue;
            return Err(Problem::Invalid(format!("the queue holds {most} bytes")));
        }
        if self.serial.queued + size > self.setup.serial_queue {
            self.trace.add("serial busy");
            return Err(Problem::Busy);
        }
        self.serial.queued += size;
        self.trace
            .add(format!("serial takes {size}: {}", text(bytes)));
        Ok(EmbedValue::Unit)
    }

    fn flush(&mut self, task: HostTaskId) -> Option<Outcome> {
        if self.serial.queued == 0 {
            return Some(Ok(EmbedValue::Unit));
        }
        self.trace.add("serial flush asked");
        self.serial.flushes.push(task);
        None
    }

    pub(crate) fn send(&mut self, bytes: usize) -> Result<Vec<Answer>, String> {
        let queued = &mut self.serial.queued;
        *queued = (queued.checked_sub(bytes))
            .ok_or_else(|| format!("only {queued} bytes are in the queue"))?;
        self.trace.add(format!("serial sent {bytes}"));
        if self.serial.queued > 0 {
            return Ok(Vec::new());
        }
        let done = self.serial.flushes.drain(..);
        Ok(done
            .map(|task| in_time(task, Ok(EmbedValue::Unit)))
            .collect())
    }

    fn read(&mut self, task: HostTaskId, most: i32) -> Option<Outcome> {
        let Some(most) = usize::try_from(most).ok().filter(|&most| most > 0) else {
            return Some(Err(Problem::Invalid("at least one byte".into())));
        };
        if self.serial.read.is_some() {
            return Some(Err(Problem::Busy));
        }
        self.trace.add(format!("serial read asked {most}"));
        let input = self.input(most);
        if input.is_none() {
            self.serial.read = Some((task, most));
        }
        input
    }

    /// What a reader of `most` bytes gets now.
    fn input(&mut self, most: usize) -> Option<Outcome> {
        let input = &mut self.serial.input;
        if !input.is_empty() {
            let bytes: Vec<u8> = input.drain(..most.min(input.len())).collect();
            self.trace
                .add(format!("serial gives {}: {}", bytes.len(), text(&bytes)));
            return Some(Ok(EmbedValue::Bytes(bytes)));
        }
        if !self.serial.lost {
            return None;
        }
        self.serial.lost = false;
        Some(Err(Problem::Exhausted("serial input".into())))
    }

    pub(crate) fn receive(&mut self, bytes: &[u8]) -> Vec<Answer> {
        let room = self.setup.serial_queue - self.serial.input.len();
        let (kept, lost) = bytes.split_at(room.min(bytes.len()));
        self.serial.input.extend(kept);
        self.trace
            .add(format!("serial got {}: {}", bytes.len(), text(bytes)));
        if !lost.is_empty() {
            self.serial.lost = true;
            self.trace.add(format!("serial lost {}", lost.len()));
        }
        let Some((task, most)) = self.serial.read.take() else {
            return Vec::new();
        };
        let answer = self.input(most).expect("something came in");
        vec![in_time(task, answer)]
    }

    fn wait(&mut self, task: HostTaskId, deadline: i64) -> Option<Outcome> {
        if deadline <= self.trace.now() {
            return Some(Ok(EmbedValue::Unit));
        }
        if self.waits.len() == self.setup.timers {
            self.trace.add("timer busy");
            return Some(Err(Problem::Busy));
        }
        self.trace.add(format!("timer set {deadline}"));
        self.waits.push((deadline, task));
        None
    }

    pub(crate) fn next_deadline(&self) -> Option<i64> {
        self.waits.iter().map(|(deadline, _)| *deadline).min()
    }

    /// The waits that end now, in the order they began.
    pub(crate) fn reached(&mut self, now: i64) -> Vec<Answer> {
        let (done, later) = (self.waits.drain(..)).partition(|(deadline, _)| *deadline <= now);
        self.waits = later;
        self.trace.add("timer");
        let done: Vec<(i64, HostTaskId)> = done;
        (done.into_iter())
            .map(|(_, task)| in_time(task, Ok(EmbedValue::Unit)))
            .collect()
    }

    fn take_pin(&mut self, pin: i32, way: &str) -> Result<(), Problem> {
        if self.setup.firmware_pins.contains(&pin) || self.pins.get(&pin).is_some_and(|it| it.taken)
        {
            self.trace.add(format!("pin {pin} busy"));
            return Err(Problem::Busy);
        }
        if !self.setup.pins.contains(&pin) {
            self.trace.add(format!("pin {pin} missing"));
            return Err(Problem::Unsupported(format!("pin {pin}")));
        }
        self.trace.add(format!("pin {pin} {way}"));
        self.pins.entry(pin).or_default().taken = true;
        Ok(())
    }

    fn set_pin(&mut self, pin: i32, high: bool) -> EmbedValue {
        self.trace.add(format!("pin {pin} {}", name(high)));
        self.pins.entry(pin).or_default().high = high;
        EmbedValue::Unit
    }

    fn watch(&mut self, task: HostTaskId, pin: i32, from: bool) -> Option<Outcome> {
        let state = self.pins.entry(pin).or_default();
        if state.high != from {
            return Some(Ok(level(state.high)));
        }
        if state.watch.is_some() {
            return Some(Err(Problem::Busy));
        }
        state.watch = Some((task, from));
        self.trace.add(format!("pin {pin} watched"));
        None
    }

    pub(crate) fn drive(&mut self, pin: i32, high: bool) -> Result<Vec<Answer>, String> {
        if !self.setup.pins.contains(&pin) {
            return Err(format!("the board has no pin {pin}"));
        }
        self.trace.add(format!("pin {pin} driven {}", name(high)));
        let state = self.pins.entry(pin).or_default();
        state.high = high;
        let seen = state.watch.take_if(|(_, from)| *from != high);
        let seen = seen.map(|(task, _)| in_time(task, Ok(level(high))));
        Ok(seen.into_iter().collect())
    }

    fn fill(&mut self, task: HostTaskId, block: i32) -> Option<Outcome> {
        // the sensor writes to its last block until it has stopped
        if self.still_writes() {
            self.trace.add("sensor busy");
            return Some(Err(Problem::Busy));
        }
        let Some(memory) = &self.memory else {
            return Some(Err(Problem::Unsupported("fill".into())));
        };
        match memory.begin_transfer(block, "sensor", Direction::Receive) {
            Ok(bytes) => {
                let bytes = i32::try_from(bytes.len()).unwrap_or(i32::MAX);
                let refused = self.ask_sensor(task, bytes, Place::Block(block));
                if refused.is_some()
                    && let Some(memory) = &self.memory
                {
                    memory.end_transfer(block, &[]);
                }
                refused
            }
            Err(problem) => Some(Err(problem)),
        }
    }

    /// Whether the sensor writes to memory that nobody waits for any more.
    fn still_writes(&self) -> bool {
        let into = self.given_up.as_ref().map(|reading| &reading.into);
        matches!(into, Some(Place::Block(_) | Place::Slot(_)))
    }

    fn ask_sensor(&mut self, task: HostTaskId, bytes: i32, into: Place) -> Option<Outcome> {
        if usize::try_from(bytes) != Ok(self.setup.block) {
            let block = self.setup.block;
            return Some(Err(Problem::Invalid(format!("a block has {block} bytes"))));
        }
        if self.reading.is_some() {
            self.trace.add("sensor busy");
            return Some(Err(Problem::Busy));
        }
        self.trace.add(match &into {
            Place::Copy => "sensor asked".to_owned(),
            Place::Block(block) => format!("sensor asked into block {block}"),
            Place::Slot(_) => "sensor asked into a slot".to_owned(),
        });
        self.reading = Some(Reading { task, into });
        None
    }

    pub(crate) fn block(&mut self, from: usize) -> Result<Vec<Answer>, String> {
        let readings: Vec<u8> = (from..from + self.setup.block)
            .map(|i| u8::try_from((73 * i + 19) % 256).expect("a byte"))
            .collect();
        // a block that was given up comes first
        let late = self.given_up.is_some();
        let reading = self.given_up.take().or_else(|| self.reading.take());
        let reading = reading.ok_or("nobody asked the sensor for a block")?;
        let when = if late { "late" } else { "gives" };
        self.trace.add(format!("sensor {when} from {from}"));
        let (value, filled) = match (reading.into, &self.memory) {
            (Place::Block(block), Some(memory)) => {
                memory.end_transfer(block, &readings);
                (EmbedValue::Unit, None)
            }
            (Place::Slot(lease), _) => (EmbedValue::Unit, Some((lease, readings))),
            _ => (EmbedValue::Bytes(readings), None),
        };
        Ok(vec![Answer {
            task: reading.task,
            result: Ok(value),
            late,
            filled,
        }])
    }

    pub(crate) fn fail(&mut self, device: &str, problem: &str) -> Result<Vec<Answer>, String> {
        let problem = match problem {
            "Timeout" => Problem::Timeout,
            "Disconnected" => Problem::Disconnected,
            other => return Err(format!("no problem `{other}` to fail with")),
        };
        let task = match device {
            "sensor" => self.reading.take().map(|reading| {
                if let (Place::Block(block), Some(memory)) = (reading.into, &self.memory) {
                    memory.end_transfer(block, &[]);
                }
                reading.task
            }),
            "serial" => self.serial.read.take().map(|(task, _)| task),
            other => return Err(format!("no device `{other}` to fail")),
        };
        let task = task.ok_or_else(|| format!("nobody waits for the {device}"))?;
        self.trace.add(format!("{device} fails: {problem:?}"));
        Ok(vec![in_time(task, Err(problem))])
    }
}

fn in_time(task: HostTaskId, result: Outcome) -> Answer {
    Answer {
        task,
        result,
        late: false,
        filled: None,
    }
}

fn line(event: &Event) -> String {
    match event {
        Event::Taken {
            region,
            block,
            bytes,
            padding,
        } => format!("{region} lends block {block}: {bytes} bytes after {padding}"),
        Event::Refused {
            region,
            bytes,
            problem,
        } => format!("{region} refuses {bytes} bytes: {problem:?}"),
        Event::Kept { region, block } => format!("{region} keeps block {block} for its device"),
        Event::Freed { region, block } => format!("{region} has block {block} back"),
    }
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).trim_end().to_owned()
}

fn is_high(level: &EmbedValue) -> bool {
    matches!(level, EmbedValue::Variant { tag, .. } if tag.ends_with("High"))
}

fn level(high: bool) -> EmbedValue {
    EmbedValue::variant(if high { "High" } else { "Low" }, Vec::new())
}

const fn name(high: bool) -> &'static str {
    if high { "high" } else { "low" }
}
