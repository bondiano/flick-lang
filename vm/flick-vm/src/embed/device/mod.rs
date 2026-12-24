//! The host side of the package `device`: the functions of each service, the
//! reasons to refuse, and the manifest that says which services and memory a
//! board has.

mod regions;

pub use regions::{Event, Memory, Region, Transfer, Usage};

use super::error::HostCallOutcome;
use super::value::EmbedValue;

/// A namespace of host functions, with the Flick type of each one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Service {
    pub namespace: &'static str,
    pub functions: &'static [(&'static str, &'static str)],
}

pub const SERIAL: Service = Service {
    namespace: "host:device/serial",
    functions: &[
        ("write", "Bytes ->{IO; DeviceError} Unit"),
        ("flush", "Unit ->{Async, IO; DeviceError} Unit"),
        ("read", "Int ->{Async, IO; DeviceError} Bytes"),
    ],
};

pub const TIMER: Service = Service {
    namespace: "host:device/timer",
    functions: &[
        ("now", "Unit ->{IO} Int64"),
        ("wait_until", "Int64 ->{Async, IO; DeviceError} Unit"),
    ],
};

pub const PINS: Service = Service {
    namespace: "host:device/pins",
    functions: &[
        ("take_output", "Int -> Level ->{IO; DeviceError} Unit"),
        ("take_input", "Int ->{IO; DeviceError} Unit"),
        ("give_back", "Int ->{IO} Unit"),
        ("write_level", "Int -> Level ->{IO; DeviceError} Unit"),
        ("read_level", "Int ->{IO; DeviceError} Level"),
        (
            "wait_change",
            "Int -> Level ->{Async, IO; DeviceError} Level",
        ),
    ],
};

pub const SENSOR: Service = Service {
    namespace: "host:device/sensor",
    functions: &[
        ("read_block", "Int ->{Async, IO; DeviceError} Bytes"),
        ("fill_block", "Int ->{Async, IO; DeviceError} Unit"),
    ],
};

/// The blocks of [`Manifest::memory`]. The VM supplies this one itself.
pub const MEMORY: Service = Service {
    namespace: "host:device/memory",
    functions: &[
        (
            "take_block",
            "{ align : Int; bytes : Int; region : String; use : Use } ->{IO; DeviceError} Int",
        ),
        ("give_back_block", "Int ->{IO} Unit"),
        (
            "write_block",
            "Int -> Int -> Bytes ->{IO; DeviceError} Unit",
        ),
        ("read_block", "Int -> Int -> Int ->{IO; DeviceError} Bytes"),
    ],
};

/// What a board has. With a manifest a program may call the services named
/// here and no others.
#[derive(Debug, Clone, Default)]
pub struct Manifest {
    pub services: Vec<Service>,
    /// The memory that `Device.Memory` lends; `None` leaves the service out.
    pub memory: Option<Memory>,
}

/// Why an operation of a device did not happen: `Device.Problem`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Problem {
    Unsupported(String),
    Invalid(String),
    Busy,
    Timeout,
    Disconnected,
    Misplaced(String),
    Misaligned(i32),
    Exhausted(String),
}

impl Problem {
    /// The `DeviceError` a program receives.
    #[must_use]
    pub fn error(self) -> EmbedValue {
        let (name, fields) = match self {
            Self::Unsupported(what) => ("Unsupported", vec![EmbedValue::String(what)]),
            Self::Invalid(what) => ("Invalid", vec![EmbedValue::String(what)]),
            Self::Busy => ("Busy", Vec::new()),
            Self::Timeout => ("Timeout", Vec::new()),
            Self::Disconnected => ("Disconnected", Vec::new()),
            Self::Misplaced(region) => ("Misplaced", vec![EmbedValue::String(region)]),
            Self::Misaligned(bytes) => ("Misaligned", vec![EmbedValue::Int(bytes)]),
            Self::Exhausted(region) => ("Exhausted", vec![EmbedValue::String(region)]),
        };
        let problem = EmbedValue::variant(format!("Device.Problem.{name}"), fields);
        EmbedValue::variant("Device.DeviceError.DeviceError", vec![problem])
    }
}

impl From<Result<EmbedValue, Problem>> for HostCallOutcome {
    fn from(result: Result<EmbedValue, Problem>) -> Self {
        match result {
            Ok(value) => Self::Ready(value),
            Err(problem) => Self::TypedError(problem.error()),
        }
    }
}
