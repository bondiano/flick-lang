use std::collections::BTreeSet;

use flick_vm::embed::device::{Region, Transfer};
use flick_vm::embed::memory::Direction;
use serde::Deserialize;

/// One run: the board, what happens to it, and the trace it has to leave.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Scenario {
    pub name: String,
    #[serde(default)]
    pub(crate) board: Setup,
    pub(crate) steps: Vec<Step>,
    pub(crate) trace: Vec<String>,
}

impl Scenario {
    /// Reads the JSON form.
    pub fn parse(text: &str) -> Result<Self, String> {
        serde_json::from_str(text).map_err(|error| error.to_string())
    }
}

/// What the board has.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub(crate) struct Setup {
    /// The services left out of the manifest.
    pub(crate) without: BTreeSet<String>,
    /// The pins a program may take.
    pub(crate) pins: BTreeSet<i32>,
    /// The pins the firmware keeps for itself.
    pub(crate) firmware_pins: BTreeSet<i32>,
    /// The bytes the serial line holds on their way out, and on their way in.
    pub(crate) serial_queue: usize,
    /// How many waits the timer can keep.
    pub(crate) timers: usize,
    /// The bytes of a block of the sensor.
    pub(crate) block: usize,
    pub(crate) regions: Vec<RegionSetup>,
}

impl Default for Setup {
    fn default() -> Self {
        Self {
            without: BTreeSet::new(),
            pins: BTreeSet::from([3, 5]),
            firmware_pins: BTreeSet::from([7]),
            serial_queue: 64,
            timers: 4,
            block: 64,
            regions: Vec::new(),
        }
    }
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct RegionSetup {
    name: String,
    bytes: usize,
    #[serde(default)]
    read_only: bool,
    /// The alignment a block needs before the sensor can write to it; without
    /// it the sensor cannot reach the region.
    sensor_align: Option<usize>,
}

impl RegionSetup {
    pub(crate) fn region(&self) -> Region {
        let transfers = self.sensor_align.map(|align| Transfer {
            device: "sensor".into(),
            direction: Direction::Receive,
            align,
            max_bytes: self.bytes,
        });
        Region {
            name: self.name.clone(),
            bytes: self.bytes,
            align: 4,
            read_only: self.read_only,
            transfers: transfers.into_iter().collect(),
        }
    }
}

/// Something the scenario does. The program then runs until it waits again.
#[derive(Debug, Clone, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum Step {
    /// Calls an export of the image, such as `Cases.Devices.threshold`.
    Start(String),
    /// The call has ended like this: `returned …`, `failed …`, `refused …`.
    End(String),
    /// The clock goes on by microseconds, from one deadline to the next.
    Advance(i64),
    /// The serial line sends this many bytes of its queue.
    Send(usize),
    /// Text comes in on the serial line.
    Receive(String),
    /// Something outside drives an input.
    Drive { pin: i32, high: bool },
    /// The sensor has its next block: the readings `(73 * i + 19) mod 256`
    /// from this `i`.
    Block(usize),
    /// A device that is asked for something fails with this problem.
    Fail { device: String, problem: String },
    /// The host gives the call up.
    Stop,
    /// The board starts again: the call is lost and the clock begins at zero.
    Reset,
}
