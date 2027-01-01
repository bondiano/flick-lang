//! What an event of `tracing` says to the report.

use std::fmt::Debug;

use tracing::field::{Field, Visit};

/// The fields of an event that say what was timed.
#[derive(Default)]
pub(super) struct Fields {
    pub(super) stage: Option<String>,
    pub(super) miss: Option<String>,
    pub(super) rerun: Option<String>,
    pub(super) rejected: Option<String>,
    pub(super) remote: Option<String>,
    pub(super) module: Option<String>,
    pub(super) reason: Option<String>,
    pub(super) message: Option<String>,
    pub(super) counter: Option<String>,
    pub(super) micros: Option<u64>,
    pub(super) bytes: Option<u64>,
    pub(super) count: Option<u64>,
    pub(super) max: Option<u64>,
}

impl Visit for Fields {
    fn record_u64(&mut self, field: &Field, value: u64) {
        match field.name() {
            "micros" => self.micros = Some(value),
            "bytes" => self.bytes = Some(value),
            "count" => self.count = Some(value),
            "max" => self.max = Some(value),
            _ => {}
        }
    }

    fn record_str(&mut self, field: &Field, value: &str) {
        self.record_debug(field, &format_args!("{value}"));
    }

    fn record_debug(&mut self, field: &Field, value: &dyn Debug) {
        let slot = match field.name() {
            "stage" => &mut self.stage,
            "miss" => &mut self.miss,
            "rerun" => &mut self.rerun,
            "rejected" => &mut self.rejected,
            "remote" => &mut self.remote,
            "module" => &mut self.module,
            "reason" => &mut self.reason,
            "message" => &mut self.message,
            "counter" => &mut self.counter,
            _ => return,
        };
        *slot = Some(format!("{value:?}"));
    }
}
