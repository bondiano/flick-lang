//! Opt-in trace of the save-to-result path of `flick repl --watch`, read by
//! `vm/bench/watch-latency.py`. With `FLICK_REPL_WATCH_TRACE` naming a file,
//! each step appends one JSON line stamped with the wall clock in
//! microseconds, so the bench can line it up with the moment it saved a
//! file and the moment the value reached the terminal. Without the variable
//! nothing is measured or written.

use std::env;
use std::fs::{File, OpenOptions};
use std::io::Write as _;
use std::sync::{Mutex, OnceLock};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use serde_json::{Value, json};

/// The variable naming the file the trace is appended to.
const TRACE_VAR: &str = "FLICK_REPL_WATCH_TRACE";

static SINK: OnceLock<Option<Mutex<File>>> = OnceLock::new();

fn sink() -> Option<&'static Mutex<File>> {
    SINK.get_or_init(|| {
        let path = env::var_os(TRACE_VAR)?;
        let file = OpenOptions::new().create(true).append(true).open(path);
        file.ok().map(Mutex::new)
    })
    .as_ref()
}

/// Appends an `event` line; `fields` is built only when tracing.
pub fn emit(event: &str, fields: impl FnOnce() -> Value) {
    let Some(sink) = sink() else {
        return;
    };
    let now = SystemTime::now().duration_since(UNIX_EPOCH);
    let text = line(now.map_or(0, |d| micros(d.as_micros())), event, fields());
    if let Ok(mut file) = sink.lock() {
        let _ = writeln!(file, "{text}");
    }
}

/// Appends a `phase` line named `name` with the microseconds since `started`.
pub fn phase(name: &str, started: Instant, fields: impl FnOnce() -> Value) {
    emit("phase", || {
        let mut fields = fields();
        let us = micros(started.elapsed().as_micros());
        match &mut fields {
            Value::Object(map) => {
                map.insert("name".to_owned(), name.into());
                map.insert("us".to_owned(), us.into());
                fields
            }
            _ => json!({ "name": name, "us": us }),
        }
    });
}

fn micros(us: u128) -> u64 {
    u64::try_from(us).unwrap_or(u64::MAX)
}

/// `{"t": t, "ev": event, ...fields}`.
fn line(t: u64, event: &str, fields: Value) -> String {
    let mut out = json!({ "t": t, "ev": event });
    if let (Value::Object(out), Value::Object(fields)) = (&mut out, fields) {
        out.extend(fields);
    }
    out.to_string()
}

#[cfg(test)]
mod tests {
    use serde_json::{Value, json};

    use super::line;

    fn parsed(text: &str) -> Value {
        serde_json::from_str(text).expect("one JSON object")
    }

    #[test]
    fn a_line_carries_its_time_event_and_fields() {
        let text = line(7, "phase", json!({ "name": "check", "us": 12 }));
        assert!(!text.contains('\n'));
        assert_eq!(
            parsed(&text),
            json!({ "t": 7, "ev": "phase", "name": "check", "us": 12 })
        );
        assert_eq!(
            parsed(&line(8, "detected", Value::Null)),
            json!({ "t": 8, "ev": "detected" })
        );
    }
}
