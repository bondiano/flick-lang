//! Argument parsing, statistics, formatting, and backend-neutral timing for
//! `:time`, `:alloc`, and `:profile` (`#1020`).
#![cfg_attr(not(feature = "vm"), allow(dead_code))]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use super::engine::{EngineResponse, PhraseTiming, ReplEngine};

/// Parsed arguments for `:time [--runs N] <expr>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TimeArgs {
    pub runs: usize,
    pub expr: String,
}

/// Parsed arguments for `:alloc [--check-leaks] <expr>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AllocArgs {
    pub check_leaks: bool,
    pub expr: String,
}

/// Parsed arguments for `:profile [--interval N] [--folded <file>] <expr>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProfileArgs {
    pub interval: Option<u64>,
    pub folded: Option<PathBuf>,
    pub expr: String,
}

/// Optional VM execution counters attached to a `:time` summary.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct TimeVmCounts {
    pub dispatches: u64,
    pub frames: u64,
    pub native_region_entries: u64,
}

/// Allocation summary rendered by `:alloc`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct AllocSummary {
    pub allocations: usize,
    pub frees: usize,
    pub reuses: usize,
    pub dups: usize,
    pub drops: usize,
    pub peak_live_objects: usize,
    pub leaked_objects: usize,
}

/// Resolved profile stack entry for table & folded-stack rendering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProfileRow {
    pub label: String,
    pub self_samples: u64,
    pub total_samples: u64,
}

/// Parses `:time [--runs N] <expr>`.
pub fn parse_time_args(rest: &str) -> Result<TimeArgs, String> {
    let mut runs = 1usize;
    let mut cursor = rest.trim_start();
    while cursor.starts_with("--") {
        let (flag, after) = split_first_word(cursor);
        if flag == "--" {
            if is_line_comment(after) {
                break;
            }
            cursor = after.trim_start();
            break;
        } else if flag == "--runs" {
            let (val, tail) = split_first_word(after.trim_start());
            runs = parse_positive_usize(val, "--runs")?;
            cursor = tail.trim_start();
        } else if let Some(val) = flag.strip_prefix("--runs=") {
            runs = parse_positive_usize(val, "--runs")?;
            cursor = after.trim_start();
        } else {
            return Err(format!(
                "unknown `:time` option `{flag}` (usage: :time [--runs <N>] <expr>)"
            ));
        }
    }
    if cursor.is_empty() {
        return Err("usage: :time [--runs <N>] <expr>".to_owned());
    }
    Ok(TimeArgs {
        runs,
        expr: cursor.to_owned(),
    })
}

/// Parses `:alloc [--check-leaks] <expr>`.
pub fn parse_alloc_args(rest: &str) -> Result<AllocArgs, String> {
    let mut check_leaks = false;
    let mut cursor = rest.trim_start();
    while cursor.starts_with("--") {
        let (flag, after) = split_first_word(cursor);
        if flag == "--" {
            if is_line_comment(after) {
                break;
            }
            cursor = after.trim_start();
            break;
        } else if flag == "--check-leaks" {
            check_leaks = true;
            cursor = after.trim_start();
        } else {
            return Err(format!(
                "unknown `:alloc` option `{flag}` (usage: :alloc [--check-leaks] <expr>)"
            ));
        }
    }
    if cursor.is_empty() {
        return Err("usage: :alloc [--check-leaks] <expr>".to_owned());
    }
    Ok(AllocArgs {
        check_leaks,
        expr: cursor.to_owned(),
    })
}

/// Parses `:profile [--interval N] [--folded <file>] <expr>`.
pub fn parse_profile_args(rest: &str) -> Result<ProfileArgs, String> {
    let mut interval = None;
    let mut folded = None;
    let mut cursor = rest.trim_start();
    while cursor.starts_with("--") {
        if let Some(after_eq) = cursor.strip_prefix("--folded=") {
            let (val, tail) = split_path_arg(after_eq)?;
            if val.is_empty() {
                return Err("`--folded` requires a file path".to_owned());
            }
            folded = Some(PathBuf::from(val));
            cursor = tail.trim_start();
            continue;
        }
        let (flag, after) = split_first_word(cursor);
        if flag == "--" {
            if is_line_comment(after) {
                break;
            }
            cursor = after.trim_start();
            break;
        } else if flag == "--interval" {
            let (val, tail) = split_first_word(after.trim_start());
            interval = Some(parse_positive_u64(val, "--interval")?);
            cursor = tail.trim_start();
        } else if let Some(val) = flag.strip_prefix("--interval=") {
            interval = Some(parse_positive_u64(val, "--interval")?);
            cursor = after.trim_start();
        } else if flag == "--folded" {
            let (val, tail) = split_path_arg(after.trim_start())?;
            if val.is_empty() {
                return Err("`--folded` requires a file path".to_owned());
            }
            folded = Some(PathBuf::from(val));
            cursor = tail.trim_start();
        } else {
            return Err(format!(
                "unknown `:profile` option `{flag}` (usage: :profile [--interval <N>] [--folded <file>] <expr>)"
            ));
        }
    }
    if cursor.is_empty() {
        return Err("usage: :profile [--interval <N>] [--folded <file>] <expr>".to_owned());
    }
    Ok(ProfileArgs {
        interval,
        folded,
        expr: cursor.to_owned(),
    })
}

/// Extracts the expression slice after flags for multi-line REPL validation.
#[must_use]
pub fn expr_after_measure_flags<'a>(cmd: &str, rest: &'a str) -> Option<&'a str> {
    let mut cursor = rest.trim_start();
    match cmd {
        ":time" => {
            while cursor.starts_with("--") {
                let (flag, after) = split_first_word(cursor);
                if flag == "--" {
                    if !is_line_comment(after) {
                        cursor = after.trim_start();
                    }
                    break;
                } else if flag == "--runs" {
                    let (_, tail) = split_first_word(after.trim_start());
                    cursor = tail.trim_start();
                } else if flag.starts_with("--runs=") {
                    cursor = after.trim_start();
                } else {
                    break;
                }
            }
            Some(cursor)
        }
        ":alloc" => {
            while cursor.starts_with("--") {
                let (flag, after) = split_first_word(cursor);
                if flag == "--" {
                    if !is_line_comment(after) {
                        cursor = after.trim_start();
                    }
                    break;
                } else if flag == "--check-leaks" {
                    cursor = after.trim_start();
                } else {
                    break;
                }
            }
            Some(cursor)
        }
        ":profile" => {
            while cursor.starts_with("--") {
                if let Some(after_eq) = cursor.strip_prefix("--folded=") {
                    match split_path_arg(after_eq) {
                        Ok((_, tail)) => {
                            cursor = tail.trim_start();
                            continue;
                        }
                        Err(_) => break,
                    }
                }
                let (flag, after) = split_first_word(cursor);
                if flag == "--" {
                    if !is_line_comment(after) {
                        cursor = after.trim_start();
                    }
                    break;
                } else if flag == "--interval" {
                    let (_, tail) = split_first_word(after.trim_start());
                    cursor = tail.trim_start();
                } else if flag == "--folded" {
                    match split_path_arg(after.trim_start()) {
                        Ok((_, tail)) => cursor = tail.trim_start(),
                        Err(_) => break,
                    }
                } else if flag.starts_with("--interval=") {
                    cursor = after.trim_start();
                } else {
                    break;
                }
            }
            Some(cursor)
        }
        _ => None,
    }
}

fn is_line_comment(after: &str) -> bool {
    after
        .split_once('\n')
        .is_some_and(|(same_line, _)| !same_line.trim().is_empty())
}

fn split_path_arg(s: &str) -> Result<(String, &str), String> {
    let mut chars = s.char_indices();
    let Some((_, first)) = chars.next() else {
        return Ok((String::new(), ""));
    };
    if first == '"' || first == '\'' {
        let mut out = String::new();
        let mut escaped = false;
        for (idx, ch) in chars {
            if escaped {
                out.push(ch);
                escaped = false;
                continue;
            }
            if first == '"' && ch == '\\' {
                escaped = true;
                continue;
            }
            if ch == first {
                let rest = &s[idx + ch.len_utf8()..];
                if !rest.is_empty() && !rest.starts_with(char::is_whitespace) {
                    return Err("`--folded` quoted path must be followed by whitespace".to_owned());
                }
                return Ok((out, rest));
            }
            out.push(ch);
        }
        return Err("unterminated quoted path for `--folded`".to_owned());
    }
    let (word, tail) = split_first_word(s);
    Ok((word.to_owned(), tail))
}

fn split_first_word(s: &str) -> (&str, &str) {
    match s.find(char::is_whitespace) {
        Some(idx) => (&s[..idx], &s[idx..]),
        None => (s, ""),
    }
}

fn parse_positive_usize(raw: &str, flag: &str) -> Result<usize, String> {
    let n = raw
        .parse::<usize>()
        .map_err(|_| format!("`{flag}` expects a positive integer, got `{raw}`"))?;
    if n == 0 {
        return Err(format!("`{flag}` must be at least 1"));
    }
    Ok(n)
}

fn parse_positive_u64(raw: &str, flag: &str) -> Result<u64, String> {
    let n = raw
        .parse::<u64>()
        .map_err(|_| format!("`{flag}` expects a positive integer, got `{raw}`"))?;
    if n == 0 {
        return Err(format!("`{flag}` must be at least 1"));
    }
    Ok(n)
}

/// Formats a duration in seconds into readable `ns`, `µs`, `ms`, or `s` units.
#[must_use]
pub fn format_seconds(secs: f64) -> String {
    if secs < 1e-6 {
        format!("{:.0} ns", secs * 1e9)
    } else if secs < 1e-3 {
        format!("{:.1} µs", secs * 1e6)
    } else if secs < 1.0 {
        format!("{:.2} ms", secs * 1e3)
    } else {
        format!("{secs:.3} s")
    }
}

/// Computes the linear-interpolated median and interquartile range (`Q3 - Q1`)
/// over a non-empty slice of samples.
#[must_use]
pub fn median_and_iqr(samples: &[f64]) -> (f64, f64) {
    if samples.is_empty() {
        return (0.0, 0.0);
    }
    let mut sorted = samples.to_vec();
    sorted.sort_by(f64::total_cmp);
    let med = quantile(&sorted, 0.5);
    let q1 = quantile(&sorted, 0.25);
    let q3 = quantile(&sorted, 0.75);
    (med, (q3 - q1).max(0.0))
}

fn quantile(sorted: &[f64], p: f64) -> f64 {
    if sorted.len() == 1 {
        return sorted[0];
    }
    #[allow(clippy::cast_precision_loss)]
    let pos = p * (sorted.len() - 1) as f64;
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
    let lo = pos.floor() as usize;
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
    let hi = pos.ceil() as usize;
    #[allow(clippy::cast_precision_loss)]
    let frac = pos - lo as f64;
    sorted[lo] + frac * (sorted[hi] - sorted[lo])
}

/// Formats the `:time` summary for single or multi-run measurements.
#[must_use]
pub fn format_time_summary(
    backend_name: &str,
    wall_secs: &[f64],
    timings: &[Option<PhraseTiming>],
    vm_counts: Option<TimeVmCounts>,
) -> String {
    let mut line = String::new();
    #[allow(clippy::cast_precision_loss)]
    let build_secs: Vec<f64> = timings
        .iter()
        .filter_map(|t| t.and_then(|p| p.build_ms))
        .map(|ms| ms as f64 / 1000.0)
        .collect();
    #[allow(clippy::cast_precision_loss)]
    let run_secs: Vec<f64> = timings
        .iter()
        .filter_map(|t| t.and_then(|p| p.run_ms))
        .map(|ms| ms as f64 / 1000.0)
        .collect();

    if wall_secs.len() <= 1 {
        let wall = wall_secs.first().copied().unwrap_or(0.0);
        let _ = write!(line, "wall: {}", format_seconds(wall));
        if let (Some(&b), Some(&r)) = (build_secs.first(), run_secs.first()) {
            let _ = write!(
                line,
                " (build: {}, run: {})",
                format_seconds(b),
                format_seconds(r)
            );
        }
    } else {
        let (med, iqr) = median_and_iqr(wall_secs);
        let _ = write!(
            line,
            "runs: {} | median: {} | IQR: {}",
            wall_secs.len(),
            format_seconds(med),
            format_seconds(iqr)
        );
        if !build_secs.is_empty() && !run_secs.is_empty() {
            let (b_med, _) = median_and_iqr(&build_secs);
            let (r_med, _) = median_and_iqr(&run_secs);
            let _ = write!(
                line,
                " (build median: {}, run median: {})",
                format_seconds(b_med),
                format_seconds(r_med)
            );
        }
    }

    if let Some(counts) = vm_counts {
        let _ = write!(
            line,
            " | dispatches: {} | frames: {} | native regions: {}",
            counts.dispatches, counts.frames, counts.native_region_entries
        );
    } else if build_secs.is_empty() {
        let _ = write!(line, " (backend: {backend_name})");
    }
    line
}

/// Formats the `:alloc` summary line.
#[must_use]
pub fn format_alloc_summary(stats: AllocSummary, check_leaks: bool) -> String {
    let mut out = format!(
        "allocations: {} | frees: {} | reuse (FBIP): {} | RC inc: {} | RC dec: {} | peak live: {}",
        stats.allocations,
        stats.frees,
        stats.reuses,
        stats.dups,
        stats.drops,
        stats.peak_live_objects
    );
    if check_leaks {
        let verdict = if stats.leaked_objects == 0 {
            "ok"
        } else {
            "LEAK"
        };
        let _ = write!(out, " | leaks: {} ({verdict})", stats.leaked_objects);
    }
    out
}

/// Formats a source-mapped `:profile` top table and optionally writes folded
/// flamegraph stacks to `folded_path`.
pub fn render_profile_output(
    total_dispatches: u64,
    total_samples: u64,
    interval: u64,
    stacks: &BTreeMap<Vec<String>, u64>,
    folded_path: Option<&PathBuf>,
) -> Result<String, String> {
    let mut self_counts: BTreeMap<&str, u64> = BTreeMap::new();
    let mut total_counts: BTreeMap<&str, u64> = BTreeMap::new();
    for (stack, &count) in stacks {
        if let Some(leaf) = stack.last() {
            *self_counts.entry(leaf.as_str()).or_insert(0) += count;
        }
        let mut seen = Vec::with_capacity(stack.len());
        for frame in stack {
            if !seen.contains(&frame.as_str()) {
                seen.push(frame.as_str());
                *total_counts.entry(frame.as_str()).or_insert(0) += count;
            }
        }
    }

    let mut rows: Vec<ProfileRow> = total_counts
        .into_iter()
        .map(|(label, total_samples)| ProfileRow {
            label: label.to_owned(),
            self_samples: self_counts.get(label).copied().unwrap_or(0),
            total_samples,
        })
        .collect();
    rows.sort_by(|a, b| {
        b.self_samples
            .cmp(&a.self_samples)
            .then_with(|| b.total_samples.cmp(&a.total_samples))
            .then_with(|| a.label.cmp(&b.label))
    });

    let mut out = format!(
        "profile: {total_samples} samples (interval: {interval} instructions, dispatches: {total_dispatches})"
    );
    if rows.is_empty() || total_samples == 0 {
        out.push_str("\n(no samples recorded)");
    } else {
        out.push_str("\n  self%   total%   samples  function (source)");
        #[allow(clippy::cast_precision_loss)]
        let denom = total_samples as f64;
        for row in rows.iter().take(25) {
            #[allow(clippy::cast_precision_loss)]
            let self_pct = (row.self_samples as f64 / denom) * 100.0;
            #[allow(clippy::cast_precision_loss)]
            let total_pct = (row.total_samples as f64 / denom) * 100.0;
            let _ = write!(
                out,
                "\n  {:5.1}%   {:5.1}%  {:8}  {}",
                self_pct, total_pct, row.self_samples, row.label
            );
        }
    }

    if let Some(path) = folded_path {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent).map_err(|err| {
                format!(
                    "failed to create directory `{}` for folded profile: {err}",
                    parent.display()
                )
            })?;
        }
        let mut folded = String::new();
        for (stack, &count) in stacks {
            let _ = writeln!(folded, "{} {count}", stack.join(";"));
        }
        fs::write(path, folded)
            .map_err(|err| format!("failed to write folded profile `{}`: {err}", path.display()))?;
        let _ = write!(out, "\nwrote folded stacks to {}", path.display());
    }
    Ok(out)
}

/// Runs `:time [--runs N] <expr>` on any [`ReplEngine`] via ephemeral evaluation
/// callbacks so non-VM engines report wall time, replay build/run splits, and
/// median + IQR without committing `it` into the session.
pub fn run_time_loop<E: ReplEngine + ?Sized>(
    engine: &mut E,
    args: &str,
    interrupt: &Arc<AtomicBool>,
    mut run_once: impl FnMut(&mut E, &str, Arc<AtomicBool>) -> EngineResponse,
) -> EngineResponse {
    let parsed = match parse_time_args(args) {
        Ok(p) => p,
        Err(message) => {
            return EngineResponse::Error {
                stdout: String::new(),
                message,
            };
        }
    };

    let mut wall_secs = Vec::with_capacity(parsed.runs);
    let mut timings = Vec::with_capacity(parsed.runs);
    let mut first_stdout = String::new();
    let mut first_result: Option<String> = None;

    for run_idx in 0..parsed.runs {
        if interrupt.load(Ordering::Acquire) {
            return EngineResponse::Interrupted {
                stdout: first_stdout,
            };
        }
        let started = Instant::now();
        let resp = run_once(engine, &parsed.expr, Arc::clone(interrupt));
        let elapsed: Duration = started.elapsed();
        match resp {
            EngineResponse::Output { stdout, result } => {
                if run_idx == 0 {
                    first_stdout = stdout;
                    first_result = result;
                }
                wall_secs.push(elapsed.as_secs_f64());
                timings.push(engine.last_timing());
            }
            other => return other,
        }
    }

    let summary = format_time_summary(engine.backend_name(), &wall_secs, &timings, None);
    let result = match first_result {
        Some(val) if !val.is_empty() => format!("{val}\n{summary}"),
        _ => summary,
    };
    EngineResponse::Output {
        stdout: first_stdout,
        result: Some(result),
    }
}
