//! Shared test-runner discovery, selection, value inspection, and assertion
//! formatting helpers used by both Reference and the Engine test runners.

use std::sync::Arc;
#[cfg(not(target_arch = "wasm32"))]
use std::time::{Duration, Instant};

use crate::primitives;
use flick_vm_core::sandbox::SandboxConfig;
use flick_vm_core::{
    CauseToken, Data, Error, Heap, LanguageExit, PluginInvoker, Reason, TestCaseResult, Value,
};

/// Metadata discovered for one leaf test case before any test body executes.
#[derive(Debug, Clone, PartialEq)]
pub struct DiscoveredTest {
    pub name: String,
    pub place: Option<String>,
    pub skip: bool,
    pub only: bool,
    pub serial: bool,
    pub timeout_ms: Option<f64>,
}

/// Policy controlling how `Test.only` markers affect test selection.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum OnlyMode {
    /// If any non-skipped case in the suite is marked `only`, skip ordinary cases.
    #[default]
    Auto,
    /// Another suite in the same multi-suite run has an active `only` case, so
    /// non-`only` cases in this suite must be skipped.
    ForceOnly,
    /// Reject the run before executing any test body if any case is marked `only`.
    Forbid,
}

/// The sandbox a test suite runs in and the VM plugins linked to it.
#[derive(Debug, Clone, Copy)]
pub struct TestSandbox<'a> {
    pub config: &'a SandboxConfig,
    pub plugins: &'a Arc<dyn PluginInvoker>,
}

/// Selection and policy options applied before any test body executes.
#[derive(Debug, Clone, Copy, Default)]
pub struct TestRunOptions<'a> {
    pub skip_groups: &'a [&'a str],
    pub filter: Option<&'a str>,
    pub only_mode: OnlyMode,
    pub default_timeout_ms: Option<f64>,
    /// `None` runs the suite unrestricted and with no plugin.
    pub sandbox: Option<TestSandbox<'a>>,
}

/// Outcome of executing a test suite with explicit [`TestRunOptions`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TestRunOutcome {
    /// Suite completed with selected cases run and skipped cases recorded.
    Completed(Vec<TestCaseResult>),
    /// Suite was rejected before executing any case because `OnlyMode::Forbid`
    /// encountered one or more cases marked `Test.only`.
    ForbiddenOnly(Vec<String>),
}

/// Formats the CLI `--forbid-only` rejection message matching the JS and Go runners.
#[must_use]
pub fn format_forbid_only(marked: &[String]) -> String {
    let verb = if marked.len() == 1 { " is" } else { "s are" };
    let mut out = format!("--forbid-only: {} test{verb} marked only\n", marked.len());
    for name in marked {
        out.push_str("  ");
        out.push_str(name);
        out.push('\n');
    }
    out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeafKind {
    Pure,
    Effect,
    Clock,
    Property,
}

pub struct DiscoveredNode {
    pub meta: DiscoveredTest,
    pub kind: LeafKind,
    /// Non-owning representation of the leaf `Test.Test.$*` value inside the
    /// rooted suite value; valid until the suite value is dropped.
    pub node: Value,
}

pub enum PlannedCase {
    Run(DiscoveredNode),
    Skip(String),
}

pub enum SelectionPlan {
    Run(Vec<PlannedCase>),
    ForbiddenOnly(Vec<String>),
}

#[derive(Clone)]
struct InheritedMarks {
    skip: bool,
    only: bool,
    serial: bool,
    timeout_ms: Option<f64>,
    place: Option<String>,
}

pub fn discover_test_list(
    heap: &Heap,
    prefix: &str,
    list_val: &Value,
    skip_groups: &[&str],
    default_timeout_ms: Option<f64>,
) -> Result<Vec<DiscoveredNode>, Error> {
    let mut out = Vec::new();
    let marks = InheritedMarks {
        skip: false,
        only: false,
        serial: false,
        timeout_ms: default_timeout_ms,
        place: None,
    };
    discover_list_inner(heap, prefix, list_val, skip_groups, &marks, &mut out)?;
    Ok(out)
}

fn discover_list_inner(
    heap: &Heap,
    prefix: &str,
    list_val: &Value,
    skip_groups: &[&str],
    marks: &InheritedMarks,
    out: &mut Vec<DiscoveredNode>,
) -> Result<(), Error> {
    let items = list_reps(heap, list_val)?;
    for item in &items {
        discover_node_inner(heap, prefix, item, skip_groups, marks, out)?;
    }
    Ok(())
}

fn discover_node_inner(
    heap: &Heap,
    prefix: &str,
    node: &Value,
    skip_groups: &[&str],
    marks: &InheritedMarks,
    out: &mut Vec<DiscoveredNode>,
) -> Result<(), Error> {
    let tag = heap.tag(node)?.to_owned();
    match tag.as_str() {
        "Test.Test.$Group" => {
            let name = string_field(heap, node, 0)?;
            let children = heap.field(node, 1)?.representation();
            let full = format!("{prefix} > {name}");
            let child_marks = InheritedMarks {
                skip: marks.skip || skip_groups.contains(&name.as_str()),
                place: None,
                ..marks.clone()
            };
            discover_list_inner(heap, &full, &children, skip_groups, &child_marks, out)
        }
        "Test.Test.$At" => {
            let place = string_field(heap, node, 0)?;
            let inner = heap.field(node, 1)?.representation();
            let child_marks = InheritedMarks {
                place: Some(place),
                ..marks.clone()
            };
            discover_node_inner(heap, prefix, &inner, skip_groups, &child_marks, out)
        }
        "Test.Test.$Skip" => {
            let inner = heap.field(node, 0)?.representation();
            let child_marks = InheritedMarks {
                skip: true,
                ..marks.clone()
            };
            discover_node_inner(heap, prefix, &inner, skip_groups, &child_marks, out)
        }
        "Test.Test.$Only" => {
            let inner = heap.field(node, 0)?.representation();
            let child_marks = InheritedMarks {
                only: true,
                ..marks.clone()
            };
            discover_node_inner(heap, prefix, &inner, skip_groups, &child_marks, out)
        }
        "Test.Test.$Serial" => {
            let inner = heap.field(node, 0)?.representation();
            let child_marks = InheritedMarks {
                serial: true,
                ..marks.clone()
            };
            discover_node_inner(heap, prefix, &inner, skip_groups, &child_marks, out)
        }
        "Test.Test.$Timeout" => {
            let ms = float_field(heap, node, 0)?;
            let inner = heap.field(node, 1)?.representation();
            let child_marks = InheritedMarks {
                timeout_ms: Some(ms),
                ..marks.clone()
            };
            discover_node_inner(heap, prefix, &inner, skip_groups, &child_marks, out)
        }
        "Test.Test.$Pure" | "Test.Test.$Effect" | "Test.Test.$Clock" | "Test.Test.$Property" => {
            let kind = match tag.as_str() {
                "Test.Test.$Pure" => LeafKind::Pure,
                "Test.Test.$Effect" => LeafKind::Effect,
                "Test.Test.$Clock" => LeafKind::Clock,
                _ => LeafKind::Property,
            };
            let name = format!("{prefix} > {}", string_field(heap, node, 0)?);
            out.push(DiscoveredNode {
                meta: DiscoveredTest {
                    name,
                    place: marks.place.clone(),
                    skip: marks.skip,
                    only: marks.only,
                    serial: marks.serial,
                    timeout_ms: marks.timeout_ms,
                },
                kind,
                node: node.representation(),
            });
            Ok(())
        }
        "Test.Test.$Suite"
        | "Test.Test.$BeforeAll"
        | "Test.Test.$BeforeEach"
        | "Test.Test.$AfterEach"
        | "Test.Test.$AfterAll"
        | "Test.Test.$Share" => {
            if marks.skip {
                return Ok(());
            }
            Err(Error::UnsupportedOperation(
                "unsupported test node kind in VM test runner",
            ))
        }
        _ => Err(Error::UnsupportedOperation("unknown test node tag")),
    }
}

pub fn plan_test_selection(
    nodes: Vec<DiscoveredNode>,
    options: TestRunOptions<'_>,
) -> SelectionPlan {
    if options.only_mode == OnlyMode::Forbid {
        let marked: Vec<String> = nodes
            .iter()
            .filter(|n| n.meta.only)
            .map(|n| n.meta.name.clone())
            .collect();
        if !marked.is_empty() {
            return SelectionPlan::ForbiddenOnly(marked);
        }
    }
    let only_marked = options.only_mode == OnlyMode::ForceOnly
        || nodes.iter().any(|n| n.meta.only && !n.meta.skip);
    let filter = options.filter.unwrap_or("");
    let mut planned = Vec::with_capacity(nodes.len());
    for node in nodes {
        if !node.meta.name.contains(filter) {
            continue;
        }
        if node.meta.skip || (only_marked && !node.meta.only) {
            planned.push(PlannedCase::Skip(node.meta.name));
        } else {
            planned.push(PlannedCase::Run(node));
        }
    }
    SelectionPlan::Run(planned)
}

/// Number of VM steps executed per slice before re-checking an active test deadline.
pub const TEST_TIMEOUT_SLICE_STEPS: usize = 256;

/// Step budget granted for interrupt unwinding and scope finalizers after a
/// test timeout fires before forcing unmasked interruption.
pub const TEST_TIMEOUT_UNWIND_GRACE_STEPS: u64 = 1_000_000;

/// Active wall-clock (native or host-callback) and virtual-clock (non-`clock_test`) deadline.
#[derive(Debug, Clone, Copy)]
pub struct TestDeadline {
    timeout_ms: f64,
    #[cfg(not(target_arch = "wasm32"))]
    wall_deadline: Option<Instant>,
    #[cfg(target_arch = "wasm32")]
    host_deadline_ns: Option<u128>,
    virtual_deadline_ns: Option<u64>,
}

impl TestDeadline {
    pub fn start(timeout_ms: Option<f64>, virtual_start_ns: Option<u64>) -> Option<Self> {
        Self::start_with_host(timeout_ms, virtual_start_ns, None)
    }

    pub fn start_with_host(
        timeout_ms: Option<f64>,
        virtual_start_ns: Option<u64>,
        host_start_ns: Option<u128>,
    ) -> Option<Self> {
        let ms = timeout_ms?;
        if ms.is_nan() || (ms.is_infinite() && ms.is_sign_positive()) {
            return None;
        }
        let clamped_ms = ms.max(0.0);
        #[cfg(not(target_arch = "wasm32"))]
        let _ = host_start_ns;
        #[cfg(not(target_arch = "wasm32"))]
        let wall_deadline = Duration::try_from_secs_f64(clamped_ms / 1000.0)
            .ok()
            .and_then(|dur| Instant::now().checked_add(dur));
        #[cfg(target_arch = "wasm32")]
        let host_deadline_ns = host_start_ns.and_then(|start_ns| {
            let nanos = clamped_ms * 1_000_000.0;
            if !nanos.is_finite() || nanos >= 18_446_744_073_709_551_616.0 {
                None
            } else {
                #[expect(
                    clippy::cast_possible_truncation,
                    clippy::cast_sign_loss,
                    reason = "clamped_ms is non-negative and nanos < 2^64"
                )]
                Some(start_ns.saturating_add(u128::from(nanos as u64)))
            }
        });
        let virtual_deadline_ns = virtual_start_ns.and_then(|start_ns| {
            let nanos = clamped_ms * 1_000_000.0;
            if nanos >= 18_446_744_073_709_551_616.0 {
                None
            } else {
                #[expect(
                    clippy::cast_possible_truncation,
                    clippy::cast_sign_loss,
                    reason = "clamped_ms is non-negative and nanos < 2^64"
                )]
                Some(start_ns.saturating_add(nanos as u64))
            }
        });
        Some(Self {
            timeout_ms: ms,
            #[cfg(not(target_arch = "wasm32"))]
            wall_deadline,
            #[cfg(target_arch = "wasm32")]
            host_deadline_ns,
            virtual_deadline_ns,
        })
    }

    pub const fn timeout_ms(self) -> f64 {
        self.timeout_ms
    }

    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub const fn wall_deadline(self) -> Option<Instant> {
        self.wall_deadline
    }

    pub fn is_wall_expired(self, host_now_ns: Option<u128>) -> bool {
        #[cfg(not(target_arch = "wasm32"))]
        {
            let _ = host_now_ns;
            self.wall_deadline
                .is_some_and(|deadline| Instant::now() >= deadline)
        }
        #[cfg(target_arch = "wasm32")]
        {
            self.timeout_ms <= 0.0
                || self
                    .host_deadline_ns
                    .zip(host_now_ns)
                    .is_some_and(|(deadline, now)| now >= deadline)
        }
    }

    pub fn is_expired(self, virtual_now_ns: u64) -> bool {
        self.is_expired_with_host(virtual_now_ns, None)
    }

    pub fn is_expired_with_host(self, virtual_now_ns: u64, host_now_ns: Option<u128>) -> bool {
        self.is_wall_expired(host_now_ns)
            || self
                .virtual_deadline_ns
                .is_some_and(|deadline| virtual_now_ns >= deadline)
    }
}

pub fn format_timeout_message(timeout_ms: f64) -> String {
    let shown = if timeout_ms == 0.0 {
        "0".to_owned()
    } else if timeout_ms.is_finite()
        && timeout_ms.fract() == 0.0
        && timeout_ms.abs() < 9_007_199_254_740_992.0
    {
        format!("{timeout_ms:.0}")
    } else {
        format!("{timeout_ms}")
    };
    format!("timed out after {shown} ms")
}

/// Outcome of running a test slice loop under an optional [`TestDeadline`].
pub enum RunWithTimeout {
    Finished(LanguageExit),
    TimedOut(f64),
}

pub fn timeout_case(name: String, timeout_ms: f64) -> TestCaseResult {
    TestCaseResult {
        name,
        place: None,
        passed: false,
        skipped: false,
        message: Some(format_timeout_message(timeout_ms)),
    }
}

pub const fn skipped_case(name: String) -> TestCaseResult {
    TestCaseResult {
        name,
        place: None,
        passed: true,
        skipped: true,
        message: None,
    }
}

pub fn collect_assertion_outcome(
    heap: &mut Heap,
    name: String,
    exit: LanguageExit,
) -> Result<TestCaseResult, Error> {
    let val = match exit {
        LanguageExit::Success(v) => v,
        LanguageExit::Failure(cause) => {
            let msg = describe_test_failure(heap, &cause)?;
            heap.drop_cause(cause)?;
            return Ok(TestCaseResult {
                name,
                place: None,
                passed: false,
                skipped: false,
                message: Some(msg),
            });
        }
    };
    let tag = heap.tag(&val)?.to_owned();
    let res = if tag == "Test.Assertion.Pass" {
        TestCaseResult {
            name,
            place: None,
            passed: true,
            skipped: false,
            message: None,
        }
    } else if tag == "Test.Assertion.Failed" {
        let msg = string_field(heap, &val, 0)?;
        TestCaseResult {
            name,
            place: None,
            passed: false,
            skipped: false,
            message: Some(msg),
        }
    } else {
        heap.drop_value(val)?;
        return Err(Error::UnsupportedOperation(
            "unexpected test assertion value",
        ));
    };
    heap.drop_value(val)?;
    Ok(res)
}

pub fn describe_test_failure(heap: &Heap, cause: &CauseToken) -> Result<String, Error> {
    let mut parts = Vec::new();
    for reason in heap.cause_reasons(cause)? {
        match reason {
            Reason::Fail(v) => {
                if let Ok("Test.AssertionFailed.AssertionFailed") = heap.tag(v) {
                    parts.push(string_field(heap, v, 0)?);
                } else {
                    parts.push(format!("fail: {}", primitives::show_value(heap, v)?));
                }
            }
            Reason::Die(d) => {
                parts.push(format!("die: {}", primitives::describe_defect(heap, d)?));
            }
            Reason::Interrupt { .. } => parts.push("interrupted".into()),
        }
    }
    Ok(parts.join("; "))
}

pub fn string_field(heap: &Heap, val: &Value, index: usize) -> Result<String, Error> {
    let field = heap.field(val, index)?;
    let Value::Object(tok) = field else {
        return Err(Error::UnsupportedOperation("expected string field"));
    };
    match &heap.object(tok.id())?.data {
        Data::String(s) => Ok(s.clone()),
        Data::Utf16(u) => Ok(String::from_utf16_lossy(u)),
        _ => Err(Error::UnsupportedOperation("expected string field")),
    }
}

fn float_field(heap: &Heap, val: &Value, index: usize) -> Result<f64, Error> {
    match heap.field(val, index)? {
        Value::Float(ms) => Ok(*ms),
        Value::Int(ms) => Ok(f64::from(*ms)),
        _ => Err(Error::UnsupportedOperation("expected float timeout field")),
    }
}

pub fn list_reps(heap: &Heap, val: &Value) -> Result<Vec<Value>, Error> {
    let Value::Object(tok) = val else {
        return Err(Error::UnsupportedOperation("expected list"));
    };
    match &heap.object(tok.id())?.data {
        Data::Tagged { tag, fields, .. } if tag == "$list" => {
            Ok(fields.iter().map(Value::representation).collect())
        }
        Data::ListSlice {
            backing,
            offset,
            len,
        } => {
            let Value::Object(btok) = backing else {
                return Err(Error::UnsupportedOperation("invalid list slice backing"));
            };
            let Data::Tagged { fields, .. } = &heap.object(btok.id())?.data else {
                return Err(Error::UnsupportedOperation("invalid list slice backing"));
            };
            Ok(fields[*offset..*offset + *len]
                .iter()
                .map(Value::representation)
                .collect())
        }
        _ => Err(Error::UnsupportedOperation("expected list")),
    }
}
