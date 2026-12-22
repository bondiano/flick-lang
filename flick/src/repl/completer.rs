//! Live-session `reedline::Completer` and IDE-style completion menu for `flick repl`.
//!
//! Queries `flick_core::repl::Session::complete_pending` via a thread-safe
//! [`CompletionHandle`] on a dedicated background thread with a bounded wait
//! budget so typing never blocks: fast results arrive immediately as
//! [`CompletionResult::Fresh`], while slower queries return
//! [`CompletionResult::Stale`] / [`CompletionResult::Pending`] and refresh the
//! open [`IdeMenu`] automatically via [`Completer::poll_completion`].

use std::env;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::thread;
use std::time::{Duration, Instant};

use flick_core::repl::ReplCompletion;
use reedline::{
    Color, Completer, CompletionOrigin, CompletionResult, CompletionStatus, DescriptionMode,
    IdeMenu, MenuBuilder, ReedlineMenu, Span, Suggestion, Suggestions,
};

use super::completer_paths::complete_load_paths;
use super::engine::CompletionHandle;

/// Menu identifier shared between [`build_completion_menu`] and Tab keybindings.
pub const COMPLETION_MENU_NAME: &str = "flick_completion_menu";

/// Interactive synchronous wait cap before returning stale/pending results so
/// keystrokes are never blocked by a busy worker.
pub const DEFAULT_WAIT_BUDGET: Duration = Duration::from_millis(25);

/// Builds the reedline [`IdeMenu`] configured for Flick REPL completions.
pub fn build_completion_menu(color: bool) -> ReedlineMenu {
    let mut menu = IdeMenu::default()
        .with_name(COMPLETION_MENU_NAME)
        .with_min_completion_width(18)
        .with_max_completion_width(72)
        .with_max_completion_height(12)
        .with_padding(1)
        .with_cursor_offset(0)
        .with_description_mode(DescriptionMode::PreferRight)
        .with_min_description_width(18)
        .with_max_description_width(56)
        .with_max_description_height(6)
        .with_description_offset(1)
        .with_correct_cursor_pos(true)
        .with_default_border();
    if color {
        menu = menu
            .with_text_style(Color::White.normal())
            .with_selected_text_style(Color::Black.on(Color::Cyan).bold())
            .with_match_text_style(Color::LightCyan.bold())
            .with_selected_match_text_style(Color::Black.on(Color::LightCyan).bold())
            .with_description_text_style(Color::LightGray.normal());
    }
    ReedlineMenu::EngineCompleter(Box::new(menu))
}

#[derive(Debug, Clone)]
struct CompletionQuery {
    line: String,
    query_at: u32,
    dotted: bool,
    span_start: usize,
    span_end: usize,
    prefix: String,
    fallback_word_start: Option<usize>,
}

struct CompleteJob {
    generation: u64,
    epoch: u64,
    origin: CompletionOrigin,
    query: CompletionQuery,
}

struct CompleteAnswer {
    generation: u64,
    epoch: u64,
    origin: CompletionOrigin,
    suggestions: Suggestions,
}

/// Non-blocking reedline [`Completer`] backed by the live REPL session.
pub struct FlickCompleter {
    req_tx: Sender<CompleteJob>,
    res_rx: Receiver<CompleteAnswer>,
    base_dir: PathBuf,
    session_epoch: Arc<AtomicU64>,
    wait_budget: Duration,
    next_gen: u64,
    in_flight: Option<(u64, u64, CompletionOrigin)>,
    last_fresh: Option<(u64, CompletionOrigin, Suggestions)>,
    ready_unconsumed: bool,
}

impl FlickCompleter {
    /// Creates a completer backed by `handle`, resolving `:load` paths from
    /// `project_root` (or the current working directory when outside a project).
    pub fn new(
        handle: Option<CompletionHandle>,
        project_root: Option<PathBuf>,
        session_epoch: Arc<AtomicU64>,
    ) -> Self {
        Self::with_wait_budget(handle, project_root, session_epoch, DEFAULT_WAIT_BUDGET)
    }

    /// Creates a completer with an explicit synchronous wait budget before
    /// falling back to stale/pending results.
    pub fn with_wait_budget(
        handle: Option<CompletionHandle>,
        project_root: Option<PathBuf>,
        session_epoch: Arc<AtomicU64>,
        wait_budget: Duration,
    ) -> Self {
        let base_dir = project_root
            .or_else(|| env::current_dir().ok())
            .unwrap_or_else(|| PathBuf::from("."));
        let (req_tx, req_rx) = mpsc::channel::<CompleteJob>();
        let (res_tx, res_rx) = mpsc::channel::<CompleteAnswer>();
        let _ = thread::Builder::new()
            .name("flick-repl-complete".to_owned())
            .spawn(move || completion_worker(handle.as_ref(), &req_rx, &res_tx));

        Self {
            req_tx,
            res_rx,
            base_dir,
            session_epoch,
            wait_budget,
            next_gen: 0,
            in_flight: None,
            last_fresh: None,
            ready_unconsumed: false,
        }
    }

    fn drain_answers(&mut self) {
        while let Ok(answer) = self.res_rx.try_recv() {
            self.accept_answer(answer);
        }
    }

    fn accept_answer(&mut self, answer: CompleteAnswer) {
        if let Some((req_id, _, _)) = &self.in_flight
            && answer.generation == *req_id
        {
            self.in_flight = None;
            self.ready_unconsumed = true;
        }
        self.last_fresh = Some((answer.epoch, answer.origin, answer.suggestions));
    }

    fn stale_fallback(&self, epoch: u64) -> CompletionResult {
        if let Some((cached_epoch, origin, suggestions)) = &self.last_fresh
            && *cached_epoch == epoch
            && !suggestions.is_empty()
        {
            return CompletionResult::stale_or_pending(Arc::clone(suggestions), origin.clone());
        }
        CompletionResult::Pending
    }
}

impl Completer for FlickCompleter {
    fn complete(&mut self, line: &str, pos: usize) -> CompletionResult {
        self.drain_answers();
        let clamped = clamp_char_boundary(line, pos);
        let epoch = self.session_epoch.load(Ordering::Acquire);

        if let Some(path_items) = complete_load_paths(&self.base_dir, line, clamped) {
            self.in_flight = None;
            self.ready_unconsumed = false;
            return CompletionResult::fresh(path_items);
        }

        if let Some((cached_epoch, origin, suggestions)) = &self.last_fresh
            && *cached_epoch == epoch
            && origin.matches(line, clamped)
        {
            self.ready_unconsumed = false;
            return CompletionResult::fresh(Arc::clone(suggestions));
        }

        let already_in_flight = self
            .in_flight
            .as_ref()
            .is_some_and(|(_, e, origin)| *e == epoch && origin.matches(line, clamped));

        let target_gen = if already_in_flight {
            self.in_flight
                .as_ref()
                .map_or(self.next_gen, |(g, _, _)| *g)
        } else {
            self.next_gen = self.next_gen.saturating_add(1);
            let req_id = self.next_gen;
            let origin = CompletionOrigin::new(line, clamped);
            let query = build_query(line, clamped);
            let _ = self.req_tx.send(CompleteJob {
                generation: req_id,
                epoch,
                origin: origin.clone(),
                query,
            });
            self.in_flight = Some((req_id, epoch, origin));
            req_id
        };

        let deadline = Instant::now() + self.wait_budget;
        while let Some(remaining) = deadline.checked_duration_since(Instant::now()) {
            match self.res_rx.recv_timeout(remaining) {
                Ok(answer) => {
                    let matched = answer.generation == target_gen;
                    self.accept_answer(answer);
                    if matched {
                        self.ready_unconsumed = false;
                        if let Some((_, _, suggestions)) = &self.last_fresh {
                            return CompletionResult::fresh(Arc::clone(suggestions));
                        }
                    }
                }
                Err(RecvTimeoutError::Timeout | RecvTimeoutError::Disconnected) => break,
            }
        }

        self.stale_fallback(epoch)
    }

    fn poll_completion(&mut self) -> CompletionStatus {
        self.drain_answers();
        if self.ready_unconsumed {
            self.ready_unconsumed = false;
            return CompletionStatus::Ready;
        }
        if self.in_flight.is_some() {
            CompletionStatus::Pending
        } else {
            CompletionStatus::Idle
        }
    }
}

fn completion_worker(
    handle: Option<&CompletionHandle>,
    req_rx: &Receiver<CompleteJob>,
    res_tx: &Sender<CompleteAnswer>,
) {
    while let Ok(mut job) = req_rx.recv() {
        // Coalesce bursts of keystrokes: process only the latest queued request.
        while let Ok(newer) = req_rx.try_recv() {
            job = newer;
        }
        let suggestions: Suggestions = match handle {
            Some(query_fn) => run_query(query_fn.as_ref(), &job.query).into(),
            None => Vec::new().into(),
        };
        if res_tx
            .send(CompleteAnswer {
                generation: job.generation,
                epoch: job.epoch,
                origin: job.origin,
                suggestions,
            })
            .is_err()
        {
            break;
        }
    }
}

fn run_query(
    query_fn: &(dyn Fn(&str, u32, bool) -> Vec<ReplCompletion> + Send + Sync),
    query: &CompletionQuery,
) -> Vec<Suggestion> {
    let (items, span) = query_items(query_fn, query);
    items
        .into_iter()
        .map(|item| format_suggestion(item, span))
        .collect()
}

/// RPC and terminal requests must agree on both the prefix to replace and
/// the position of the dot that separates it from a module or record.
pub(super) fn complete_at(
    input: &str,
    at: u32,
    complete: impl Fn(&str, u32, bool) -> Vec<ReplCompletion>,
) -> Vec<ReplCompletion> {
    let query = build_query(input, clamp_char_boundary(input, at as usize));
    query_items(complete, &query).0
}

fn query_items(
    complete: impl Fn(&str, u32, bool) -> Vec<ReplCompletion>,
    query: &CompletionQuery,
) -> (Vec<ReplCompletion>, Span) {
    let mut items = complete(&query.line, query.query_at, query.dotted);
    items.retain(|item| item.label.starts_with(&query.prefix));
    // For `:doc Host.Co` / `:i Host.Co`, fall back to full qualified module completion.
    if items.is_empty()
        && query.dotted
        && let Some(start) = query.fallback_word_start
    {
        let prefix = &query.line[start..query.span_end];
        items = complete(
            &query.line,
            u32::try_from(query.span_end).unwrap_or(u32::MAX),
            false,
        );
        items.retain(|item| item.label.starts_with(prefix));
        return (items, Span::new(start, query.span_end));
    }
    (items, Span::new(query.span_start, query.span_end))
}

/// Formats one [`ReplCompletion`] into a reedline [`Suggestion`] with its kind
/// badge, type signature, and optional doc-comment summary line.
pub fn format_suggestion(item: ReplCompletion, span: Span) -> Suggestion {
    let badge = kind_badge(item.kind);
    let is_prose_detail = matches!(item.kind, "command" | "option" | "keyword");
    let display_override = match (&item.detail, is_prose_detail) {
        (Some(sig), false) if !sig.is_empty() => format!("{badge} {}  {sig}", item.label),
        _ => format!("{badge} {}", item.label),
    };
    let description = match (item.detail, item.documentation, is_prose_detail) {
        (Some(sig), Some(doc), false) if !sig.is_empty() && !doc.is_empty() => {
            Some(format!("{sig} — {doc}"))
        }
        (_, Some(doc), _) if !doc.is_empty() => Some(doc),
        (Some(detail), _, _) if !detail.is_empty() => Some(detail),
        _ => None,
    };
    Suggestion {
        value: item.label,
        display_override: Some(display_override),
        description,
        span,
        append_whitespace: false,
        ..Suggestion::default()
    }
}

/// Short fixed-style badge rendered before each candidate name in the IDE menu.
pub fn kind_badge(kind: &str) -> &'static str {
    match kind {
        "local" => "[loc]",
        "value" => "[val]",
        "constructor" => "[con]",
        "type" => "[typ]",
        "module" => "[mod]",
        "field" => "[fld]",
        "operation" => "[op] ",
        "keyword" => "[kw] ",
        "command" => "[cmd]",
        "option" => "[opt]",
        "file" => "[fl] ",
        "dir" => "[dir]",
        _ => "[sym]",
    }
}

fn build_query(line: &str, pos: usize) -> CompletionQuery {
    let lead = line.len() - line.trim_start().len();
    if line[lead..].starts_with(':') {
        let after_lead = &line[lead..];
        let cmd_len = after_lead
            .find(char::is_whitespace)
            .unwrap_or(after_lead.len());
        let cmd_end = lead + cmd_len;
        if pos <= cmd_end {
            let start = lead.min(pos);
            return CompletionQuery {
                line: line.to_owned(),
                query_at: u32::try_from(pos).unwrap_or(u32::MAX),
                dotted: false,
                span_start: start,
                span_end: pos,
                prefix: line[start..pos].to_owned(),
                fallback_word_start: None,
            };
        }
        let cmd = &line[lead..cmd_end];
        let rest_raw = &line[cmd_end..];
        let gap = rest_raw.len() - rest_raw.trim_start().len();
        let arg_start = (cmd_end + gap).min(pos);
        if matches!(cmd, ":browse" | ":b") {
            let start = word_start_with(line, pos, |c| c.is_alphanumeric() || c == '_' || c == '.')
                .max(arg_start);
            return CompletionQuery {
                line: line.to_owned(),
                query_at: u32::try_from(pos).unwrap_or(u32::MAX),
                dotted: false,
                span_start: start,
                span_end: pos,
                prefix: line[start..pos].to_owned(),
                fallback_word_start: None,
            };
        }
        if matches!(cmd, ":set" | ":backend") {
            let start = word_start_with(line, pos, |c| c.is_alphanumeric() || c == '_' || c == '-')
                .max(arg_start);
            return CompletionQuery {
                line: line.to_owned(),
                query_at: u32::try_from(pos).unwrap_or(u32::MAX),
                dotted: false,
                span_start: start,
                span_end: pos,
                prefix: line[start..pos].to_owned(),
                fallback_word_start: None,
            };
        }
        let ws_word_start = line[..pos]
            .rmatch_indices(char::is_whitespace)
            .next()
            .map_or(0, |(i, sep)| i + sep.len());
        if line[ws_word_start..pos].starts_with('-')
            && matches!(
                cmd,
                ":js"
                    | ":go"
                    | ":ir"
                    | ":bc"
                    | ":bytecode"
                    | ":compare"
                    | ":search"
                    | ":time"
                    | ":alloc"
                    | ":profile"
                    | ":stack"
                    | ":reload"
            )
        {
            return CompletionQuery {
                line: line.to_owned(),
                query_at: u32::try_from(pos).unwrap_or(u32::MAX),
                dotted: false,
                span_start: ws_word_start,
                span_end: pos,
                prefix: line[ws_word_start..pos].to_owned(),
                fallback_word_start: None,
            };
        }
        let allow_module_fallback = matches!(
            cmd,
            ":i" | ":info"
                | ":doc"
                | ":ls"
                | ":k"
                | ":kind"
                | ":deps"
                | ":dependents"
                | ":impact"
                | ":promote"
        );
        return build_flick_query(line, pos, arg_start, allow_module_fallback);
    }

    build_flick_query(line, pos, 0, false)
}

fn build_flick_query(
    line: &str,
    pos: usize,
    floor: usize,
    allow_module_fallback: bool,
) -> CompletionQuery {
    let mut ident_start =
        word_start_with(line, pos, |c| c.is_ascii_alphanumeric() || c == '_').max(floor);
    // Support completing `let!` when the cursor is right after `!`.
    if ident_start == pos
        && pos >= floor + 4
        && line[..pos].ends_with("let!")
        && (pos == floor + 4
            || !line[..pos - 4]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_'))
    {
        ident_start = pos - 4;
    }

    let is_single_dot = ident_start > floor
        && line.as_bytes()[ident_start - 1] == b'.'
        && !(ident_start >= floor + 2 && line.as_bytes()[ident_start - 2] == b'.')
        && !preceded_by_numeric_literal(&line[floor..ident_start - 1]);

    if is_single_dot {
        let dot_pos = ident_start - 1;
        let fallback_word_start = allow_module_fallback.then(|| {
            word_start_with(line, pos, |c| {
                c.is_ascii_alphanumeric() || c == '_' || c == '.'
            })
            .max(floor)
        });
        CompletionQuery {
            line: line.to_owned(),
            query_at: u32::try_from(dot_pos).unwrap_or(u32::MAX),
            dotted: true,
            span_start: ident_start,
            span_end: pos,
            prefix: line[ident_start..pos].to_owned(),
            fallback_word_start,
        }
    } else {
        CompletionQuery {
            line: line.to_owned(),
            query_at: u32::try_from(pos).unwrap_or(u32::MAX),
            dotted: false,
            span_start: ident_start,
            span_end: pos,
            prefix: line[ident_start..pos].to_owned(),
            fallback_word_start: None,
        }
    }
}

fn preceded_by_numeric_literal(before_dot: &str) -> bool {
    let start = before_dot
        .rfind(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .map_or(0, |i| i + 1);
    let token = &before_dot[start..];
    token.bytes().next().is_some_and(|b| b.is_ascii_digit())
}

fn word_start_with(line: &str, pos: usize, is_word: impl Fn(char) -> bool) -> usize {
    let before = &line[..pos];
    before.rfind(|c: char| !is_word(c)).map_or(0, |i| {
        i + before[i..].chars().next().map_or(1, char::len_utf8)
    })
}

fn clamp_char_boundary(text: &str, pos: usize) -> usize {
    let mut idx = pos.min(text.len());
    while idx > 0 && !text.is_char_boundary(idx) {
        idx -= 1;
    }
    idx
}

#[cfg(test)]
mod tests;
