//! Scope, selection and navigation history for the bytecode inspector.

use std::ops::Range;

use crossterm::event::KeyCode;
use flick_vm::tier1::{DisasmFunction, DisasmInstr, DisasmPools, DisasmView};

use super::mouse::{Action, Pane};
use crate::repl::bytecode::BytecodeView;
use crate::repl::view::ViewScope;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Code,
    Pools,
    Metrics,
    Text,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Focus {
    Functions,
    Instructions,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Target {
    Function(usize),
    Instruction(usize),
}

impl Target {
    pub(super) fn label(self) -> String {
        match self {
            Self::Function(id) => format!("f{id}"),
            Self::Instruction(pc) => format!("{pc:04}"),
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub(super) enum Pool {
    Globals,
    Tags,
    Operations,
    DictionaryFields,
    Loops,
}

impl Pool {
    pub(super) const ALL: [Self; 5] = [
        Self::Globals,
        Self::Tags,
        Self::Operations,
        Self::DictionaryFields,
        Self::Loops,
    ];

    pub(super) const fn label(self) -> &'static str {
        match self {
            Self::Globals => "Globals",
            Self::Tags => "Tags",
            Self::Operations => "Effects",
            Self::DictionaryFields => "Dictionaries",
            Self::Loops => "Loops",
        }
    }

    pub(super) fn len(self, pools: &DisasmPools) -> usize {
        match self {
            Self::Globals => pools.globals.len(),
            Self::Tags => pools.tags.len(),
            Self::Operations => pools.operations.len(),
            Self::DictionaryFields => pools.dictionary_fields.len(),
            Self::Loops => pools.loops.len(),
        }
    }

    pub(super) fn row(self, pools: &DisasmPools, idx: usize) -> String {
        match self {
            Self::Globals => {
                let global = &pools.globals[idx];
                let region = if global.in_phrase { "" } else { "  · session" };
                format!(
                    "g{}  f{}  {}.{}{region}",
                    global.index, global.code, global.module, global.name
                )
            }
            Self::Tags => format!("t{idx}  {}", pools.tags[idx]),
            Self::Operations => {
                let op = &pools.operations[idx];
                let console = if op.console_fallback {
                    "  · console"
                } else {
                    ""
                };
                format!("op#{}  {}.{}{console}", op.index, op.effect, op.op)
            }
            Self::DictionaryFields => format!("#{idx}  {}", pools.dictionary_fields[idx]),
            Self::Loops => format!("loop#{idx}  {}", pools.loops[idx]),
        }
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub(super) struct Cursor {
    pub(super) row: usize,
    pub(super) top: usize,
    pub(super) column: u16,
    page: u16,
    scrolled: bool,
}

impl Cursor {
    pub(super) fn viewport(&mut self, len: usize, height: u16, follow: bool) -> Range<usize> {
        self.page = height.max(1);
        let visible = usize::from(height);
        let last_top = len.saturating_sub(visible);
        if follow && !self.scrolled {
            self.top = self
                .top
                .max(self.row.saturating_add(1).saturating_sub(visible))
                .min(self.row);
        }
        self.top = self.top.min(last_top);
        self.top..self.top.saturating_add(visible).min(len)
    }

    fn select(&mut self, row: usize) {
        self.row = row;
        self.scrolled = false;
    }

    fn scroll(&mut self, rows: isize, len: usize) {
        let last = len.saturating_sub(usize::from(self.page));
        self.top = self.top.saturating_add_signed(rows).min(last);
        self.scrolled = true;
    }

    fn input(&mut self, key: KeyCode, len: usize, follow: bool) {
        let row = if follow { &mut self.row } else { &mut self.top };
        let limit = if follow { 1 } else { usize::from(self.page) };
        let last = len.saturating_sub(limit);
        let page = usize::from(self.page.max(1));
        match key {
            KeyCode::Up | KeyCode::Char('k') => *row = row.saturating_sub(1),
            KeyCode::Down | KeyCode::Char('j') => *row = row.saturating_add(1).min(last),
            KeyCode::PageUp => *row = row.saturating_sub(page),
            KeyCode::PageDown => *row = row.saturating_add(page).min(last),
            KeyCode::Home => *row = 0,
            KeyCode::End => *row = last,
            KeyCode::Left => {
                self.column = self.column.saturating_sub(8);
                return;
            }
            KeyCode::Right => {
                self.column = self.column.saturating_add(8);
                return;
            }
            _ => return,
        }
        self.scrolled = false;
    }
}

#[derive(Debug, Clone, Copy)]
struct Place {
    scope: ViewScope,
    mode: Mode,
    focus: Focus,
    function: usize,
    instruction: Cursor,
    reference: usize,
}

pub(super) struct Explorer<'a> {
    pub(super) view: &'a BytecodeView,
    pub(super) scope: ViewScope,
    pub(super) mode: Mode,
    pub(super) focus: Focus,
    pub(super) visible: Vec<usize>,
    pub(super) functions: Cursor,
    pub(super) instruction: Cursor,
    pub(super) pool_items: Cursor,
    pub(super) pool_tab: usize,
    pub(super) metrics: Cursor,
    pub(super) text: Cursor,
    pub(super) reference: usize,
    pub(super) notice: Option<String>,
    pub(super) find: Option<String>,
    last_find: String,
    history: Vec<Place>,
}

pub(super) struct Preferences {
    mode: Mode,
    focus: Focus,
    pool_tab: usize,
    function: Option<String>,
    pc: Option<usize>,
}

impl<'a> Explorer<'a> {
    pub(super) fn new(view: &'a BytecodeView) -> Self {
        let mut explorer = Self {
            view,
            scope: view.options.scope,
            mode: Mode::Code,
            focus: Focus::Instructions,
            visible: Vec::new(),
            functions: Cursor::default(),
            instruction: Cursor::default(),
            pool_items: Cursor::default(),
            pool_tab: 0,
            metrics: Cursor::default(),
            text: Cursor::default(),
            reference: 0,
            notice: None,
            find: None,
            last_find: String::new(),
            history: Vec::new(),
        };
        explorer.update_scope(Some(view.report.entry));
        explorer
    }

    pub(super) fn preferences(&self) -> Preferences {
        Preferences {
            mode: self.mode,
            focus: self.focus,
            pool_tab: self.pool_tab,
            function: self.function().and_then(|f| f.symbol.clone()),
            pc: self.instruction().map(|instruction| instruction.pc),
        }
    }

    pub(super) fn with_preferences(view: &'a BytecodeView, prefs: &Preferences) -> Self {
        let mut explorer = Self::new(view);
        explorer.mode = prefs.mode;
        explorer.focus = prefs.focus;
        explorer.pool_tab = prefs.pool_tab;
        let matching_symbol = prefs.function.as_deref().and_then(|symbol| {
            explorer
                .visible
                .iter()
                .position(|&i| view.report.functions[i].symbol.as_deref() == Some(symbol))
        });
        if let Some(row) = matching_symbol {
            explorer.functions.row = row;
            if let Some(function) = explorer.function()
                && let Some(pc) = prefs.pc
            {
                explorer.instruction.row = function
                    .instructions
                    .iter()
                    .position(|i| i.pc == pc)
                    .unwrap_or_default();
            }
        }
        explorer
    }

    pub(super) fn report(&self) -> &'a DisasmView {
        &self.view.report
    }

    pub(super) fn function(&self) -> Option<&'a DisasmFunction> {
        self.visible
            .get(self.functions.row)
            .map(|&row| &self.report().functions[row])
    }

    pub(super) fn instruction(&self) -> Option<&'a DisasmInstr> {
        self.function()?.instructions.get(self.instruction.row)
    }

    pub(super) fn pool(&self) -> Pool {
        Pool::ALL[self.pool_tab]
    }

    pub(super) fn raw_text(&self) -> &'a str {
        self.view.raw_text(self.scope)
    }

    pub(super) fn has_history(&self) -> bool {
        !self.history.is_empty()
    }

    pub(super) fn targets(&self) -> Vec<Target> {
        match self.mode {
            Mode::Code if self.focus == Focus::Instructions => self
                .instruction()
                .into_iter()
                .flat_map(|instr| {
                    instr
                        .target_fn
                        .map(Target::Function)
                        .into_iter()
                        .chain(instr.jumps.iter().copied().map(Target::Instruction))
                })
                .collect(),
            Mode::Pools if matches!(self.pool(), Pool::Globals) => self
                .report()
                .pools
                .globals
                .get(self.pool_items.row)
                .map(|g| Target::Function(g.code))
                .into_iter()
                .collect(),
            _ => Vec::new(),
        }
    }

    pub(super) fn input(&mut self, key: KeyCode) {
        self.notice = None;
        match key {
            KeyCode::Char('a') => self.toggle_scope(),
            KeyCode::Char('t') => self.toggle_mode(Mode::Text),
            KeyCode::Char('m') => self.toggle_mode(Mode::Metrics),
            KeyCode::Char('p') => self.toggle_mode(Mode::Pools),
            KeyCode::Char('/') => {
                self.mode = Mode::Code;
                self.focus = Focus::Functions;
                self.find = Some(String::new());
            }
            KeyCode::Char('n') if !self.last_find.is_empty() => self.find_function(true),
            KeyCode::Tab | KeyCode::BackTab => self.tab(key),
            KeyCode::Enter => self.follow(),
            KeyCode::Backspace => self.back(),
            KeyCode::Char('[' | ']') if self.mode == Mode::Code => self.cycle_reference(key),
            key => self.move_cursor(key),
        }
    }

    pub(super) fn click(&mut self, action: Action) {
        self.notice = None;
        self.find = None;
        match action {
            Action::Scope => self.toggle_scope(),
            Action::Focus(focus) => self.focus = focus,
            Action::Function(row) => {
                if self.functions.row != row {
                    self.instruction = Cursor::default();
                    self.reference = 0;
                }
                self.functions.select(row);
                self.focus = Focus::Instructions;
            }
            Action::Instruction { row, reference } => {
                self.instruction.select(row);
                self.focus = Focus::Instructions;
                self.reference = reference.unwrap_or_default();
                if reference.is_some() {
                    self.follow();
                }
            }
        }
    }

    pub(super) fn scroll(&mut self, pane: Pane, rows: isize) {
        let (cursor, len) = match pane {
            Pane::Code(Focus::Functions) => (&mut self.functions, self.visible.len()),
            Pane::Code(Focus::Instructions) => {
                let len = self.function().map_or(0, |f| f.instructions.len());
                (&mut self.instruction, len)
            }
            Pane::Pools => {
                let len = self.pool().len(&self.report().pools);
                (&mut self.pool_items, len)
            }
            Pane::Text => {
                let len = self.raw_text().lines().count();
                (&mut self.text, len)
            }
            Pane::Metrics => (&mut self.metrics, usize::MAX),
        };
        cursor.scroll(rows, len);
    }

    pub(super) fn find_input(&mut self, key: KeyCode) {
        let Some(query) = self.find.as_mut() else {
            return;
        };
        match key {
            KeyCode::Esc => self.find = None,
            KeyCode::Enter => {
                self.last_find = self.find.take().unwrap_or_default();
                self.find_function(false);
            }
            KeyCode::Backspace => {
                query.pop();
            }
            KeyCode::Char(ch) if !ch.is_control() => query.push(ch),
            _ => {}
        }
    }

    fn find_function(&mut self, next: bool) {
        if self.last_find.is_empty() {
            return;
        }
        let query = self.last_find.to_lowercase();
        let start = if next {
            self.functions.row.saturating_add(1)
        } else {
            0
        };
        let row = (start..self.visible.len())
            .chain(0..start.min(self.visible.len()))
            .find(|&row| {
                let function = &self.report().functions[self.visible[row]];
                format!("f{}", function.index) == query
                    || function
                        .symbol
                        .as_deref()
                        .is_some_and(|symbol| symbol.to_lowercase().contains(&query))
            });
        if let Some(row) = row {
            self.focus = Focus::Functions;
            self.mode = Mode::Code;
            self.functions.select(row);
            self.instruction = Cursor::default();
            self.reference = 0;
        } else {
            self.notice = Some(format!("No function matching \"{}\"", self.last_find));
        }
    }

    fn toggle_mode(&mut self, mode: Mode) {
        self.mode = if self.mode == mode { Mode::Code } else { mode };
    }

    fn toggle_scope(&mut self) {
        let current = self.function().map(|f| f.index);
        self.scope = match self.scope {
            ViewScope::PhraseOnly => ViewScope::All,
            ViewScope::All => ViewScope::PhraseOnly,
        };
        self.update_scope(current);
        if self.function().map(|f| f.index) != current {
            self.instruction = Cursor::default();
            self.reference = 0;
        }
        self.text = Cursor::default();
    }

    fn update_scope(&mut self, preferred: Option<usize>) {
        self.visible = self
            .report()
            .functions
            .iter()
            .enumerate()
            .filter_map(|(idx, f)| (f.in_phrase || self.scope == ViewScope::All).then_some(idx))
            .collect();
        let fallback = self.report().entry;
        let row = preferred
            .and_then(|id| self.function_row(id))
            .or_else(|| self.function_row(fallback))
            .unwrap_or_default();
        self.functions.select(row);
    }

    fn function_row(&self, id: usize) -> Option<usize> {
        self.visible
            .iter()
            .position(|&idx| self.report().functions[idx].index == id)
    }

    fn tab(&mut self, key: KeyCode) {
        match self.mode {
            Mode::Code => {
                self.focus = match self.focus {
                    Focus::Functions => Focus::Instructions,
                    Focus::Instructions => Focus::Functions,
                };
            }
            Mode::Pools => {
                let tabs = Pool::ALL.len();
                let direction = if key == KeyCode::Tab { 1 } else { tabs - 1 };
                self.pool_tab = (self.pool_tab + direction) % tabs;
                self.pool_items = Cursor::default();
            }
            Mode::Metrics | Mode::Text => self.mode = Mode::Code,
        }
    }

    fn cycle_reference(&mut self, key: KeyCode) {
        let count = self.targets().len();
        if count > 0 {
            self.reference = cycle_index(self.reference, count, key);
        }
    }

    fn move_cursor(&mut self, key: KeyCode) {
        match self.mode {
            Mode::Code if self.focus == Focus::Functions => {
                let current = self.functions.row;
                self.functions.input(key, self.visible.len(), true);
                if self.functions.row != current {
                    self.instruction = Cursor::default();
                    self.reference = 0;
                }
            }
            Mode::Code => {
                let current = self.instruction.row;
                let len = self.function().map_or(0, |f| f.instructions.len());
                self.instruction.input(key, len, true);
                if self.instruction.row != current {
                    self.reference = 0;
                }
            }
            Mode::Pools => {
                let len = self.pool().len(&self.report().pools);
                self.pool_items.input(key, len, true);
            }
            Mode::Text => self.text.input(key, self.raw_text().lines().count(), false),
            Mode::Metrics => self.metrics.input(key, usize::MAX, false),
        }
    }

    fn follow(&mut self) {
        if self.mode == Mode::Code && self.focus == Focus::Functions {
            self.focus = Focus::Instructions;
            return;
        }
        let targets = self.targets();
        let Some(&target) = targets.get(self.reference.min(targets.len().saturating_sub(1))) else {
            return;
        };
        let Some(current) = self.function() else {
            return;
        };
        let previous = Place {
            function: current.index,
            scope: self.scope,
            mode: self.mode,
            focus: self.focus,
            instruction: self.instruction,
            reference: self.reference,
        };
        match target {
            Target::Function(id) => {
                let Some(function) = self.report().functions.iter().find(|f| f.index == id) else {
                    return;
                };
                if !function.in_phrase && self.scope == ViewScope::PhraseOnly {
                    self.scope = ViewScope::All;
                    self.update_scope(Some(id));
                } else if let Some(row) = self.function_row(id) {
                    self.functions.select(row);
                }
                self.instruction = Cursor::default();
            }
            Target::Instruction(pc) => {
                let Some(row) = current.instructions.iter().position(|instr| instr.pc == pc) else {
                    return;
                };
                self.instruction.select(row);
            }
        }
        self.history.push(previous);
        self.reference = 0;
        self.mode = Mode::Code;
        self.focus = Focus::Instructions;
    }

    fn back(&mut self) {
        if let Some(place) = self.history.pop() {
            self.scope = place.scope;
            self.mode = place.mode;
            self.focus = place.focus;
            self.update_scope(Some(place.function));
            self.instruction = place.instruction;
            self.reference = place.reference;
        } else if self.mode != Mode::Code {
            self.mode = Mode::Code;
        } else {
            self.focus = Focus::Functions;
        }
    }
}

fn cycle_index(value: usize, count: usize, key: KeyCode) -> usize {
    let direction = if key == KeyCode::Char(']') {
        1
    } else {
        count - 1
    };
    (value + direction) % count
}
