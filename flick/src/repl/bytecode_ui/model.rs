//! What the bytecode inspector shows: the report, scope, selection and
//! navigation history. Only [`super::update`] changes it.

use std::ops::Range;

use crossterm::event::KeyCode;
use flick_vm::engine::{DisasmFunction, DisasmInstr, DisasmPools, DisasmView};

use crate::repl::bytecode::BytecodeView;
use crate::repl::view::ViewScope;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Code,
    Pools,
    Metrics,
    Text,
}

impl Mode {
    pub(super) const ALL: [Self; 4] = [Self::Code, Self::Pools, Self::Metrics, Self::Text];

    pub(super) const fn label(self) -> &'static str {
        match self {
            Self::Code => "Code",
            Self::Pools => "Pools",
            Self::Metrics => "Metrics",
            Self::Text => "Text",
        }
    }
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

    pub(super) fn select(&mut self, row: usize) {
        self.row = row;
        self.scrolled = false;
    }

    pub(super) fn scroll(&mut self, rows: isize, len: usize) {
        let last = len.saturating_sub(usize::from(self.page));
        self.top = self.top.saturating_add_signed(rows).min(last);
        self.scrolled = true;
    }

    pub(super) fn input(&mut self, key: KeyCode, len: usize, follow: bool) {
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

/// Where a followed reference came from, so Backspace returns there.
#[derive(Debug, Clone, Copy)]
pub(super) struct Place {
    pub(super) scope: ViewScope,
    pub(super) mode: Mode,
    pub(super) focus: Focus,
    pub(super) function: usize,
    pub(super) instruction: Cursor,
    pub(super) reference: usize,
}

pub(super) struct Model<'a> {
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
    pub(super) last_find: String,
    pub(super) find_hits: u64,
    pub(super) history: Vec<Place>,
}

pub(super) struct Preferences {
    mode: Mode,
    focus: Focus,
    pool_tab: usize,
    function: Option<String>,
    pc: Option<usize>,
}

impl<'a> Model<'a> {
    pub(super) fn new(view: &'a BytecodeView) -> Self {
        let mut model = Self {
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
            find_hits: 0,
            history: Vec::new(),
        };
        model.update_scope(Some(view.report.entry));
        model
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
        let mut model = Self::new(view);
        model.mode = prefs.mode;
        model.focus = prefs.focus;
        model.pool_tab = prefs.pool_tab;
        let matching_symbol = prefs.function.as_deref().and_then(|symbol| {
            model
                .visible
                .iter()
                .position(|&i| view.report.functions[i].symbol.as_deref() == Some(symbol))
        });
        if let Some(row) = matching_symbol {
            model.functions.row = row;
            if let Some(function) = model.function()
                && let Some(pc) = prefs.pc
            {
                model.instruction.row = function
                    .instructions
                    .iter()
                    .position(|i| i.pc == pc)
                    .unwrap_or_default();
            }
        }
        model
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

    /// Where Enter goes from the selection: the function an instruction
    /// names and the instructions it jumps to, or a global's code.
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

    /// The functions the scope shows, keeping `preferred` (or the entry)
    /// selected when it is among them.
    pub(super) fn update_scope(&mut self, preferred: Option<usize>) {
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

    pub(super) fn function_row(&self, id: usize) -> Option<usize> {
        self.visible
            .iter()
            .position(|&idx| self.report().functions[idx].index == id)
    }
}
