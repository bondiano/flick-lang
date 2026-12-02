use crossterm::event::{KeyCode, KeyEvent, KeyModifiers, MouseButton, MouseEvent, MouseEventKind};
use flick_vm::tier1::{
    DisasmFunction, DisasmGlobal, DisasmInstr, DisasmPools, DisasmStats, DisasmView,
};
use ratatui::Terminal;
use ratatui::backend::TestBackend;
use ratatui::buffer::Cell;

use super::mouse::MouseMap;
use super::render;
use super::state::{Explorer, Focus, Mode, Pool};
use super::{Exit, exit_action};
use crate::repl::bytecode::BytecodeView;
use crate::repl::view::{CodeViewOptions, ViewScope};

fn fixture() -> BytecodeView {
    BytecodeView {
        phrase: "helper 2".to_owned(),
        signature: Some("Int".to_owned()),
        options: CodeViewOptions::default(),
        release: false,
        is_task: false,
        report: DisasmView {
            phrase_module: "Repl.View".to_owned(),
            entry: 0,
            root: None,
            stats: DisasmStats {
                phrase_functions: 1,
                session_functions: 1,
                folded_session_lines: 2,
                phrase_instructions: 4,
                total_instructions: 5,
                max_slots: 2,
                ..DisasmStats::default()
            },
            functions: vec![
                function(
                    0,
                    "Repl.View.it",
                    vec![
                        instruction(0, "global", "r0, Pkg.helper", Some(1), Vec::new()),
                        instruction(1, "branch", "r0, -> 0002, else 0003", None, vec![2, 3]),
                        instruction(2, "return", "r0", None, Vec::new()),
                        instruction(3, "return", "r1", None, Vec::new()),
                    ],
                ),
                function(
                    1,
                    "Pkg.helper",
                    vec![instruction(0, "return", "r0", None, Vec::new())],
                ),
            ],
            pools: DisasmPools {
                globals: vec![DisasmGlobal {
                    index: 0,
                    code: 1,
                    module: "Pkg".to_owned(),
                    name: "helper".to_owned(),
                    in_phrase: false,
                }],
                tags: Vec::new(),
                operations: Vec::new(),
                dictionary_fields: Vec::new(),
                loops: Vec::new(),
            },
            text_phrase: "phrase disassembly".to_owned(),
            text_all: "phrase and session disassembly".to_owned(),
        },
    }
}

fn function(id: usize, symbol: &str, instructions: Vec<DisasmInstr>) -> DisasmFunction {
    DisasmFunction {
        index: id,
        ir_code: u32::try_from(id).expect("fixture index fits in u32"),
        in_phrase: id == 0,
        is_entry: id == 0,
        is_root: false,
        symbol: Some(symbol.to_owned()),
        params: vec![0],
        slots: 2,
        native_region: "candidate",
        vm_only_reason: None,
        fused_count: 0,
        jump_targets: vec![2, 3],
        instructions,
    }
}

fn instruction(
    pc: usize,
    opcode: &str,
    operands: &str,
    target_fn: Option<usize>,
    jumps: Vec<usize>,
) -> DisasmInstr {
    DisasmInstr {
        pc,
        opcode: opcode.to_owned(),
        family: "control",
        operands: operands.to_owned(),
        fused: None,
        loop_region: false,
        perceus: None,
        target_fn,
        jumps,
    }
}

#[test]
fn function_reference_reveals_folded_session_and_back_restores_phrase_scope() {
    let view = fixture();
    let mut explorer = Explorer::new(&view);
    assert_eq!(explorer.visible.len(), 1);
    explorer.input(KeyCode::Enter);
    assert_eq!(explorer.scope, ViewScope::All);
    assert_eq!(
        explorer.function().and_then(|f| f.symbol.as_deref()),
        Some("Pkg.helper")
    );
    explorer.input(KeyCode::Backspace);
    assert_eq!(explorer.scope, ViewScope::PhraseOnly);
    assert_eq!(explorer.instruction().map(|ins| ins.pc), Some(0));
    assert!(!explorer.has_history());
}

#[test]
fn alternate_branch_and_global_pool_links_keep_navigation_history() {
    let view = fixture();
    let mut explorer = Explorer::new(&view);
    explorer.input(KeyCode::Down);
    explorer.input(KeyCode::Char(']'));
    explorer.input(KeyCode::Enter);
    assert_eq!(explorer.instruction().map(|ins| ins.pc), Some(3));
    explorer.input(KeyCode::Backspace);
    assert_eq!(explorer.instruction().map(|ins| ins.pc), Some(1));

    explorer.input(KeyCode::Char('p'));
    assert!(matches!(explorer.pool(), Pool::Globals));
    explorer.input(KeyCode::Enter);
    assert_eq!(explorer.function().map(|fun| fun.index), Some(1));
    explorer.input(KeyCode::Backspace);
    assert_eq!(explorer.mode, Mode::Pools);
    assert_eq!(explorer.scope, ViewScope::PhraseOnly);
    explorer.input(KeyCode::Tab);
    assert!(matches!(explorer.pool(), Pool::Tags));
}

#[test]
fn search_scope_and_review_actions_use_the_active_view() {
    let view = fixture();
    let mut explorer = Explorer::new(&view);
    explorer.input(KeyCode::Char('a'));
    explorer.input(KeyCode::Char('/'));
    for ch in "HELPER".chars() {
        explorer.find_input(KeyCode::Char(ch));
    }
    explorer.find_input(KeyCode::Enter);
    assert_eq!(explorer.function().map(|fun| fun.index), Some(1));
    explorer.input(KeyCode::Char('t'));
    assert_eq!(explorer.raw_text(), "phrase and session disassembly");
    assert_eq!(
        exit_action(
            KeyEvent::new(KeyCode::Char('e'), KeyModifiers::NONE),
            explorer.scope
        ),
        Some(Exit::Edit(ViewScope::All))
    );
}

#[test]
fn profile_refresh_restores_focus_and_normalizes_function_indices() {
    let view = fixture();
    let mut explorer = Explorer::new(&view);
    explorer.input(KeyCode::Enter);
    explorer.input(KeyCode::Char('m'));
    let prefs = explorer.preferences();

    let mut updated = fixture();
    updated.options.scope = ViewScope::All;
    updated.release = true;
    updated.report.functions[1].index = 14;
    let explorer = Explorer::with_preferences(&updated, &prefs);
    assert_eq!(explorer.mode, Mode::Metrics);
    assert_eq!(explorer.focus, Focus::Instructions);
    assert_eq!(explorer.function().map(|fun| fun.index), Some(14));
    assert!(!explorer.has_history());
}

#[test]
fn narrow_terminals_keep_the_active_frame_and_controls_visible() {
    let view = fixture();
    let mut explorer = Explorer::new(&view);
    let mut terminal = Terminal::new(TestBackend::new(47, 19)).expect("test terminal");
    let mouse = draw(&mut terminal, &mut explorer);
    let text = screen_text(&terminal);
    assert!(text.contains("Bytecode"));
    assert!(text.contains("global"));
    assert!(text.contains("→ f1"));
    assert!(text.contains("a Show all"));
    assert!(text.contains("Enter → function f1"));
    assert!(text.contains("q Quit"));

    assert!(mouse.input(click_on(&terminal, "Tab functions"), &mut explorer));
    let mouse = draw(&mut terminal, &mut explorer);
    assert!(screen_text(&terminal).contains("Functions"));
    assert!(mouse.input(click_on(&terminal, "entry"), &mut explorer));
    draw(&mut terminal, &mut explorer);
    assert!(screen_text(&terminal).contains("global"));
}

#[test]
fn mouse_expands_selects_and_follows_the_global_operand() {
    let view = fixture();
    let mut explorer = Explorer::new(&view);
    let mut terminal = Terminal::new(TestBackend::new(100, 19)).expect("test terminal");
    let mouse = draw(&mut terminal, &mut explorer);
    assert!(mouse.input(click_on(&terminal, "Show all"), &mut explorer));
    assert_eq!(explorer.scope, ViewScope::All);

    let mouse = draw(&mut terminal, &mut explorer);
    let (column, row) = location(&terminal, "f1    Pkg.helper");
    assert!(mouse.input(click(column, row), &mut explorer));
    assert_eq!(explorer.function().map(|f| f.index), Some(1));
    let mouse = draw(&mut terminal, &mut explorer);
    assert!(mouse.input(click_on(&terminal, "Phrase only"), &mut explorer));
    assert_eq!(explorer.scope, ViewScope::PhraseOnly);

    let mouse = draw(&mut terminal, &mut explorer);
    assert!(mouse.input(click_on(&terminal, "Pkg.helper"), &mut explorer));
    assert_eq!(explorer.function().map(|f| f.index), Some(1));
    explorer.input(KeyCode::Backspace);
    assert_eq!(explorer.scope, ViewScope::PhraseOnly);
    assert_eq!(explorer.instruction().map(|i| i.pc), Some(0));
}

#[test]
fn panned_else_operand_branches_and_back_restores_the_reference() {
    let view = fixture();
    let mut explorer = Explorer::new(&view);
    let mut terminal = Terminal::new(TestBackend::new(47, 19)).expect("test terminal");
    explorer.input(KeyCode::Right);
    let mouse = draw(&mut terminal, &mut explorer);
    assert!(mouse.input(click_on(&terminal, "0003"), &mut explorer));
    assert_eq!(explorer.instruction().map(|i| i.pc), Some(3));
    explorer.input(KeyCode::Backspace);
    assert_eq!(explorer.instruction().map(|i| i.pc), Some(1));
    assert_eq!(explorer.reference, 1);
}

#[test]
fn wheel_scrolls_the_list_without_changing_the_function() {
    let mut view = fixture();
    for id in 2..20 {
        view.report
            .functions
            .push(function(id, "session", Vec::new()));
    }
    view.options.scope = ViewScope::All;
    let mut explorer = Explorer::new(&view);
    let mut terminal = Terminal::new(TestBackend::new(100, 19)).expect("test terminal");
    let mouse = draw(&mut terminal, &mut explorer);
    let mut event = click_on(&terminal, "Functions");
    event.kind = MouseEventKind::ScrollDown;
    assert!(mouse.input(event, &mut explorer));
    let mouse = draw(&mut terminal, &mut explorer);
    assert_eq!(explorer.functions.top, 3);
    assert_eq!(explorer.function().map(|f| f.index), Some(0));
    assert!(mouse.input(click_on(&terminal, "f3    session"), &mut explorer));
    assert_eq!(explorer.function().map(|f| f.index), Some(3));
}

fn draw(terminal: &mut Terminal<TestBackend>, explorer: &mut Explorer<'_>) -> MouseMap {
    let mut mouse = MouseMap::default();
    terminal
        .draw(|frame| mouse = render::draw(frame, explorer, false))
        .expect("draw mouse test frame");
    mouse
}

fn click_on(terminal: &Terminal<TestBackend>, label: &str) -> MouseEvent {
    let (column, row) = location(terminal, label);
    click(column, row)
}

fn click(column: u16, row: u16) -> MouseEvent {
    MouseEvent {
        kind: MouseEventKind::Down(MouseButton::Left),
        column,
        row,
        modifiers: KeyModifiers::NONE,
    }
}

fn location(terminal: &Terminal<TestBackend>, label: &str) -> (u16, u16) {
    let buf = terminal.backend().buffer();
    let width = usize::from(buf.area.width);
    for (row, cells) in buf.content.chunks_exact(width).enumerate() {
        let symbols: String = cells.iter().map(Cell::symbol).collect();
        if let Some(byte) = symbols.find(label) {
            let column = symbols[..byte].chars().count();
            let fits = |n: usize| u16::try_from(n).expect("a test terminal is narrower than u16");
            return (fits(column), fits(row));
        }
    }
    panic!("missing {label} in {}", screen_text(terminal));
}

fn screen_text(terminal: &Terminal<TestBackend>) -> String {
    terminal
        .backend()
        .buffer()
        .content
        .iter()
        .map(Cell::symbol)
        .collect()
}
