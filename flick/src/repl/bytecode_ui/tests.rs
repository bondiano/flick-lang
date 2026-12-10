use std::time::{Duration, Instant};

use crossterm::event::{KeyCode, KeyEvent, KeyModifiers, MouseButton, MouseEvent, MouseEventKind};
use flick_vm::engine::{
    DisasmFunction, DisasmGlobal, DisasmInstr, DisasmPools, DisasmStats, DisasmView,
};
use ratatui::Terminal;
use ratatui::backend::TestBackend;
use ratatui::buffer::{Buffer, Cell};

use super::Exit;
use super::input::key_message;
use super::model::{Focus, Mode, Model, Pool};
use super::motion::Motion;
use super::mouse::MouseMap;
use super::update::{Command, Msg, update};
use super::view;
use crate::repl::bytecode::BytecodeView;
use crate::repl::view::{CodeViewOptions, ViewProfile, ViewScope};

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
        family: "ctrl",
        operands: operands.to_owned(),
        fused: None,
        loop_region: false,
        perceus: None,
        target_fn,
        jumps,
    }
}

/// A key press, through the same mapping and update the inspector runs.
fn press(model: &mut Model<'_>, key: KeyCode) -> Option<Command> {
    let msg = key_message(KeyEvent::new(key, KeyModifiers::NONE), model);
    update(model, msg)
}

/// A mouse event on the regions of the last frame; whether it meant anything.
fn point(model: &mut Model<'_>, mouse: &MouseMap, event: MouseEvent) -> bool {
    mouse.message(event).map(|msg| update(model, msg)).is_some()
}

#[test]
fn function_reference_reveals_folded_session_and_back_restores_phrase_scope() {
    let view = fixture();
    let mut model = Model::new(&view);
    assert_eq!(model.visible.len(), 1);
    press(&mut model, KeyCode::Enter);
    assert_eq!(model.scope, ViewScope::All);
    assert_eq!(
        model.function().and_then(|f| f.symbol.as_deref()),
        Some("Pkg.helper")
    );
    press(&mut model, KeyCode::Backspace);
    assert_eq!(model.scope, ViewScope::PhraseOnly);
    assert_eq!(model.instruction().map(|ins| ins.pc), Some(0));
    assert!(!model.has_history());
}

#[test]
fn alternate_branch_and_global_pool_links_keep_navigation_history() {
    let view = fixture();
    let mut model = Model::new(&view);
    press(&mut model, KeyCode::Down);
    press(&mut model, KeyCode::Char(']'));
    press(&mut model, KeyCode::Enter);
    assert_eq!(model.instruction().map(|ins| ins.pc), Some(3));
    press(&mut model, KeyCode::Backspace);
    assert_eq!(model.instruction().map(|ins| ins.pc), Some(1));

    press(&mut model, KeyCode::Char('p'));
    assert!(matches!(model.pool(), Pool::Globals));
    press(&mut model, KeyCode::Enter);
    assert_eq!(model.function().map(|fun| fun.index), Some(1));
    press(&mut model, KeyCode::Backspace);
    assert_eq!(model.mode, Mode::Pools);
    assert_eq!(model.scope, ViewScope::PhraseOnly);
    press(&mut model, KeyCode::Tab);
    assert!(matches!(model.pool(), Pool::Tags));
}

#[test]
fn search_scope_and_review_actions_use_the_active_view() {
    let view = fixture();
    let mut model = Model::new(&view);
    press(&mut model, KeyCode::Char('a'));
    press(&mut model, KeyCode::Char('/'));
    // the find prompt takes letters that are commands elsewhere
    for ch in "HELPER".chars() {
        press(&mut model, KeyCode::Char(ch));
    }
    assert_eq!(model.find.as_deref(), Some("HELPER"));
    press(&mut model, KeyCode::Enter);
    assert_eq!(model.function().map(|fun| fun.index), Some(1));
    press(&mut model, KeyCode::Char('t'));
    assert_eq!(model.raw_text(), "phrase and session disassembly");
    assert_eq!(
        press(&mut model, KeyCode::Char('e')),
        Some(Command::Exit(Exit::Edit(ViewScope::All)))
    );
    assert_eq!(
        press(&mut model, KeyCode::Char('r')),
        Some(Command::Recompile(ViewProfile::Release))
    );
    assert_eq!(
        press(&mut model, KeyCode::Esc),
        Some(Command::Exit(Exit::Closed))
    );
}

#[test]
fn keys_name_messages_and_control_chords_leave_the_find_prompt() {
    let view = fixture();
    let mut model = Model::new(&view);
    let key = |code| KeyEvent::new(code, KeyModifiers::NONE);
    for (code, msg) in [
        (KeyCode::Char('q'), Msg::Quit),
        (KeyCode::Char('a'), Msg::ToggleScope),
        (KeyCode::Char('m'), Msg::ToggleMode(Mode::Metrics)),
        (KeyCode::BackTab, Msg::Tab { back: true }),
        (KeyCode::Char('['), Msg::CycleReference { back: true }),
        (KeyCode::PageDown, Msg::Move(KeyCode::PageDown)),
    ] {
        assert_eq!(key_message(key(code), &model), msg);
    }
    update(&mut model, Msg::StartFind);
    assert_eq!(
        key_message(key(KeyCode::Char('q')), &model),
        Msg::FindKey(KeyCode::Char('q'))
    );
    let interrupt = KeyEvent::new(KeyCode::Char('c'), KeyModifiers::CONTROL);
    assert_eq!(key_message(interrupt, &model), Msg::Quit);
}

#[test]
fn profile_refresh_restores_focus_and_normalizes_function_indices() {
    let view = fixture();
    let mut model = Model::new(&view);
    press(&mut model, KeyCode::Enter);
    press(&mut model, KeyCode::Char('m'));
    let prefs = model.preferences();

    let mut updated = fixture();
    updated.options.scope = ViewScope::All;
    updated.release = true;
    updated.report.functions[1].index = 14;
    let model = Model::with_preferences(&updated, &prefs);
    assert_eq!(model.mode, Mode::Metrics);
    assert_eq!(model.focus, Focus::Instructions);
    assert_eq!(model.function().map(|fun| fun.index), Some(14));
    assert!(!model.has_history());
}

#[test]
fn narrow_terminals_keep_the_active_frame_and_controls_visible() {
    let view = fixture();
    let mut model = Model::new(&view);
    let mut terminal = Terminal::new(TestBackend::new(47, 19)).expect("test terminal");
    let mouse = draw(&mut terminal, &mut model);
    let text = screen_text(&terminal);
    assert!(text.contains("Bytecode"));
    assert!(text.contains("global"));
    assert!(text.contains("→ f1"));
    assert!(text.contains("a Show all"));
    assert!(text.contains("Enter → function f1"));
    assert!(text.contains("q Quit"));

    assert!(point(
        &mut model,
        &mouse,
        click_on(&terminal, "Tab functions")
    ));
    let mouse = draw(&mut terminal, &mut model);
    assert!(screen_text(&terminal).contains("Functions"));
    assert!(point(&mut model, &mouse, click_on(&terminal, "entry")));
    draw(&mut terminal, &mut model);
    assert!(screen_text(&terminal).contains("global"));
}

#[test]
fn mouse_expands_selects_and_follows_the_global_operand() {
    let view = fixture();
    let mut model = Model::new(&view);
    let mut terminal = Terminal::new(TestBackend::new(100, 19)).expect("test terminal");
    let mouse = draw(&mut terminal, &mut model);
    assert!(point(&mut model, &mouse, click_on(&terminal, "Show all")));
    assert_eq!(model.scope, ViewScope::All);

    let mouse = draw(&mut terminal, &mut model);
    let (column, row) = location(&terminal, "f1    Pkg.helper");
    assert!(point(&mut model, &mouse, click(column, row)));
    assert_eq!(model.function().map(|f| f.index), Some(1));
    let mouse = draw(&mut terminal, &mut model);
    assert!(point(
        &mut model,
        &mouse,
        click_on(&terminal, "Phrase only")
    ));
    assert_eq!(model.scope, ViewScope::PhraseOnly);

    let mouse = draw(&mut terminal, &mut model);
    assert!(point(&mut model, &mouse, click_on(&terminal, "Pkg.helper")));
    assert_eq!(model.function().map(|f| f.index), Some(1));
    press(&mut model, KeyCode::Backspace);
    assert_eq!(model.scope, ViewScope::PhraseOnly);
    assert_eq!(model.instruction().map(|i| i.pc), Some(0));
}

#[test]
fn mode_tabs_in_the_header_switch_the_view() {
    let view = fixture();
    let mut model = Model::new(&view);
    let mut terminal = Terminal::new(TestBackend::new(100, 19)).expect("test terminal");
    let mouse = draw(&mut terminal, &mut model);
    assert!(point(&mut model, &mouse, click_on(&terminal, "Metrics")));
    assert_eq!(model.mode, Mode::Metrics);
    draw(&mut terminal, &mut model);
    assert!(screen_text(&terminal).contains("Peephole fusion"));
}

#[test]
fn panned_else_operand_branches_and_back_restores_the_reference() {
    let view = fixture();
    let mut model = Model::new(&view);
    let mut terminal = Terminal::new(TestBackend::new(47, 19)).expect("test terminal");
    press(&mut model, KeyCode::Right);
    let mouse = draw(&mut terminal, &mut model);
    assert!(point(&mut model, &mouse, click_on(&terminal, "0003")));
    assert_eq!(model.instruction().map(|i| i.pc), Some(3));
    press(&mut model, KeyCode::Backspace);
    assert_eq!(model.instruction().map(|i| i.pc), Some(1));
    assert_eq!(model.reference, 1);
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
    let mut model = Model::new(&view);
    let mut terminal = Terminal::new(TestBackend::new(100, 19)).expect("test terminal");
    let mouse = draw(&mut terminal, &mut model);
    let mut event = click_on(&terminal, "Functions");
    event.kind = MouseEventKind::ScrollDown;
    assert!(point(&mut model, &mouse, event));
    let mouse = draw(&mut terminal, &mut model);
    assert_eq!(model.functions.top, 3);
    assert_eq!(model.function().map(|f| f.index), Some(0));
    assert!(point(
        &mut model,
        &mouse,
        click_on(&terminal, "f3    session")
    ));
    assert_eq!(model.function().map(|f| f.index), Some(3));
}

#[test]
fn wide_terminals_detail_the_selected_instruction_and_its_targets() {
    let view = fixture();
    let mut model = Model::new(&view);
    press(&mut model, KeyCode::Down);
    let mut terminal = Terminal::new(TestBackend::new(130, 22)).expect("test terminal");
    draw(&mut terminal, &mut model);
    let text = screen_text(&terminal);
    assert!(text.contains("0001 branch"), "{text}");
    assert!(text.contains("Branches, matches, loops"), "{text}");
    assert!(text.contains("→ 0002  instruction"), "{text}");
    assert!(text.contains("→ 0003  instruction"), "{text}");

    let mut terminal = Terminal::new(TestBackend::new(100, 22)).expect("test terminal");
    draw(&mut terminal, &mut model);
    assert!(!screen_text(&terminal).contains("Branches, matches, loops"));
}

#[test]
fn transitions_settle_into_the_frame_the_view_draws() {
    let view = fixture();
    let mut model = Model::new(&view);
    let mut terminal = Terminal::new(TestBackend::new(130, 22)).expect("test terminal");
    let still = frame(&mut terminal, &mut model, None);

    let mut motion = Motion::new(true);
    let start = Instant::now();
    let opening = frame(&mut terminal, &mut model, Some((&mut motion, start)));
    assert_ne!(opening, still, "the inspector opens with a transition");
    let later = start + Duration::from_secs(1);
    let settled = frame(&mut terminal, &mut model, Some((&mut motion, later)));
    assert!(!motion.running());
    assert_eq!(settled, still);

    // following a reference sweeps the row it lands on, then settles too
    motion.before(&model);
    press(&mut model, KeyCode::Down);
    press(&mut model, KeyCode::Enter);
    assert!(motion.running());
    let landed = later + Duration::from_millis(1);
    frame(&mut terminal, &mut model, Some((&mut motion, landed)));
    let still = frame(&mut terminal, &mut model, None);
    let done = landed + Duration::from_secs(1);
    let settled = frame(&mut terminal, &mut model, Some((&mut motion, done)));
    assert!(!motion.running());
    assert_eq!(settled, still);
}

#[test]
fn without_color_nothing_moves() {
    let view = fixture();
    let mut model = Model::new(&view);
    let mut motion = Motion::new(false);
    assert!(!motion.running());
    motion.before(&model);
    press(&mut model, KeyCode::Char('m'));
    assert!(!motion.running());
}

fn draw(terminal: &mut Terminal<TestBackend>, model: &mut Model<'_>) -> MouseMap {
    let mut mouse = MouseMap::default();
    terminal
        .draw(|frame| mouse = view::draw(frame, model, false).mouse)
        .expect("draw mouse test frame");
    mouse
}

/// The colored frame, with this frame of `motion` played over it.
fn frame(
    terminal: &mut Terminal<TestBackend>,
    model: &mut Model<'_>,
    motion: Option<(&mut Motion, Instant)>,
) -> Buffer {
    terminal
        .draw(|frame| {
            let drawn = view::draw(frame, model, true);
            if let Some((motion, now)) = motion {
                motion.render(frame, model, &drawn.areas, now);
            }
        })
        .expect("draw a colored frame");
    terminal.backend().buffer().clone()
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
