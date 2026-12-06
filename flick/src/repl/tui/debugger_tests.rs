use std::time::{Duration, Instant};

use crossterm::event::{Event, KeyCode, KeyModifiers, MouseButton, MouseEvent, MouseEventKind};
use flick_vm::debug::{DebugFrame, DebugValue, StopReason};
use flick_vm::session::DebugSnapshot;
use ratatui::Terminal;
use ratatui::backend::TestBackend;
use ratatui::buffer::{Buffer, Cell};

use super::{
    Command, DebugAction, DebugState, Debugger, Drawn, Motion, Msg, Outcome, Pane, draw, message,
    update,
};
use crate::repl::engine::EngineResponse;

fn frame(function: &str, next_pc: usize, locals: Vec<DebugValue>) -> DebugFrame {
    DebugFrame {
        function: function.to_owned(),
        next_pc,
        span: None,
        helper: false,
        locals,
        handlers: Vec::new(),
        result: None,
    }
}

fn snapshot(next_pc: usize) -> DebugSnapshot {
    DebugSnapshot {
        fiber: 1,
        frames: vec![
            frame(
                "Repl.P1.fact",
                next_pc,
                vec![DebugValue {
                    name: "n".to_owned(),
                    ty: Some("Int".to_owned()),
                    value: "3".to_owned(),
                }],
            ),
            frame("Repl.View.it", 2, Vec::new()),
        ],
        total_frames: 2,
        instructions: vec![
            (0, "lit r1, 1".to_owned()),
            (1, "lt_int r2, r0, r1".to_owned()),
            (
                2,
                "branch r2 -> 0003, else 0004 ; [fused: cmp-branch]".to_owned(),
            ),
            (3, "return r1".to_owned()),
        ],
        registers: vec![(0, "3".to_owned())],
        stop: Some(StopReason::Breakpoint(1)),
        ..DebugSnapshot::default()
    }
}

fn paused(snapshot: DebugSnapshot) -> Msg {
    Msg::Reply(Box::new(Ok(DebugState::Paused(snapshot))))
}

#[test]
fn a_step_asks_the_vm_and_its_reply_moves_the_next_instruction() {
    let mut model = Debugger::paused("fact 3", snapshot(0));
    assert_eq!(model.current_row(), Some(0));
    let asked = update(&mut model, Msg::Step);
    assert!(matches!(
        asked,
        Some(Command::Debug(DebugAction::Advance(1)))
    ));
    update(&mut model, paused(snapshot(2)));
    assert_eq!(model.current_row(), Some(2));
    assert_eq!(model.stop().as_deref(), Some("breakpoint 1"));
}

#[test]
fn a_run_advances_on_each_beat_until_the_result_takes_the_output() {
    let mut model = Debugger::paused("fact 3", snapshot(0));
    assert!(update(&mut model, Msg::Tick).is_none());
    update(&mut model, Msg::Toggle);
    assert!(model.running);
    assert!(matches!(
        update(&mut model, Msg::Tick),
        Some(Command::Debug(DebugAction::Advance(512)))
    ));
    let finished = EngineResponse::Output {
        stdout: String::new(),
        result: Some("6 : Int".to_owned()),
    };
    update(
        &mut model,
        Msg::Reply(Box::new(Ok(DebugState::Finished(finished)))),
    );
    assert!(!model.running);
    assert_eq!(model.focus, Pane::Output);
    assert!(matches!(model.outcome, Some((_, Outcome::Finished))));
    assert_eq!(model.output(), "6 : Int");
    assert!(
        update(&mut model, Msg::Step).is_none(),
        "a finished evaluation does not step"
    );
}

#[test]
fn the_stack_selects_another_frame_through_the_vm() {
    let mut model = Debugger::paused("fact 3", snapshot(0));
    update(&mut model, Msg::Cycle { back: false });
    assert_eq!(model.focus, Pane::Stack);
    assert!(update(&mut model, Msg::Move(KeyCode::Up)).is_none());
    assert!(matches!(
        update(&mut model, Msg::Move(KeyCode::Down)),
        Some(Command::Debug(DebugAction::Inspect(1)))
    ));
    update(&mut model, Msg::Cycle { back: true });
    update(&mut model, Msg::Cycle { back: true });
    assert_eq!(model.focus, Pane::Output);
}

#[test]
fn the_frame_shows_where_it_stopped_its_values_and_panes_to_click() {
    let mut model = Debugger::paused("fact 3", snapshot(1));
    let mut terminal = Terminal::new(TestBackend::new(120, 24)).expect("test terminal");
    let drawn = frames(&mut terminal, &model, false);
    let text = screen_text(&terminal);
    for expected in [
        "◆ Debugger",
        "Paused · tier 1 · fiber 1",
        "fact 3",
        "· breakpoint 1",
        "▶ 0001  lt_int r2, r0, r1",
        "n = 3 : Int",
        "r0    3",
        "s/Space step",
    ] {
        assert!(text.contains(expected), "missing {expected} in\n{text}");
    }
    assert!(matches!(
        message(&click_on(&terminal, "Registers"), &drawn),
        Some(Msg::Focus(Pane::Registers))
    ));

    update(&mut model, Msg::Focus(Pane::Stack));
    let mut narrow = Terminal::new(TestBackend::new(60, 20)).expect("test terminal");
    frames(&mut narrow, &model, false);
    let text = screen_text(&narrow);
    assert!(text.contains("Repl.View.it"), "{text}");
    assert!(!text.contains("lt_int"), "{text}");
}

#[test]
fn a_step_sweeps_its_instruction_then_settles_into_the_frame() {
    let mut model = Debugger::paused("fact 3", snapshot(0));
    let mut terminal = Terminal::new(TestBackend::new(120, 24)).expect("test terminal");
    let mut motion = Motion::new(true);
    let start = Instant::now();
    colored(&mut terminal, &model, Some((&mut motion, start)));
    let later = start + Duration::from_secs(1);
    colored(&mut terminal, &model, Some((&mut motion, later)));
    assert!(!motion.running());

    motion.before(&model);
    update(&mut model, paused(snapshot(1)));
    let still = colored(&mut terminal, &model, None);
    let swept = colored(&mut terminal, &model, Some((&mut motion, later)));
    assert_ne!(swept, still, "the step sweeps the row it stopped at");
    let done = later + Duration::from_secs(1);
    assert_eq!(
        colored(&mut terminal, &model, Some((&mut motion, done))),
        still
    );

    let mut plain = Motion::new(false);
    plain.before(&model);
    assert!(!plain.running());
}

fn frames(terminal: &mut Terminal<TestBackend>, model: &Debugger, color: bool) -> Drawn {
    let mut drawn = Drawn::default();
    terminal
        .draw(|frame| drawn = draw(frame, model, color))
        .expect("draw the debugger");
    drawn
}

fn colored(
    terminal: &mut Terminal<TestBackend>,
    model: &Debugger,
    motion: Option<(&mut Motion, Instant)>,
) -> Buffer {
    terminal
        .draw(|frame| {
            let drawn = draw(frame, model, true);
            if let Some((motion, now)) = motion {
                motion.render(frame, model, &drawn, now);
            }
        })
        .expect("draw a colored frame");
    terminal.backend().buffer().clone()
}

fn screen_text(terminal: &Terminal<TestBackend>) -> String {
    let buffer = terminal.backend().buffer();
    let width = usize::from(buffer.area.width);
    buffer
        .content
        .chunks(width)
        .map(|row| row.iter().map(Cell::symbol).collect::<String>())
        .collect::<Vec<_>>()
        .join("\n")
}

fn click_on(terminal: &Terminal<TestBackend>, label: &str) -> Event {
    let text = screen_text(terminal);
    let (row, line) = (text.lines().enumerate())
        .find(|(_, line)| line.contains(label))
        .unwrap_or_else(|| panic!("missing {label} in\n{text}"));
    let column = line[..line.find(label).expect("label")].chars().count();
    Event::Mouse(MouseEvent {
        kind: MouseEventKind::Down(MouseButton::Left),
        column: u16::try_from(column).expect("column"),
        row: u16::try_from(row).expect("row"),
        modifiers: KeyModifiers::NONE,
    })
}
