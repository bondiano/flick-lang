use std::time::{Duration, Instant};

use crossterm::event::{Event, KeyCode, KeyModifiers, MouseButton, MouseEvent, MouseEventKind};
use flick_core::ir::memory::Name;
use flick_vm::debug::{DebugFrame, DebugValue, Decision, InputKind, MachineStep, StopReason};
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
fn a_stop_at_a_machine_tells_before_and_after_a_step_apart() {
    let refused = Decision::Refused {
        reason: "Unhandled".to_owned(),
    };
    for (decision, text) in [
        (None, "breakpoint 1 before a step"),
        (Some(refused), "breakpoint 1 after a step"),
    ] {
        let mut at = snapshot(0);
        at.stop = Some(StopReason::Machine {
            breakpoint: 1,
            step: Box::new(MachineStep {
                machine: Name::new("Main", "State$machine"),
                kind: InputKind::Event,
                input: "Push".to_owned(),
                state: None,
                decision,
                block: None,
                rule: None,
            }),
        });
        let model = Debugger::paused("step initial Push", at);
        assert_eq!(model.stop().as_deref(), Some(text));
    }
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
        "Paused · Engine · fiber 1",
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
fn opening_does_not_animate_and_stepping_sweeps_instruction_and_changed_registers() {
    let mut model = Debugger::paused("fact 3", snapshot(0));
    let mut terminal = Terminal::new(TestBackend::new(120, 24)).expect("test terminal");
    let mut motion = Motion::new(true);
    let start = Instant::now();
    let still = colored(&mut terminal, &model, None);
    let opening = colored(&mut terminal, &model, Some((&mut motion, start)));
    assert_eq!(opening, still, "opening the debugger has no coalesce");
    assert!(!motion.running());

    // step mutates r0 while leaving local `n` unchanged
    motion.before(&model);
    let mut next = snapshot(1);
    next.registers = vec![(0, "2".to_owned()), (1, "1".to_owned())];
    next.stop = Some(StopReason::Step);
    update(&mut model, paused(next));
    let still = colored(&mut terminal, &model, None);
    let animated = colored(&mut terminal, &model, Some((&mut motion, start)));
    assert_ne!(
        animated, still,
        "the step sweeps the row and highlights mutated registers"
    );
    let text = screen_text(&terminal);
    assert!(
        text.contains("◆ r0"),
        "changed register gets amber gutter marker:\n{text}"
    );
    assert!(
        text.contains("◆ r1"),
        "new register gets amber gutter marker:\n{text}"
    );
    assert!(
        !text.contains("◆ n = 3"),
        "unchanged local is not marked:\n{text}"
    );

    let done = start + Duration::from_secs(1);
    assert_eq!(
        colored(&mut terminal, &model, Some((&mut motion, done))),
        still
    );
    assert!(!motion.running());

    let mut plain = Motion::new(false);
    plain.before(&model);
    assert!(!plain.running());
}

#[test]
fn running_pulses_stop_flashes_and_completion_flashes_border_without_hiding_output() {
    let mut model = Debugger::paused("fact 3", snapshot(0));
    let mut terminal = Terminal::new(TestBackend::new(120, 24)).expect("test terminal");
    let mut motion = Motion::new(true);
    let start = Instant::now();
    colored(&mut terminal, &model, Some((&mut motion, start)));

    // running pulses the status badge continuously until paused
    motion.before(&model);
    update(&mut model, Msg::Toggle);
    assert!(model.running);
    let still_running = colored(&mut terminal, &model, None);
    colored(&mut terminal, &model, Some((&mut motion, start)));
    assert!(motion.running());
    let mid = start + Duration::from_millis(350);
    let pulsed = colored(&mut terminal, &model, Some((&mut motion, mid)));
    assert_ne!(pulsed, still_running, "Running status badge pulses");

    // pausing cancels the continuous pulse and a new notable stop flashes
    motion.before(&model);
    update(&mut model, Msg::Toggle);
    let mut hit = snapshot(2);
    hit.stop = Some(StopReason::Breakpoint(2));
    update(&mut model, paused(hit));
    let still_hit = colored(&mut terminal, &model, None);
    let flashed_stop = colored(&mut terminal, &model, Some((&mut motion, mid)));
    assert_ne!(flashed_stop, still_hit, "breakpoint stop flashes");
    let settled_at = mid + Duration::from_secs(1);
    assert_eq!(
        colored(&mut terminal, &model, Some((&mut motion, settled_at))),
        still_hit
    );
    assert!(!motion.running(), "pulse cancelled cleanly when paused");

    // finishing keeps the output text immediately readable while flashing border/status
    motion.before(&model);
    let finished = EngineResponse::Output {
        stdout: String::new(),
        result: Some("6 : Int".to_owned()),
    };
    update(
        &mut model,
        Msg::Reply(Box::new(Ok(DebugState::Finished(finished)))),
    );
    let still_done = colored(&mut terminal, &model, None);
    let on_finish = colored(&mut terminal, &model, Some((&mut motion, settled_at)));
    assert_ne!(
        on_finish, still_done,
        "completion flashes output border and status"
    );
    assert!(
        screen_text(&terminal).contains("6 : Int"),
        "output text is readable immediately on frame 0"
    );
    let after_finish = settled_at + Duration::from_secs(1);
    assert_eq!(
        colored(&mut terminal, &model, Some((&mut motion, after_finish))),
        still_done
    );
    assert!(!motion.running());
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
