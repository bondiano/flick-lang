use std::time::{Duration, Instant};

use crossterm::event::{
    Event, KeyCode, KeyEvent, KeyModifiers, MouseButton, MouseEvent, MouseEventKind,
};
use ratatui::Terminal;
use ratatui::backend::TestBackend;
use ratatui::buffer::{Buffer, Cell};

use super::{BYTECODE_TAB, Command, Drawn, Model, Motion, Msg, draw, message, update};

fn model() -> Model {
    let session = (1..=40)
        .map(|n| format!("[{n}] let x{n} = {n}"))
        .collect::<Vec<_>>()
        .join("\n");
    Model::new(
        "vm",
        [
            session,
            "x1 : Int".to_owned(),
            "Enter  Open bytecode inspector".to_owned(),
            "No background jobs.".to_owned(),
        ],
    )
}

fn key(code: KeyCode) -> Event {
    Event::Key(KeyEvent::new(code, KeyModifiers::NONE))
}

/// An event, through the same mapping and update the inspector runs.
fn send(model: &mut Model, drawn: &Drawn, event: &Event) -> Option<Command> {
    message(event, drawn).and_then(|msg| update(model, msg))
}

fn frame(terminal: &mut Terminal<TestBackend>, model: &Model, color: bool) -> Drawn {
    let mut drawn = Drawn::default();
    terminal
        .draw(|frame| drawn = draw(frame, model, color))
        .expect("draw the inspector");
    drawn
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

#[test]
fn tabs_cycle_both_ways_and_start_each_at_the_top() {
    let mut model = model();
    let drawn = Drawn::default();
    send(&mut model, &drawn, &key(KeyCode::PageDown));
    assert_eq!(model.scroll.row, 12);
    send(&mut model, &drawn, &key(KeyCode::Tab));
    assert_eq!((model.tab, model.scroll.row), (1, 0));
    send(&mut model, &drawn, &key(KeyCode::BackTab));
    send(&mut model, &drawn, &key(KeyCode::BackTab));
    assert_eq!(model.tab, 3);
}

#[test]
fn enter_opens_bytecode_only_from_its_tab_and_its_summary_follows() {
    let mut model = model();
    let drawn = Drawn::default();
    assert_eq!(send(&mut model, &drawn, &key(KeyCode::Enter)), None);
    update(&mut model, Msg::Show(BYTECODE_TAB));
    assert_eq!(
        send(&mut model, &drawn, &key(KeyCode::Enter)),
        Some(Command::OpenBytecode)
    );
    update(
        &mut model,
        Msg::Bytecode("Release   2 phrase functions".to_owned()),
    );
    let mut terminal = Terminal::new(TestBackend::new(100, 12)).expect("test terminal");
    frame(&mut terminal, &model, false);
    assert!(screen_text(&terminal).contains("Release   2 phrase functions"));
}

#[test]
fn the_mouse_picks_a_tab_and_the_wheel_stops_at_the_end() {
    let mut model = model();
    let mut terminal = Terminal::new(TestBackend::new(100, 12)).expect("test terminal");
    let drawn = frame(&mut terminal, &model, false);
    let text = screen_text(&terminal);
    assert!(text.contains("◆ Inspector"), "{text}");
    assert!(text.contains("vm"), "{text}");
    assert!(text.contains("q return to REPL"), "{text}");
    send(&mut model, &drawn, &click_on(&terminal, "Jobs"));
    assert_eq!(model.tab, 3);

    update(&mut model, Msg::Show(0));
    let drawn = frame(&mut terminal, &model, false);
    let wheel = |kind| {
        Event::Mouse(MouseEvent {
            kind,
            column: 10,
            row: 5,
            modifiers: KeyModifiers::NONE,
        })
    };
    for _ in 0..20 {
        send(&mut model, &drawn, &wheel(MouseEventKind::ScrollDown));
    }
    assert_eq!(model.scroll.row, 39);
    send(&mut model, &drawn, &wheel(MouseEventKind::ScrollUp));
    assert_eq!(model.scroll.row, 36);
}

#[test]
fn transitions_settle_into_the_frame_the_view_draws() {
    let mut model = model();
    let mut terminal = Terminal::new(TestBackend::new(100, 12)).expect("test terminal");
    let still = colored(&mut terminal, &model, None);

    let mut motion = Motion::new(true);
    let start = Instant::now();
    assert_ne!(
        colored(&mut terminal, &model, Some((&mut motion, start))),
        still
    );
    let later = start + Duration::from_secs(1);
    assert_eq!(
        colored(&mut terminal, &model, Some((&mut motion, later))),
        still
    );
    assert!(!motion.running());

    motion.before(&model);
    update(&mut model, Msg::Tab { back: false });
    assert!(motion.running());
    let still = colored(&mut terminal, &model, None);
    colored(&mut terminal, &model, Some((&mut motion, later)));
    let done = later + Duration::from_secs(1);
    assert_eq!(
        colored(&mut terminal, &model, Some((&mut motion, done))),
        still
    );

    let mut plain = Motion::new(false);
    plain.before(&model);
    assert!(!plain.running());
}

/// The colored frame, with this frame of `motion` played over it.
fn colored(
    terminal: &mut Terminal<TestBackend>,
    model: &Model,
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
