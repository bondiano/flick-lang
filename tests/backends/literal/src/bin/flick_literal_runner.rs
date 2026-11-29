//! Standalone stdio session runner binary for the `test/literal` fixture backend.

#[cfg(not(target_arch = "wasm32"))]
use std::process::ExitCode;

#[cfg(target_arch = "wasm32")]
fn main() {}

#[cfg(not(target_arch = "wasm32"))]
fn main() -> ExitCode {
    use std::env;

    use flick_test_backend::session::runner::{RunnerConfig, run_stdio};

    let mut config = RunnerConfig {
        work_dir: env::current_dir().unwrap_or_else(|_| ".".into()),
        ..RunnerConfig::default()
    };
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--mode" => {
                if let Some(m) = args.next() {
                    config.mode = m;
                }
            }
            "--protocol-version" => {
                if let Some(v) = args.next()
                    && let Ok(parsed) = v.parse::<u32>()
                {
                    config.protocol_version = parsed;
                }
            }
            "--ignore-interrupt" => {
                config.ignore_interrupt = true;
            }
            _ => {}
        }
    }
    if let Err(err) = run_stdio(&config) {
        eprintln!("flick-literal-runner error: {err}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
