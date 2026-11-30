use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;
use std::{env, process};

use super::{
    EditModeKind, RedefMode, ReplConfig, ReplayEffectsPolicy, SessionSettings, SetOutcome,
    apply_set, apply_set_session, format_duration, load, parse_timeout, save,
};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_path(name: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    env::temp_dir()
        .join(format!("flick-repl-cfg-{}-{id}", process::id()))
        .join(name)
}

#[test]
fn default_edit_mode_is_emacs() {
    let path = temp_path("missing.json");
    let (cfg, warn) = load(&path);
    assert!(warn.is_none());
    assert_eq!(cfg.edit_mode, EditModeKind::Emacs);
}

#[test]
fn set_editmode_vi_persists_across_reloads() {
    let path = temp_path("repl.json");
    let mut cfg = ReplConfig::default();

    let outcome = apply_set("editmode vi", &mut cfg, Some(&path));
    assert_eq!(
        outcome,
        SetOutcome::Ok {
            message: "editmode = vi".to_owned(),
            changed_mode: Some(EditModeKind::Vi),
        }
    );

    let (reloaded, warn) = load(&path);
    assert!(warn.is_none(), "unexpected warning: {warn:?}");
    assert_eq!(reloaded.edit_mode, EditModeKind::Vi);

    let back = apply_set("editmode emacs", &mut cfg, Some(&path));
    assert_eq!(
        back,
        SetOutcome::Ok {
            message: "editmode = emacs".to_owned(),
            changed_mode: Some(EditModeKind::Emacs),
        }
    );
    let (reloaded_again, warn) = load(&path);
    assert!(warn.is_none());
    assert_eq!(reloaded_again.edit_mode, EditModeKind::Emacs);

    let _ = fs::remove_dir_all(path.parent().expect("parent dir"));
}

#[test]
fn invalid_editmode_leaves_config_unchanged() {
    let path = temp_path("invalid.json");
    let mut cfg = ReplConfig::default();
    let outcome = apply_set("editmode nano", &mut cfg, Some(&path));
    assert!(matches!(outcome, SetOutcome::Error(msg) if msg.contains("emacs")));
    assert_eq!(cfg.edit_mode, EditModeKind::Emacs);
    assert!(!path.exists());
}

#[test]
fn corrupt_config_falls_back_to_default_with_warning() {
    let path = temp_path("corrupt.json");
    save(&path, &ReplConfig::default()).expect("seed file");
    fs::write(&path, "{not valid json").expect("corrupt file");
    let (cfg, warn) = load(&path);
    assert_eq!(cfg.edit_mode, EditModeKind::Emacs);
    assert!(
        warn.as_deref().is_some_and(|w| w.contains("invalid")),
        "expected warning for corrupt config, got {warn:?}"
    );
    let _ = fs::remove_dir_all(path.parent().expect("parent dir"));
}

#[test]
fn parse_timeout_accepts_ms_s_m_and_off() {
    assert_eq!(parse_timeout("500ms"), Ok(Some(Duration::from_millis(500))));
    assert_eq!(parse_timeout("10s"), Ok(Some(Duration::from_secs(10))));
    assert_eq!(parse_timeout("2m"), Ok(Some(Duration::from_secs(120))));
    assert_eq!(parse_timeout("off"), Ok(None));
    assert_eq!(parse_timeout("0"), Ok(None));
    assert!(parse_timeout("abc").is_err());
    assert_eq!(format_duration(Duration::from_secs(60)), "1m");
    assert_eq!(format_duration(Duration::from_secs(10)), "10s");
    assert_eq!(format_duration(Duration::from_millis(250)), "250ms");
}

#[test]
fn set_session_updates_print_depth_width_timeout_and_redef_mode() {
    let mut settings = SessionSettings::new(ReplConfig::default(), None);
    assert_eq!(settings.redef_mode, RedefMode::Shadow);
    assert_eq!(
        apply_set_session("print-depth 3", &mut settings, None),
        SetOutcome::Ok {
            message: "print-depth = 3".to_owned(),
            changed_mode: None,
        }
    );
    assert_eq!(settings.print_depth, 3);
    assert_eq!(
        apply_set_session("print-width 50", &mut settings, None),
        SetOutcome::Ok {
            message: "print-width = 50".to_owned(),
            changed_mode: None,
        }
    );
    assert_eq!(settings.print_width, Some(50));
    assert_eq!(
        apply_set_session("timeout 10s", &mut settings, None),
        SetOutcome::Ok {
            message: "timeout = 10s".to_owned(),
            changed_mode: None,
        }
    );
    assert_eq!(settings.timeout, Some(Duration::from_secs(10)));
    assert_eq!(
        apply_set_session("timeout off", &mut settings, None),
        SetOutcome::Ok {
            message: "timeout = off".to_owned(),
            changed_mode: None,
        }
    );
    assert_eq!(settings.timeout, None);
    assert_eq!(
        apply_set_session("replay-effects refuse", &mut settings, None),
        SetOutcome::Ok {
            message: "replay-effects = refuse".to_owned(),
            changed_mode: None,
        }
    );
    assert_eq!(settings.replay_effects, ReplayEffectsPolicy::Refuse);
    assert_eq!(
        apply_set_session("replay-effects warn", &mut settings, None),
        SetOutcome::Ok {
            message: "replay-effects = warn".to_owned(),
            changed_mode: None,
        }
    );
    assert_eq!(settings.replay_effects, ReplayEffectsPolicy::Warn);
    assert!(matches!(
        apply_set_session("replay-effects ignore", &mut settings, None),
        SetOutcome::Error(msg) if msg.contains("warn") && msg.contains("refuse")
    ));

    // `:set redef-mode` and `:set redef` aliases.
    assert_eq!(
        apply_set_session("redef-mode hotswap", &mut settings, None),
        SetOutcome::Ok {
            message: "redef-mode = hotswap".to_owned(),
            changed_mode: None,
        }
    );
    assert_eq!(settings.redef_mode, RedefMode::Hotswap);
    assert_eq!(
        apply_set_session("redef off", &mut settings, None),
        SetOutcome::Ok {
            message: "redef-mode = shadow".to_owned(),
            changed_mode: None,
        }
    );
    assert_eq!(settings.redef_mode, RedefMode::Shadow);
    assert_eq!(
        apply_set_session("redef on", &mut settings, None),
        SetOutcome::Ok {
            message: "redef-mode = hotswap".to_owned(),
            changed_mode: None,
        }
    );
    assert_eq!(settings.redef_mode, RedefMode::Hotswap);
    assert!(matches!(
        apply_set_session("redef-mode maybe", &mut settings, None),
        SetOutcome::Error(msg) if msg.contains("shadow") && msg.contains("hotswap")
    ));
}
