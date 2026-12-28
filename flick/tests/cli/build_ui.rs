use std::fs;

use crate::common::{APP, flick_in, project};

#[test]
fn build_rejects_the_removed_renderer_override_and_uses_portable_ui() {
    let manifest = format!("{APP}\n[target.js]\nruntime = \"rt\"\n");
    let obsolete = format!("{manifest}ui = \"./renderer.mjs\"\n");
    let main = "module App.Main exposing (main)\n\nimport Ui\n\nmain : Unit -> Unit\nlet main () =\n  let _ = Ui.text \"hi\"\n  ()\n";
    let dir = project(
        "build_ui",
        &[("flick.toml", &obsolete), ("src/App/Main.fl", main)],
    );
    let rejected = flick_in(&dir, &["build"]);
    let error = String::from_utf8_lossy(&rejected.stderr);
    assert_eq!(rejected.status.code(), Some(2), "{error}");
    assert!(error.contains("FLICK-P058"), "{error}");
    assert!(
        error.contains("unknown option `ui` in `[target.js]`"),
        "{error}"
    );
    assert!(!dir.join("dist/Ui.js").exists());

    fs::write(dir.join("flick.toml"), manifest).expect("remove renderer override");
    let built = flick_in(&dir, &["build"]);
    assert!(built.status.success(), "{built:?}");
    let ui = fs::read_to_string(dir.join("dist/Ui.js")).expect("Ui.js");
    assert!(!ui.contains("renderer.mjs"), "{ui}");
    assert!(!ui.contains("@flick-lang/effect-ts/ui"), "{ui}");
    assert!(!ui.contains("react"), "{ui}");
}
