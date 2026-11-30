//! TypeScript projection of compiler-owned record overlay constraints.

use super::project;

#[test]
fn a_record_overlay_projects_its_result_from_the_inputs() {
    let out = project(
        "module App.Shapes exposing (merge)\nmerge : Record.Overlay a b out => a -> b -> out\nlet merge a b = { ...a; ...b }\n",
    );
    assert!(out.contains("Omit<A, keyof B> & B"), "{out}");
    assert!(out.contains("Readonly<Omit<"), "{out}");
    assert!(out.contains("A extends object"), "{out}");
    assert!(out.contains("B extends object"), "{out}");
    assert!(!out.contains("dictionary"), "{out}");
    assert!(!out.contains("<Out"), "{out}");
}
