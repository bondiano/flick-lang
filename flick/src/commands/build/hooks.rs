//! What plugins do with a build besides blocks, a plugin after another in
//! the order of the dependencies: `ir` gets the IR of the project's modules
//! before the build optimizes it and gives what it compiles instead; `emit`
//! gets the files `flick build` writes and gives what it writes instead.

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::plugin::Failure;
use flick_core::project::{self, Project};
use flick_core::source::SourceMap;

use super::Emission;
use crate::artifact::Artifact;
use crate::plugins;
use crate::sources::FsHost;

mod frozen;
mod ir;

pub(crate) use ir::{freeze, ir};

/// The files of the build as each plugin whose package says `hooks =
/// ["emit"]` writes them instead; an emitted artifact it changes while the
/// `.map` companion it was given stays the same or is gone is `FLICK-P046`,
/// and the files stay as they were.
pub(super) fn emit(project: &Project, emitted: &mut Emission) {
    let hooked =
        project::hooked_plugins(&FsHost::new(), &mut SourceMap::default(), project, "emit");
    let error = |code, message: String| Diagnostic::new(code, Severity::Error, message);
    for (package, component) in hooked {
        let plugin = match plugins::plugin(&package, component.as_deref()) {
            Ok(plugin) => plugin,
            Err(why) => {
                let message = format!("the plugin of package `{package}` cannot be loaded: {why}");
                emitted.diagnostics.push(error(codes::P035, message));
                continue;
            }
        };
        let mut given = Vec::new();
        for artifact in &emitted.artifacts {
            match artifact.text() {
                Ok(Some(text)) => given.push(flick_plugin::Artifact {
                    path: text.path,
                    contents: text.contents,
                }),
                Ok(None) => {}
                Err(why) => {
                    emitted.diagnostics.push(error(codes::P013, why));
                    return;
                }
            }
        }
        match plugin.emit(&given) {
            Ok(written) => {
                if let Some(path) = unmapped(&given, &written) {
                    let message = format!("plugin `{package}` changed `{path}` without its map");
                    emitted.diagnostics.push(error(codes::P046, message));
                } else {
                    let mut replaced: Vec<_> = written
                        .into_iter()
                        .map(|a| Artifact::source(a.path, a.contents))
                        .collect();
                    replaced.extend(emitted.artifacts.iter().filter(|a| a.is_binary()).cloned());
                    emitted.artifacts = replaced;
                }
            }
            Err(Failure::Refused(found)) => emitted.diagnostics.extend(
                (found.into_iter())
                    .map(|d| error(codes::P036, format!("plugin `{package}`: {}", d.message))),
            ),
            Err(Failure::Broken(why)) => {
                let message = format!("plugin `{package}` failed to emit: {why}");
                emitted.diagnostics.push(error(codes::P036, message));
            }
        }
    }
}

/// The first artifact of `written` that differs from `given` while its `.map`
/// companion, which `given` has, stays the same or is gone: an emitted file
/// that lost the source map of its code.
fn unmapped(
    given: &[flick_plugin::Artifact],
    written: &[flick_plugin::Artifact],
) -> Option<String> {
    fn text<'a>(files: &'a [flick_plugin::Artifact], path: &str) -> Option<&'a str> {
        files
            .iter()
            .find(|a| a.path == path)
            .map(|a| a.contents.as_str())
    }
    written
        .iter()
        .find(|a| {
            let map = format!("{}.map", a.path);
            let old_map = text(given, &map);
            let new_map = text(written, &map);
            text(given, &a.path) != Some(a.contents.as_str())
                && old_map.is_some()
                && (new_map.is_none() || new_map == old_map)
        })
        .map(|a| a.path.clone())
}

#[cfg(test)]
mod tests {
    use flick_plugin::Artifact;

    use super::unmapped;

    fn file(path: &str, contents: &str) -> Artifact {
        Artifact {
            path: path.into(),
            contents: contents.into(),
        }
    }

    #[test]
    fn a_changed_artifact_needs_a_changed_map_when_the_build_wrote_one() {
        let given = [file("a.js", "x"), file("a.js.map", "m"), file("b.js", "y")];
        let mapped = [
            file("a.js", "x2"),
            file("a.js.map", "m2"),
            file("b.js", "y"),
        ];
        assert_eq!(unmapped(&given, &mapped), None);
        let stale = [file("a.js", "x2"), file("a.js.map", "m"), file("b.js", "y")];
        assert_eq!(unmapped(&given, &stale).as_deref(), Some("a.js"));
        let dropped = [file("a.js", "x2"), file("b.js", "y")];
        assert_eq!(unmapped(&given, &dropped).as_deref(), Some("a.js"));
        // an artifact the build wrote no map for may change alone
        let alone = [file("a.js", "x"), file("a.js.map", "m"), file("b.js", "y2")];
        assert_eq!(unmapped(&given, &alone), None);
    }

    #[test]
    fn non_js_artifacts_with_a_given_map_are_checked_too() {
        for name in ["a.ts", "a.out", "pkg/mod.go"] {
            let map_name = format!("{name}.map");
            let given = [
                file(name, "x"),
                file(&map_name, "m"),
                file("other.out", "y"),
            ];
            let mapped = [
                file(name, "x2"),
                file(&map_name, "m2"),
                file("other.out", "y"),
            ];
            assert_eq!(unmapped(&given, &mapped), None, "{name}");

            let stale = [
                file(name, "x2"),
                file(&map_name, "m"),
                file("other.out", "y"),
            ];
            assert_eq!(unmapped(&given, &stale).as_deref(), Some(name), "{name}");

            let dropped = [file(name, "x2"), file("other.out", "y")];
            assert_eq!(unmapped(&given, &dropped).as_deref(), Some(name), "{name}");

            // changing an artifact that had no .map companion in `given` is allowed
            let unmapped_other = [
                file(name, "x"),
                file(&map_name, "m"),
                file("other.out", "y2"),
            ];
            assert_eq!(unmapped(&given, &unmapped_other), None, "{name}");

            // updating only the .map file does not falsely trigger on the .map itself
            let map_only = [
                file(name, "x"),
                file(&map_name, "m2"),
                file("other.out", "y"),
            ];
            assert_eq!(unmapped(&given, &map_only), None, "{name}");
        }
    }
}
