//! What plugins do with a build besides blocks, a plugin after another in
//! the order of the dependencies: `ir` gets the IR of the project's modules
//! before the build optimizes it and gives what it compiles instead; `emit`
//! gets the files `flick build` writes and gives what it writes instead.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::lang_items_of;
use flick_core::plugin::Failure;
use flick_core::project::{self, Compilation, Project};
use flick_core::source::SourceMap;
use flick_core::types;
use flick_ir::{Module, Program, VERSION, validate};

use super::Emission;
use crate::artifact::Artifact;
use crate::sources::FsHost;
use crate::{plugins, toolchain};

/// The IR of `compilation` as each plugin whose package says `hooks =
/// ["ir"]` gives it, after the checks of effects pass it; IR that does not
/// hold together is `FLICK-P047`, and a rewrite is the note `FLICK-P048`.
pub(crate) fn ir(
    project: Option<&Project>,
    compilation: &mut Compilation,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let Some(project) = project else {
        return;
    };
    let hooked = project::hooked_plugins(&FsHost::new(), &mut SourceMap::default(), project, "ir");
    if hooked.is_empty() || diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return;
    }
    let mut files = BTreeSet::new();
    for m in &compilation.modules {
        (*m.ir).clone().each_span_mut(&mut |s| {
            files.insert(s.file);
        });
    }
    let builtin = |m: &str| types::builtin_sources().iter().any(|(name, _)| *name == m);
    let error = |code, message: String| Diagnostic::new(code, Severity::Error, message);
    for (package, component) in hooked {
        let plugin = match plugins::plugin(&package, component.as_deref()) {
            Ok(plugin) => plugin,
            Err(why) => {
                let message = format!("the plugin of package `{package}` cannot be loaded: {why}");
                diagnostics.push(error(codes::P035, message));
                return;
            }
        };
        let given = Program {
            ir_version: VERSION.into(),
            compiler: format!("flick {}", toolchain::COMPILER),
            files: Vec::new(),
            modules: compilation
                .modules
                .iter()
                .map(|m| (*m.ir).clone())
                .collect(),
            lang: lang_items_of(compilation.modules.iter().map(|m| m.name.as_str())),
        };
        let written = match plugin.transform(&given.to_cbor()) {
            Ok(written) => written,
            Err(Failure::Refused(found)) => {
                let said = found
                    .into_iter()
                    .map(|d| format!("plugin `{package}`: {}", d.message));
                diagnostics.extend(said.map(|message| error(codes::P036, message)));
                return;
            }
            Err(Failure::Broken(why)) => {
                let message = format!("plugin `{package}` failed to transform the IR: {why}");
                diagnostics.push(error(codes::P036, message));
                return;
            }
        };
        let mut problems = match Program::from_cbor(&written) {
            Ok(program) => {
                let mut problems = validate(&program, &builtin, &files);
                check_contract(&given, &program, &mut problems);
                if problems.is_empty() {
                    let mut by_name: HashMap<String, Module> = (program.modules.into_iter())
                        .map(|m| (m.name.clone(), m))
                        .collect();
                    for m in &mut compilation.modules {
                        if let Some(rewritten) = by_name.remove(&m.ir.name) {
                            m.ir = Arc::new(rewritten);
                        }
                    }
                }
                problems
            }
            Err(e) => vec![format!("it does not read: {e}")],
        };
        if !problems.is_empty() {
            let more = problems.len() - 1;
            let first = problems.swap_remove(0);
            let also = if more > 0 {
                format!(", and {more} more")
            } else {
                String::new()
            };
            let message =
                format!("plugin `{package}` gave IR that does not hold together: {first}{also}");
            diagnostics.push(error(codes::P047, message));
            return;
        }
        let message = format!(
            "plugin `{package}` rewrote the IR of this build: what the program does is its plugin's to answer for, outside the checks of Flick"
        );
        diagnostics.push(Diagnostic::new(codes::P048, Severity::Note, message));
    }
}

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

fn check_contract(given: &Program, program: &Program, problems: &mut Vec<String>) {
    if !given.same_memory_requests(program) {
        problems.push("the plugin changed a checked memory request or its operands".into());
    }
    // A module's package and exports are its ABI to the others. Built-in
    // status separately controls which modules the backend can omit.
    let mut originals: BTreeMap<_, _> = given.modules.iter().map(|m| (&m.name, m)).collect();
    let mut role_changed = false;
    let abi_changed = program.modules.iter().any(|module| {
        let Some(original) = originals.remove(&module.name) else {
            return true;
        };
        role_changed |= module.builtin != original.builtin;
        module.package != original.package || module.exports != original.exports
    });
    if abi_changed || !originals.is_empty() {
        problems.push("the modules, their packages or exports are not those of the build".into());
    } else if role_changed {
        problems.push("the plugin changed the built-in roles of the modules".into());
    }
    if program.lang != given.lang {
        problems.push("the lang items are not those of the build".into());
    }
}

#[cfg(test)]
mod tests {
    use flick_core::build;
    use flick_plugin::Artifact;

    use super::unmapped;

    #[test]
    fn changing_a_package_keeps_the_module_contract_diagnostic() {
        let module = build::builtin_modules()[0].clone();
        let given = super::Program::new("test", vec![module], vec![], &|_| "App.fl".into());
        let mut changed = given.clone();
        changed.modules[0].package = Some("different-package".into());
        let mut problems = vec![];
        super::check_contract(&given, &changed, &mut problems);
        assert_eq!(
            problems,
            ["the modules, their packages or exports are not those of the build"]
        );
    }

    #[test]
    fn a_plugin_cannot_hide_a_module_by_marking_it_builtin() {
        let mut module = build::builtin_modules()[0].clone();
        module.builtin = false;
        let given = super::Program::new("test", vec![module], vec![], &|_| "App.fl".into());
        let mut changed = given.clone();
        changed.modules[0].builtin = true;
        let mut problems = vec![];
        super::check_contract(&given, &given, &mut problems);
        assert!(problems.is_empty());
        super::check_contract(&given, &changed, &mut problems);
        assert!(matches!(problems.as_slice(), [problem] if problem.contains("built-in roles")));
    }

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
