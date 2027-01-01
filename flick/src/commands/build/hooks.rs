//! What plugins do with a build besides blocks, a plugin after another in
//! the order of the dependencies: `ir` gets the IR of the project's modules
//! before the build optimizes it and gives what it compiles instead; `emit`
//! gets the files `flick build` writes and gives what it writes instead.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::sync::Arc;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::identity::ArtifactHash;
use flick_core::ir::lang_items_of;
use flick_core::ir::region::certified::{Certified, Claim, Terms};
use flick_core::ir::region::chain::{Chain, Step};
use flick_core::logic::rewrite::Rules;
use flick_core::plugin::Failure;
use flick_core::project::{self, Compilation, Project};
use flick_core::source::{FileId, SourceMap, Span};
use flick_core::types;
use flick_ir::{Module, Program, VERSION, validate};

use super::Emission;
use crate::artifact::Artifact;
use crate::sources::FsHost;
use crate::{plugins, toolchain};

/// The IR of `compilation` as each plugin whose package says `hooks =
/// ["ir"]` gives it, after the checks of effects pass it; IR that does not
/// hold together is `FLICK-P047`, and a rewrite is the note `FLICK-P048`. A
/// result with evidence is taken only if all of it holds, and the build goes on
/// with the program it had if not.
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
    let rules = Rules::new(Span::new(FileId::new(0), 0, 0));
    let mut chain: Option<Chain> = None;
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
        let input = given.to_cbor();
        let written = match plugin.transform(&input) {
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
        let read = |written: &[u8]| {
            let program =
                Program::from_cbor(written).map_err(|e| format!("it does not read: {e}"))?;
            let mut problems = validate(&program, &builtin, &files);
            check_contract(&given, &program, &mut problems);
            match problems.as_slice() {
                [] => Ok(program),
                [only] => Err(only.clone()),
                [first, more @ ..] => Err(format!("{first}, and {} more", more.len())),
            }
        };
        let (program, output, claims) = match Certified::read(&written) {
            None => match read(&written) {
                Ok(program) => (program, written, None),
                Err(why) => {
                    let message =
                        format!("plugin `{package}` gave IR that does not hold together: {why}");
                    diagnostics.push(error(codes::P047, message));
                    return;
                }
            },
            Some(result) => {
                let checked = result.and_then(|result| {
                    let program = read(&result.program)?;
                    let terms = Terms::of_build(&rules, toolchain::COMPILER);
                    let claims = compilation
                        .accept((&given, &input), (&result, &program.modules), &terms)
                        .map_err(|why| why.to_string())?;
                    Ok((program, result.program, claims))
                });
                match checked {
                    // nothing changed
                    Ok((.., claims)) if claims.is_empty() => continue,
                    Ok((program, output, claims)) => (program, output, Some(claims)),
                    Err(why) => {
                        let message = format!(
                            "plugin `{package}` gave a result with evidence, and it is not used: {why}"
                        );
                        diagnostics.push(Diagnostic::new(codes::P047, Severity::Warning, message));
                        continue;
                    }
                }
            }
        };
        let chain = chain.get_or_insert_with(|| Chain::new(ArtifactHash::from_payload(&input)));
        let parts = claims.as_deref().map(replaced);
        let component = component.and_then(|path| fs::read(path).ok());
        chain.push(Step {
            component: ArtifactHash::from_payload(&component.unwrap_or_default()),
            output: ArtifactHash::from_payload(&output),
            claims,
            plugin: package.clone(),
        });
        publish(program, compilation);
        let message = match parts {
            None => format!(
                "plugin `{package}` rewrote the IR of this build: what the program does is its plugin's to answer for, outside the checks of Flick"
            ),
            Some(parts) => {
                let after = if chain.certified().len() == chain.steps().len() {
                    "since the source"
                } else {
                    "since the last plugin without evidence"
                };
                let chain: String = (chain.digest().as_bytes()[..8].iter())
                    .map(|byte| format!("{byte:02x}"))
                    .collect();
                format!(
                    "plugin `{package}` replaced {parts} in the IR of this build by equal parts, as Flick checked: {after}, chain {chain}"
                )
            }
        };
        diagnostics.push(Diagnostic::new(codes::P048, Severity::Note, message));
    }
}

/// The functions in which a certified plugin replaced something.
fn replaced(claims: &[Claim]) -> String {
    let functions: BTreeSet<String> = (claims.iter())
        .map(|claim| format!("`{}.{}`", claim.module, claim.function))
        .collect();
    let named: Vec<&str> = functions.iter().take(3).map(String::as_str).collect();
    let more = functions.len() - named.len();
    let named = named.join(", ");
    let parts = claims.len();
    if more == 0 {
        format!("{parts} part(s) of {named}")
    } else {
        format!("{parts} part(s) of {named} and {more} more")
    }
}

/// Puts the modules of `program` into the build, all at once.
fn publish(program: Program, compilation: &mut Compilation) {
    let mut by_name: HashMap<String, Module> = (program.modules.into_iter())
        .map(|m| (m.name.clone(), m))
        .collect();
    for m in &mut compilation.modules {
        if let Some(rewritten) = by_name.remove(&m.ir.name) {
            m.ir = Arc::new(rewritten);
        }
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
