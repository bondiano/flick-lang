//! The plugins that get the IR of a build and give what it compiles instead,
//! with evidence or without.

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

use crate::sources::FsHost;
use crate::{plugins, toolchain};

/// A program that a plugin gave and that the build takes.
struct Made {
    program: Program,
    bytes: Vec<u8>,
    /// What it changed, when it gave evidence for that.
    claims: Option<Vec<Claim>>,
}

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
    let error = |code, message: String| Diagnostic::new(code, Severity::Error, message);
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
        let given = given(compilation);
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
        let made = match Certified::read(&written) {
            None => match read(&written, &given, &files) {
                Ok(program) => Made {
                    program,
                    bytes: written,
                    claims: None,
                },
                Err(why) => {
                    let message =
                        format!("plugin `{package}` gave IR that does not hold together: {why}");
                    diagnostics.push(error(codes::P047, message));
                    return;
                }
            },
            Some(result) => {
                let checked = result
                    .and_then(|result| certified(result, (&given, &input), &files, compilation));
                match checked {
                    Ok(made) => made,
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
        if made.claims.as_ref().is_some_and(Vec::is_empty) {
            continue;
        }
        // a plugin of the compiler is the one of its version
        let component =
            component.map_or_else(|| Ok(toolchain::COMPILER.as_bytes().to_vec()), fs::read);
        let component = match component {
            Ok(bytes) => ArtifactHash::from_payload(&bytes),
            Err(why) => {
                let message = format!("the plugin of package `{package}` cannot be read: {why}");
                diagnostics.push(error(codes::P035, message));
                return;
            }
        };
        let chain = chain.get_or_insert_with(|| Chain::new(ArtifactHash::from_payload(&input)));
        chain.push(Step {
            component,
            output: ArtifactHash::from_payload(&made.bytes),
            claims: made.claims,
            plugin: package,
        });
        publish(made.program, compilation);
        let note = said(chain);
        diagnostics.extend(note.map(|said| Diagnostic::new(codes::P048, Severity::Note, said)));
    }
}

/// The modules of the project as a plugin gets them.
fn given(compilation: &Compilation) -> Program {
    Program {
        ir_version: VERSION.into(),
        compiler: format!("flick {}", toolchain::COMPILER),
        files: Vec::new(),
        modules: compilation
            .modules
            .iter()
            .map(|m| (*m.ir).clone())
            .collect(),
        lang: lang_items_of(compilation.modules.iter().map(|m| m.name.as_str())),
    }
}

/// The program in the bytes that a plugin wrote, if it holds together.
fn read(written: &[u8], given: &Program, files: &BTreeSet<FileId>) -> Result<Program, String> {
    let builtin = |m: &str| types::builtin_sources().iter().any(|(name, _)| *name == m);
    let program = Program::from_cbor(written).map_err(|e| format!("it does not read: {e}"))?;
    let mut problems = validate(&program, &builtin, files);
    check_contract(given, &program, &mut problems);
    match problems.as_slice() {
        [] => Ok(program),
        [only] => Err(only.clone()),
        [first, more @ ..] => Err(format!("{first}, and {} more", more.len())),
    }
}

/// The program of a result with evidence, if all of the evidence holds.
fn certified(
    result: Certified,
    (given, input): (&Program, &[u8]),
    files: &BTreeSet<FileId>,
    compilation: &Compilation,
) -> Result<Made, String> {
    let program = read(&result.program, given, files)?;
    let rules = Rules::new(Span::new(FileId::new(0), 0, 0));
    let terms = Terms::of_build(&rules, toolchain::COMPILER);
    let claims = compilation.accept((given, input), (&result, &program.modules), &terms);
    Ok(Made {
        claims: Some(claims.map_err(|why| why.to_string())?),
        bytes: result.program,
        program,
    })
}

/// What the build says of the last step.
fn said(chain: &Chain) -> Option<String> {
    let step = chain.steps().last()?;
    let package = &step.plugin;
    let Some(claims) = &step.claims else {
        return Some(format!(
            "plugin `{package}` rewrote the IR of this build: what the program does is its plugin's to answer for, outside the checks of Flick"
        ));
    };
    let replaced = replaced(claims);
    let after = if chain.certified().len() == chain.steps().len() {
        "since the source"
    } else {
        "since the last plugin without evidence"
    };
    let digest = chain.digest();
    let short = digest.as_bytes().first_chunk().copied()?;
    Some(format!(
        "plugin `{package}` replaced {replaced} in the IR of this build by equal parts, as Flick checked: {after}, chain {:016x}",
        u64::from_be_bytes(short)
    ))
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
}
