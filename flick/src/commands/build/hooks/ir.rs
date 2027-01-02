//! The plugins that get the IR of a build and give what it compiles instead,
//! with evidence or without.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;
use std::{fs, io};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::identity::ArtifactHash;
use flick_core::ir::lang_items_of;
use flick_core::ir::region::certified::{Accepted, Certified, Claim, Terms};
use flick_core::ir::region::chain::{Chain, Step};
use flick_core::logic::rewrite::Rules;
use flick_core::plugin::Failure;
use flick_core::project::{self, Compilation, Project};
use flick_core::source::{FileId, SourceMap, Span};
use flick_core::types;
use flick_ir::{Module, Program, VERSION, validate};

use super::frozen::Frozen;
use crate::sources::FsHost;
use crate::{plugins, timings, toolchain};

/// The program of a build as a plugin gets it.
pub(super) struct Given<'a> {
    pub(super) program: &'a Program,
    /// Its bytes.
    pub(super) input: &'a [u8],
    files: &'a [FileId],
    compilation: &'a Compilation,
}

/// A program that a plugin gave and that the build takes.
pub(super) struct Made {
    /// The digest of the component of the plugin.
    pub(super) component: ArtifactHash,
    output: ArtifactHash,
    /// Without evidence, the program as the plugin wrote it.
    plain: Vec<Module>,
    pub(super) evidence: Option<Evidence>,
}

/// What a plugin sent, and the program that this process checked it for.
pub(super) struct Evidence {
    pub(super) result: Certified,
    pub(super) accepted: Accepted,
}

impl Made {
    pub(super) fn checked(component: ArtifactHash, evidence: Evidence) -> Self {
        Self {
            component,
            output: ArtifactHash::from_payload(&evidence.result.program),
            plain: Vec::new(),
            evidence: Some(evidence),
        }
    }
}

/// The IR of `compilation` as each plugin whose package says `hooks =
/// ["ir"]` gives it, after the checks of effects pass it; IR that does not
/// hold together is `FLICK-P047`, and a rewrite is the note `FLICK-P048`. A
/// result with evidence is taken only if all of it holds, and the build goes on
/// with the program it had if not. A plugin whose result the project has in a
/// file does not run.
pub(crate) fn ir(
    project: Option<&Project>,
    compilation: &mut Compilation,
    diagnostics: &mut Vec<Diagnostic>,
) {
    transform(project, compilation, diagnostics, false);
}

/// As [`ir`], but the plugins run, and what each with a `frozen` file gives is
/// written to that file.
pub(crate) fn freeze(
    project: Option<&Project>,
    compilation: &mut Compilation,
    diagnostics: &mut Vec<Diagnostic>,
) {
    transform(project, compilation, diagnostics, true);
}

fn transform(
    project: Option<&Project>,
    compilation: &mut Compilation,
    diagnostics: &mut Vec<Diagnostic>,
    freeze: bool,
) {
    let Some(project) = project else {
        return;
    };
    let hooked = project::hooked_plugins(&FsHost::new(), &mut SourceMap::default(), project, "ir");
    if hooked.is_empty() || diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return;
    }
    let mut chain: Option<Chain> = None;
    for (package, component) in hooked {
        let frozen = Frozen::of(project, &package);
        let replay = frozen.as_ref().filter(|_| !freeze);
        // a file is for the program, and `flick test` adds its tests to that
        let mut program = program(compilation, replay.is_none());
        let files = number_files(&mut program);
        let input = program.to_cbor();
        let given = Given {
            program: &program,
            input: &input,
            files: &files,
            compilation,
        };
        let component = component.as_deref();
        let answer = timings::timed("IR of a plugin", || match replay {
            Some(file) => file.replay(component, &given),
            None => ask(&package, component, &given),
        });
        let written = match (&answer, &frozen) {
            (Ok(made), Some(file)) if freeze => file.write(made, &given).err(),
            (Err(_), Some(file)) if freeze => Some(file.unwritten()),
            _ => None,
        };
        let (made, mut found) = match answer {
            Ok(made) => (Some(made), Vec::new()),
            Err(found) => (None, found),
        };
        found.extend(written);
        let stop = found.iter().any(|d| d.severity == Severity::Error);
        diagnostics.extend(found);
        if stop {
            return;
        }
        let Some(made) = made else {
            continue;
        };
        let (modules, claims) = match made.evidence {
            None => (Some(made.plain), None),
            // the next build takes the file, and no file holds this
            Some(Evidence { accepted, .. }) if accepted.claims().is_empty() => continue,
            Some(Evidence { accepted, .. }) => {
                let claims = accepted.claims().to_vec();
                (accepted.modules(&input), Some(claims))
            }
        };
        let Some(modules) = modules else {
            continue;
        };
        let chain = chain.get_or_insert_with(|| Chain::new(ArtifactHash::from_payload(&input)));
        chain.push(Step {
            component: made.component,
            output: made.output,
            claims,
            plugin: package.clone(),
        });
        publish(modules, &files, compilation);
        let from = replay.map_or_else(|| format!("plugin `{package}`"), Frozen::to_string);
        let note = said(&from, chain);
        diagnostics.extend(note.map(|said| Diagnostic::new(codes::P048, Severity::Note, said)));
    }
}

/// The digest of the component of a plugin. A plugin of the compiler has none, and
/// is the one of its version.
pub(super) fn installed(component: Option<&Path>) -> io::Result<ArtifactHash> {
    let bytes = component.map_or_else(|| Ok(toolchain::COMPILER.as_bytes().to_vec()), fs::read);
    Ok(ArtifactHash::from_payload(&bytes?))
}

/// What the plugin makes of the program.
fn ask(package: &str, component: Option<&Path>, given: &Given) -> Result<Made, Vec<Diagnostic>> {
    let said = |code, severity, message: String| vec![Diagnostic::new(code, severity, message)];
    let error = |code, message| said(code, Severity::Error, message);
    let plugin = plugins::plugin(package, component).map_err(|why| {
        let message = format!("the plugin of package `{package}` cannot be loaded: {why}");
        error(codes::P035, message)
    })?;
    let written = plugin.transform(given.input).map_err(|why| match why {
        Failure::Refused(found) => (found.into_iter())
            .flat_map(|d| error(codes::P036, format!("plugin `{package}`: {}", d.message)))
            .collect(),
        Failure::Broken(why) => {
            let message = format!("plugin `{package}` failed to transform the IR: {why}");
            error(codes::P036, message)
        }
    })?;
    let component = installed(component).map_err(|why| {
        let message = format!("the plugin of package `{package}` cannot be read: {why}");
        error(codes::P035, message)
    })?;
    let Some(result) = Certified::read(&written) else {
        let program = read(&written, given).map_err(|why| {
            let message = format!("plugin `{package}` gave IR that does not hold together: {why}");
            error(codes::P047, message)
        })?;
        return Ok(Made {
            component,
            output: ArtifactHash::from_payload(&written),
            plain: program.modules,
            evidence: None,
        });
    };
    let checked = result.and_then(|result| {
        let accepted = certified(&result, given)?;
        Ok(Evidence { result, accepted })
    });
    let evidence = checked.map_err(|why| {
        let message =
            format!("plugin `{package}` gave a result with evidence, and it is not used: {why}");
        said(codes::P047, Severity::Warning, message)
    })?;
    Ok(Made::checked(component, evidence))
}

/// The modules of the project as a plugin gets them, with its tests or without.
fn program(compilation: &Compilation, tests: bool) -> Program {
    let modules = || (compilation.modules.iter()).filter(move |m| tests || !m.test);
    Program {
        ir_version: VERSION.into(),
        compiler: format!("flick {}", toolchain::COMPILER),
        files: Vec::new(),
        modules: modules().map(|m| (*m.ir).clone()).collect(),
        lang: lang_items_of(modules().map(|m| m.name.as_str())),
    }
}

/// The program in the bytes that a plugin wrote, if it holds together.
fn read(written: &[u8], given: &Given) -> Result<Program, String> {
    let builtin = |m: &str| types::builtin_sources().iter().any(|(name, _)| *name == m);
    let program = Program::from_cbor(written).map_err(|e| format!("it does not read: {e}"))?;
    let files = (0..).map(FileId::new).take(given.files.len()).collect();
    let mut problems = validate(&program, &builtin, &files);
    check_contract(given.program, &program, &mut problems);
    match problems.as_slice() {
        [] => Ok(program),
        [only] => Err(only.clone()),
        [first, more @ ..] => Err(format!("{first}, and {} more", more.len())),
    }
}

/// The program of a result with evidence, if all of the evidence holds.
pub(super) fn certified(result: &Certified, given: &Given) -> Result<Accepted, String> {
    let program = read(&result.program, given)?;
    let rules = Rules::new(Span::new(FileId::new(0), 0, 0));
    let terms = Terms::of_build(&rules, toolchain::COMPILER);
    let input = (given.program, given.input);
    let accepted = (given.compilation).accept(input, (result, &program.modules), &terms);
    accepted.map_err(|why| why.to_string())
}

/// What the build says of the last step.
fn said(from: &str, chain: &Chain) -> Option<String> {
    let step = chain.steps().last()?;
    let Some(claims) = &step.claims else {
        return Some(format!(
            "{from} rewrote the IR of this build: what the program does is its plugin's to answer for, outside the checks of Flick"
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
        "{from} replaced {replaced} in the IR of this build by equal parts, as Flick checked: {after}, chain {:016x}",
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

/// Gives the files of the program numbers in the order in which its modules name
/// them, and returns the ones they had. What else a command read before them then
/// makes no other program.
fn number_files(program: &mut Program) -> Vec<FileId> {
    let mut files = Vec::new();
    let mut numbers = HashMap::new();
    for module in &mut program.modules {
        module.each_span_mut(&mut |span| {
            span.file = *numbers.entry(span.file).or_insert_with_key(|file| {
                files.push(*file);
                FileId::new(u32::try_from(files.len() - 1).expect("a number of a file"))
            });
        });
    }
    files
}

/// Puts the modules into the build, all at once.
fn publish(mut modules: Vec<Module>, files: &[FileId], compilation: &mut Compilation) {
    for module in &mut modules {
        module.each_span_mut(&mut |span| span.file = files[span.file.index() as usize]);
    }
    let mut by_name: HashMap<String, Module> =
        (modules.into_iter()).map(|m| (m.name.clone(), m)).collect();
    for m in &mut compilation.modules {
        if let Some(rewritten) = by_name.remove(m.ir.name()) {
            m.ir = rewritten.into();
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
    use flick_core::source::FileId;

    use super::{Program, number_files};

    #[test]
    fn the_files_of_a_program_have_the_same_numbers_after_any_others() {
        let module = build::builtin_modules()[0].clone();
        let program = Program::new("test", vec![module], vec![], &|_| "App.fl".into());
        let read_after = |others: u32| {
            let mut program = program.clone();
            for module in &mut program.modules {
                module.each_span_mut(&mut |span| span.file = FileId::new(others));
            }
            let files = number_files(&mut program);
            assert_eq!(files, [FileId::new(others)]);
            program.to_cbor()
        };
        assert_eq!(read_after(1), read_after(7));
    }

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
