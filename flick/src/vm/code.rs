//! Code pinned by hash for `--target vm`. `build --store <dir>` records,
//! for each code group a pinned program names, the VM image built with it;
//! `run --store <dir> --code <group>:<member>` loads that member into a
//! fresh VM from the store alone and calls it.
//!
//! Objects are trusted by their verified addresses; the image only through
//! this node's own action record, and then only after the VM checks it.
//! Nothing runs until the whole closure resolves.

use std::env;
use std::path::Path;
use std::process::ExitCode;

use flick_backend::Verb;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::Namespace;
use flick_core::ir::identity::{
    ActionError, CodeGroup, CodeMemberId, CodeRef, ContentId, DecodeLimits, ManifestExport,
    PROGRAM_OUTPUT, ProgramClosure, ProgramManifest, SemanticRef, VerifiedObject,
    builtin_provenance, canonical_export_with_provenance, code_text, parse_code,
};
use flick_core::ir::memory::Name;
use flick_core::source::SourceMap;
use flick_vm::embed::{CallOutcome, EmbedValue, EmbeddedVm, ExportedFunction};
use flick_vm::image::{VmImage, compiler_hash, format_hash};
use flick_vm::sandbox::SandboxConfig;

use super::descriptor;
use super::descriptor::parse_sandbox_config;
use super::pin::{IMAGE, image_key};
use super::{VmTier, literal, remote};
use crate::args::{GlobalArguments, ProfileArgument, RunArguments};
use crate::backends::options;
use crate::report;

/// One member of pinned code, loaded into a VM of its own.
pub(crate) struct Loaded {
    pub(crate) vm: EmbeddedVm,
    pub(crate) export: ExportedFunction,
}

/// The checked image pinned code runs from, before any VM loads it.
pub(crate) struct Resolved {
    pub(crate) image: VmImage,
    /// The address of the image's bytes, the same for every reference one
    /// build pins.
    pub(crate) image_id: ContentId,
    /// The member as a global of the image.
    pub(crate) entry: Name,
    /// The modules of the project the program pins, not of its packages.
    pub(crate) modules: Vec<String>,
}

pub(crate) fn failed(message: String) -> Diagnostic {
    Diagnostic::new(codes::P071, Severity::Error, message)
}

/// Loads the member `code` names from the store at `dir` into a fresh VM
/// under `sandbox`, once [`resolve`] accepts it.
pub(crate) fn load(
    dir: &Path,
    code: CodeRef,
    release: bool,
    sandbox: SandboxConfig,
) -> Result<Loaded, Diagnostic> {
    let Resolved { image, entry, .. } = resolve(dir, code, release)?;
    let mut vm = EmbeddedVm::new(sandbox);
    let loaded = vm
        .load_image_for_entry(&image, &entry)
        .and_then(|_| vm.lookup_export(&entry.module, &entry.name));
    match loaded {
        Ok(export) => Ok(Loaded { vm, export }),
        Err(error) => Err(failed(format!(
            "cannot load `{}.{}`: {error}",
            entry.module, entry.name
        ))),
    }
}

/// The image the member `code` names runs from, after its group, the
/// program recorded with its image and that program's whole closure
/// resolve in the store at `dir` and the image's contract for the member
/// matches the one the program pins.
pub(crate) fn resolve(dir: &Path, code: CodeRef, release: bool) -> Result<Resolved, Diagnostic> {
    let store = remote::store(dir);
    let group = SemanticRef::from(code.group).to_string();
    let pin = "; pin it with `build --target vm --store`";
    let object = match store.get(code.group.into()) {
        Ok(Some(object)) => object,
        Ok(None) => {
            return Err(failed(format!(
                "code group {group} is not in the store{pin}"
            )));
        }
        Err(error) => return Err(failed(format!("code group {group}: {error}{pin}"))),
    };
    let decoded = CodeGroup::decode(object.bytes(), DecodeLimits::DEFAULT)
        .map_err(|error| failed(format!("code group {group}: {error}")))?;
    let members = decoded.members().len();
    let member = (usize::try_from(code.member).ok())
        .and_then(|index| decoded.members().get(index))
        .ok_or_else(|| {
            failed(format!(
                "code group {group} has no member {}: it has {members}",
                code.member
            ))
        })?;
    let CodeMemberId::Value { module, name, .. } = &member.id else {
        return Err(failed(format!(
            "member {} of code group {group} is an instance, not a value",
            code.member
        )));
    };
    let hit = match store.resolve_action(image_key("code", &group, release)) {
        Ok(hit) => hit,
        Err(ActionError::Unrecorded) => {
            return Err(failed(format!(
                "code group {group} has no {} VM image for this VM (compiler {}){pin}",
                if release { "release" } else { "debug" },
                format_hash(&compiler_hash()),
            )));
        }
        Err(error) => return Err(failed(format!("code group {group}: {error}{pin}"))),
    };
    let output = |name: &str| {
        (hit.outputs.get(name).and_then(VerifiedObject::payload)).ok_or_else(|| {
            failed(format!(
                "code group {group} has no `{name}` among its outputs"
            ))
        })
    };
    let closure = ProgramManifest::from_object(&hit.outputs[PROGRAM_OUTPUT], DecodeLimits::DEFAULT)
        .and_then(|program| program.closure(&store, DecodeLimits::DEFAULT))
        .map_err(|error| {
            failed(format!(
                "cannot load code {}: {error}{pin}",
                code_text(code)
            ))
        })?;
    let image_id = hit.outputs[IMAGE].id();
    let image = VmImage::decode(&output(IMAGE)?)
        .map_err(|error| failed(format!("code group {group}: invalid VM image: {error}")))?;
    check_contract(&closure, code, module, name, &image)?;
    let modules = (closure.manifest.modules.iter())
        .map(|(module, _)| module.clone())
        .collect();
    Ok(Resolved {
        image,
        image_id,
        entry: Name::new(module, name),
        modules,
    })
}

/// The one image the references `codes` of one build run from, each
/// checked as [`resolve`] checks it, with the global of each member.
pub(crate) fn resolve_all(
    dir: &Path,
    codes: &[CodeRef],
    release: bool,
) -> Result<(Resolved, Vec<Name>), Diagnostic> {
    let mut entries = Vec::with_capacity(codes.len());
    let mut base: Option<Resolved> = None;
    for &code in codes {
        let resolved = resolve(dir, code, release)?;
        entries.push(resolved.entry.clone());
        match &base {
            None => base = Some(resolved),
            Some(first) if first.image_id != resolved.image_id => {
                return Err(failed(format!(
                    "code {} and code {} come from different builds; take every reference from one `build --target vm --store`",
                    code_text(codes[0]),
                    code_text(code)
                )));
            }
            Some(_) => {}
        }
    }
    let base = base.ok_or_else(|| failed("no code reference to load".to_owned()))?;
    Ok((base, entries))
}

/// Checks that the program pins `module.name` as the entry point `code`
/// and that `image` exports it under the contract the program pins.
fn check_contract(
    closure: &ProgramClosure,
    code: CodeRef,
    module: &str,
    name: &str,
    image: &VmImage,
) -> Result<(), Diagnostic> {
    let manifest = &closure.manifest;
    let entry = (manifest.entrypoints.iter())
        .find(|entry| entry.code == Some(code) && entry.module == module && entry.name == name)
        .ok_or_else(|| {
            failed(format!(
                "`{module}.{name}` is no entry point of the program pinned with code {}",
                code_text(code)
            ))
        })?;
    let address = (manifest.modules.iter())
        .find(|(m, _)| *m == entry.module)
        .map(|&(_, address)| address);
    let pinned = address
        .and_then(|address| closure.modules.get(&address))
        .and_then(|manifest| manifest.export(Namespace::Value, name));
    let Some(ManifestExport::Entity { interface, .. }) = pinned else {
        return Err(failed(format!("the program exports no `{module}.{name}`")));
    };
    let mut provenance = builtin_provenance();
    let addresses = (manifest.modules.iter())
        .map(|(module, address)| (module, address))
        .chain(
            closure
                .packages
                .values()
                .flat_map(|package| &package.modules),
        );
    for (module, address) in addresses {
        if let Some(pinned) = closure.modules.get(address) {
            provenance.insert(module.clone(), pinned.module.clone());
        }
    }
    let export = (image.interfaces().iter())
        .find(|record| record.name == module)
        .and_then(|record| record.interface.find(Namespace::Value, name));
    let contract = export.map(|export| canonical_export_with_provenance(export, &provenance));
    match contract {
        Some(Ok(contract)) if contract.hash() == *interface => Ok(()),
        Some(Err(error)) => Err(failed(format!(
            "the VM image's contract of `{module}.{name}`: {error}"
        ))),
        _ => Err(failed(format!(
            "the VM image's contract of `{module}.{name}` differs from the one its program pins"
        ))),
    }
}

/// Calls the loaded member with `args`.
pub(crate) fn call(loaded: &mut Loaded, args: &[EmbedValue]) -> Result<CallOutcome, Diagnostic> {
    (loaded.vm.call(&loaded.export, args)).map_err(|error| {
        let Loaded { export, .. } = loaded;
        let message = format!("`{}.{}`: {error}", export.module, export.name);
        Diagnostic::new(codes::P012, Severity::Error, message)
    })
}

/// Runs `run --store <dir> --code <group>:<member> [args]`: prints the
/// member's result for `args`, each read as a Flick literal.
pub(super) fn run(options: &RunArguments, global: &GlobalArguments) -> ExitCode {
    let sources = SourceMap::default();
    let outcome = start(options).and_then(|mut loaded| {
        let types = loaded.export.param_types();
        if types.len() != options.args.len() {
            let message = format!(
                "`{}.{} : {}` takes {} argument(s), not {}",
                loaded.export.module,
                loaded.export.name,
                loaded.export.display_type,
                types.len(),
                options.args.len()
            );
            return Err(Diagnostic::new(codes::P007, Severity::Error, message));
        }
        let args = (options.args.iter().zip(types))
            .map(|(text, ty)| literal::read(text, ty))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|reason| Diagnostic::new(codes::P007, Severity::Error, reason))?;
        call(&mut loaded, &args)
    });
    match outcome {
        Ok(CallOutcome::Returned(value)) => {
            println!("{}", literal::show(&value));
            ExitCode::SUCCESS
        }
        Ok(CallOutcome::TypedError(value)) => {
            eprintln!("uncaught error: {}", literal::show(&value));
            ExitCode::from(1)
        }
        Ok(CallOutcome::LimitExceeded(limit)) => {
            eprintln!("sandbox limit exceeded: {limit}");
            ExitCode::from(1)
        }
        Ok(CallOutcome::CapabilityDenied {
            capability,
            binding,
        }) => {
            eprintln!("capability `{capability:?}` denied for `{binding}`");
            ExitCode::from(1)
        }
        Ok(CallOutcome::Fault(message)) => {
            eprintln!("VM fault: {message}");
            ExitCode::from(1)
        }
        Err(diagnostic) => {
            report::render(global, &sources, &[diagnostic]);
            ExitCode::from(1)
        }
    }
}

fn start(options: &RunArguments) -> Result<Loaded, Diagnostic> {
    let last = |name: &str| (options.backend_options.get(name)).and_then(|values| values.last());
    let (Some(store), Some(text)) = (last("store"), last("code")) else {
        return Err(Diagnostic::new(
            codes::P007,
            Severity::Error,
            "`--code` loads code from a `--store` directory",
        ));
    };
    let code = parse_code(text).ok_or_else(|| {
        Diagnostic::new(
            codes::P007,
            Severity::Error,
            format!(
                "`{text}` is no code reference: a group's 72 hexadecimal digits, `:` and a member"
            ),
        )
    })?;
    let first =
        |diagnostics: Vec<Diagnostic>| diagnostics.into_iter().next().expect("a diagnostic");
    let flags = &options.backend_options;
    let execution = super::resolve_execution(Verb::Run, options.vm_tier.as_deref(), flags, None)
        .map_err(first)?;
    if execution.explicit_tier && execution.tier != VmTier::Reference {
        return Err(Diagnostic::new(
            codes::P012,
            Severity::Error,
            "`--code` runs on the Reference tier; `--program` runs a whole program on the Engine",
        ));
    }
    let resolved = options::resolve(&descriptor(), Verb::Run, None, flags).map_err(first)?;
    let sandbox = parse_sandbox_config(&resolved).map_err(first)?;
    let release = options.profile == Some(ProfileArgument::Release);
    let dir = env::current_dir().unwrap_or_default().join(store);
    load(&dir, code, release, sandbox)
}
