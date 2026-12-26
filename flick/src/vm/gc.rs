//! `flick store gc`: removes what no pinned program of a store needs.

use std::collections::BTreeSet;
use std::fmt::Display;
use std::io;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::identity::{
    ActionError, Collected, Collector, DirectoryHost, PROGRAM_OUTPUT, SemanticRef, parse_root,
    root_text,
};

use super::pin::{failed, image_key};
use crate::args::GcArguments;

pub(super) fn gc(options: &GcArguments) -> Result<(), Diagnostic> {
    let unpin = (options.unpin.iter())
        .map(|text| {
            parse_root(text).ok_or_else(|| {
                let message = format!("`{text}` is no program root: 72 hexadecimal digits");
                Diagnostic::new(codes::P007, Severity::Error, message)
            })
        })
        .collect::<Result<BTreeSet<_>, _>>()?;
    let store = options.store.display();
    let cannot = |why: &dyn Display| failed(format!("cannot collect the store `{store}`: {why}"));
    let collector = match Collector::new(DirectoryHost::new(&options.store)) {
        Ok(Some(collector)) => collector,
        Ok(None) => {
            return Err(cannot(
                &"a build or a run is using it; try again when it is done",
            ));
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            return Err(cannot(&"no program was pinned there"));
        }
        Err(error) => return Err(cannot(&error)),
    };
    let collected = collector.collect(&unpin).map_err(|error| cannot(&error))?;
    if !unpin.is_empty() {
        record_again(&collector, &collected).map_err(|error| cannot(&error))?;
    }
    let Collected {
        programs,
        kept,
        removed,
    } = collected;
    for (root, program) in &programs {
        let main = program.entrypoints.iter().find(|e| e.name == "main");
        let module = main.map_or("", |entry| entry.module.as_str());
        println!("{} {module}", root_text(*root));
    }
    println!(
        "kept {} objects, {} bytes; removed {} objects, {} bytes",
        kept.objects, kept.bytes, removed.objects, removed.bytes
    );
    match options.max_size {
        Some(max) if kept.bytes > max => Err(failed(format!(
            "the pinned programs of `{store}` take {} bytes, more than {max}; give one up with `--unpin <root>`",
            kept.bytes
        ))),
        _ => Ok(()),
    }
}

/// Two programs with the same code group share the record of its image,
/// which names the one built last. When that one was given up, the record
/// is written again for a program that stays.
fn record_again(collector: &Collector, collected: &Collected) -> Result<(), ActionError> {
    let store = collector.store();
    for (root, program) in &collected.programs {
        for release in [false, true] {
            let key = image_key("program", &root_text(*root), release);
            let Ok(image) = store.resolve_action(key) else {
                continue;
            };
            if !image.outputs.contains_key(PROGRAM_OUTPUT) {
                continue;
            }
            for code in program.entrypoints.iter().filter_map(|entry| entry.code) {
                let group = SemanticRef::from(code.group).to_string();
                let key = image_key("code", &group, release);
                if let Err(ActionError::Unrecorded) = store.resolve_action(key) {
                    store.publish_action(key, &image.outputs)?;
                }
            }
        }
    }
    Ok(())
}
