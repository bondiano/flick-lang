//! `flick inspect --emit machine`: what the compiler reads of the state
//! machine of a module, and `--emit system`: what its specs are checked on.

use flick_core::project::{
    Descriptions, FoundMachine, KnownSpec, MachineSource, machines, published_machine,
};
use flick_spec::{SEMANTICS, Unsupported};
use serde_json::{Value, json};

use super::Checked;

/// The machine of the module at `index` as JSON; an error when it has none.
pub(super) fn description(checked: &Checked, index: usize) -> Result<String, String> {
    let module = &checked.compilation.modules[index];
    let found: Vec<Value> = (machines(&checked.compilation.modules).iter())
        .filter(|found| found.value.module == module.name)
        .map(|found| match &module.package {
            None => own(checked, found),
            // of a package, what its interface tells
            Some(package) => {
                let published = published_machine(found, &module.interface);
                let closed = published
                    .as_ref()
                    .is_none_or(|machine| machine.model.is_none());
                let mut value = json!(published);
                if closed {
                    value["missing"] = json!(format!(
                        "the rules: `{package}` does not say `publish model` in the block"
                    ));
                }
                value
            }
        })
        .collect();
    shown(&found, || {
        format!("`{}` has no `machine` block", module.name)
    })
}

/// The systems that the specs of the module at `index` are checked on.
pub(super) fn systems(checked: &Checked, index: usize) -> Result<String, String> {
    let module = &checked.compilation.modules[index];
    let code = Descriptions::new(&checked.compilation.modules);
    let machines = code.machines();
    let mut reader = code.reader();
    let specs = code.specs();
    let found: Vec<Value> = (specs.iter())
        .filter(|spec| spec.value.module == module.name)
        .map(|spec| {
            let described = KnownSpec::new(&machines, &mut reader, spec)
                .and_then(|known| known.described(&mut reader, &checked.sources));
            described.map_or_else(
                |why| json!({ "spec": spec.value.named(), "unsupported": place(checked, &why) }),
                |system| json!(system),
            )
        })
        .collect();
    shown(&found, || format!("`{}` has no `spec` block", module.name))
}

fn shown(found: &[Value], none: impl FnOnce() -> String) -> Result<String, String> {
    let shown = match found {
        [] => return Err(none()),
        [one] => serde_json::to_string_pretty(one),
        many => serde_json::to_string_pretty(many),
    };
    shown.map_err(|error| error.to_string())
}

fn place(checked: &Checked, why: &Unsupported) -> Value {
    let at = why.at.0.map(|span| {
        let (line, column) = checked.sources.get(span.file).line_col(span.start);
        json!({ "line": line + 1, "column": column + 1 })
    });
    json!({ "what": why.what, "at": at })
}

fn own(checked: &Checked, found: &FoundMachine) -> Value {
    let place = |why: &Unsupported| place(checked, why);
    match &found.machine {
        Ok(machine) => json!({
            "name": found.value.name,
            "semantics": SEMANTICS,
            "digest": found.digest,
            "graph": machine.graph(&|_| true),
            "source": MachineSource::new(machine, &checked.sources),
            "unsupported": machine.unsupported().map(place),
            "model": machine,
        }),
        Err(why) => json!({ "name": found.value.name, "unsupported": place(why) }),
    }
}
