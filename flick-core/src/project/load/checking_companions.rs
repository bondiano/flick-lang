// A test companion `App.Users$test` sees all that `App.Users` declares: the
// checking of a module whose companion is loaded keeps that private view,
// which the companion reads in place of the module's public interface.

/// What a test companion sees of its module: its exports and every other
/// top-level declaration, constructors of exported types included.
fn private_view(output: &Output) -> Interface {
    let mut view = (*output.exported).clone();
    for export in &output.declarations.exports {
        if !view.exports.iter().any(|e| e.entity == export.entity) {
            view.exports.push(export.clone());
        }
    }
    view.hidden.clear();
    view
}

/// The modules of which the run needs the private view: those with a loaded
/// test companion, and those a REPL phrase works inside.
fn viewed(modules: &[Loaded], repl: &BTreeMap<String, String>) -> HashSet<String> {
    (modules.iter())
        .filter(|_| COMPANIONS)
        .filter_map(|module| companion_of(&module.name))
        .map(str::to_owned)
        .chain(repl.values().cloned())
        .collect()
}
