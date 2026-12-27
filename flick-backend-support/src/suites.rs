//! The test suites a build runs, one of each test module, and what the
//! internal names of modules add to their paths.

/// Ends the internal name of a module that has the path of an official one,
/// or of one of the language, and belongs to another package: `App__own` for
/// a project's `App` beside std's.
pub const OWN: &str = "__own";

/// The path in its package of the module `name`, an internal name whose path
/// `official` has too: `App` of `App__own`, `App.Sub` of `App__own.Sub`.
pub fn own_path(name: &str, official: impl Fn(&str) -> bool) -> Option<String> {
    let (path, rest) = name.split_once(OWN)?;
    let whole = rest.is_empty() || rest.starts_with(['.', '$']);
    (whole && official(path)).then(|| format!("{path}{rest}"))
}

/// What the internal name of a test companion adds to its module's: a
/// companion `src/App/Users.test.fl` declares `module App.Users`, and is
/// checked and built as `App.Users$test`, a name no source can write, so no
/// module imports it.
pub const COMPANION: &str = "$test";

/// The module whose test companion `name`, an internal module name, is.
pub fn companion_of(name: &str) -> Option<&str> {
    name.strip_suffix(COMPANION)
}

/// The name the cases of the suite of `module` are shown under: those of a
/// test companion under its module's.
pub fn suite_name(module: &str) -> &str {
    let module = companion_of(module).unwrap_or(module);
    module.strip_suffix(OWN).unwrap_or(module)
}
