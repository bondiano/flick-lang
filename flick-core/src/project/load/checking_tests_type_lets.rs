// An exported `type let` whose answer comes from a private helper: a
// consumer checks the same from the provider's sources as from its saved
// package alone, cannot name the helper, and sees a new answer, and a new
// fingerprint of the provider, when only the helper changes.

const FLAGS: &str = "\
module Lib.Flags exposing (Truth(..), Verdict(..), Flag)
kind Truth = Yes | No
type Verdict (v : Truth) = Verdict
type Helper : Truth -> Truth
type let Helper t = if t then No else Yes
type Flag : Truth
type let Flag = Helper Yes
";

const AGREES: &str = "\
module App.Root exposing (agree)
import Lib.Flags exposing (Truth(..), Verdict(..), Flag)
agree : Verdict Flag -> Verdict No
let agree v = v
";

#[test]
fn a_saved_type_let_package_checks_as_its_sources() {
    use crate::project::{CachedModule, PackageCache, compile_with};
    use crate::source::Span;

    let mut host = Memory(BTreeMap::from([
        (
            PathBuf::from("/lib/flick.toml"),
            "schema-version = 1\n[project]\nkind = \"lib\"\n".into(),
        ),
        (PathBuf::from("/lib/src/Lib/Flags.fl"), FLAGS.into()),
        (PathBuf::from("/p/src/App/Root.fl"), AGREES.into()),
    ]));
    let mut sources = SourceMap::default();
    let mut project = library(&mut sources);
    project.config.dependencies.push(Dependency {
        name: "lib".into(),
        source: Source::Path("../lib".into()),
        span: Span::new(project.config_file, 0, 0),
    });
    let identity = |_: &str, _: &Path, _: Option<&str>| Some("immutable-flags-pkg-v1".to_owned());
    let empty = PackageCache {
        salt: "flags",
        identity: &identity,
        saved: &|_| None,
    };
    let roots = [PathBuf::from("/p/src/App/Root.fl")];
    let mut check = |host: &Memory, cache: &PackageCache| {
        compile_with(host, &mut sources, Some(&project), &roots, Some(cache), None, None)
    };
    let (diagnostics, _, fresh) = check(&host, &empty);
    assert!(diagnostics.is_empty(), "from sources: {diagnostics:?}");
    let saved: BTreeMap<_, Vec<CachedModule>> = fresh
        .into_iter()
        .map(|package| {
            let json = serde_json::to_vec(&package.modules).expect("package serializes");
            (package.key, serde_json::from_slice(&json).expect("round trips"))
        })
        .collect();
    host.0.retain(|path, _| !path.starts_with("/lib/src"));
    let cache = PackageCache {
        salt: "flags",
        identity: &identity,
        saved: &|key| saved.get(key).cloned(),
    };
    let (diagnostics, _, _) = check(&host, &cache);
    assert!(diagnostics.is_empty(), "from the saved package: {diagnostics:?}");
    // the helper travels with `Flag`, but its name stays private
    host.0.insert(
        PathBuf::from("/p/src/App/Root.fl"),
        AGREES.replace("Flag)", "Flag, Helper)"),
    );
    let (diagnostics, _, _) = check(&host, &cache);
    assert!(
        diagnostics.iter().any(|d| d.message.contains("Helper")),
        "a source reference to the helper fails: {diagnostics:?}"
    );
}

#[test]
fn a_changed_helper_changes_the_answer_and_the_fingerprint() {
    use crate::diagnostics::codes;
    use crate::iface;
    use crate::project::{ModuleCache, compile_with};

    let base = "module Lib.Base exposing (Base)\ntype Base = Base Int\n";
    let mut host = Memory(BTreeMap::from([
        (PathBuf::from("/p/src/Lib/Flags.fl"), FLAGS.into()),
        (PathBuf::from("/p/src/Lib/Base.fl"), base.into()),
        (PathBuf::from("/p/src/App/Root.fl"), AGREES.into()),
    ]));
    let roots = [
        PathBuf::from("/p/src/Lib/Flags.fl"),
        PathBuf::from("/p/src/Lib/Base.fl"),
        PathBuf::from("/p/src/App/Root.fl"),
    ];
    let mut sources = SourceMap::default();
    let project = library(&mut sources);
    let mut modules = ModuleCache::default();
    let mut check = |host: &Memory, cached: bool| {
        let (diagnostics, compiled, _) = compile_with(
            host,
            &mut sources,
            Some(&project),
            &roots,
            None,
            None,
            cached.then_some(&mut modules),
        );
        let print = |name: &str| {
            let module = compiled.modules.iter().find(|m| m.name == name);
            module.map(|m| iface::fingerprint(&m.interface).expect("a fingerprint"))
        };
        (diagnostics, print("Lib.Flags"), print("Lib.Base"))
    };
    let (diagnostics, flags, base_print) = check(&host, true);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    // only the private helper changes: `Flag` is `Yes` now
    host.0.insert(
        PathBuf::from("/p/src/Lib/Flags.fl"),
        FLAGS.replace("if t then No else Yes", "t"),
    );
    let (diagnostics, ..) = check(&host, true);
    assert!(
        diagnostics.iter().any(|d| d.code == codes::T003),
        "the cached consumer's old answer is refused: {diagnostics:?}"
    );
    // the consumer that agrees with the new answer compiles again
    host.0.insert(
        PathBuf::from("/p/src/App/Root.fl"),
        AGREES.replace("Verdict No", "Verdict Yes"),
    );
    let (diagnostics, changed, base_again) = check(&host, false);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert!(flags.is_some() && changed != flags, "the provider's fingerprint changes");
    assert!(base_print.is_some());
    assert_eq!(base_again, base_print, "an unchanged module keeps its fingerprint");
}
