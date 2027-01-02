//! Seeded edit replay through the editor and build entry points.

use std::collections::BTreeSet;
use std::process::Command;
use std::{env, iter, thread};

use super::*;
use crate::diagnostics::{Diagnostic, codes};
use crate::iface;
use crate::parallel::schedule::scheduled;
use crate::project::TargetOverride;
use crate::source::Span;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Edit {
    Body,
    Signature,
    Export,
    Instance,
    Import,
    Remove,
    Proof,
    Target,
    Resource,
    /// The environment lacks a module.
    Gate,
    ClearCache,
    Undo,
}

#[derive(Clone, Default)]
struct Revision {
    edits: BTreeSet<Edit>,
}

impl Revision {
    fn apply(&mut self, edit: Edit, previous: &mut Vec<Self>) {
        match edit {
            Edit::Undo => {
                if let Some(last) = previous.pop() {
                    *self = last;
                }
            }
            Edit::ClearCache => {}
            _ => {
                previous.push(self.clone());
                if !self.edits.remove(&edit) {
                    self.edits.insert(edit);
                }
            }
        }
    }

    fn sources(&self) -> impl Host {
        let exports = if self.edits.contains(&Edit::Export) {
            "Sized(..)"
        } else {
            "Sized(..), value"
        };
        let ty = if self.edits.contains(&Edit::Signature) {
            "String"
        } else {
            "Int"
        };
        let literal = match (
            self.edits.contains(&Edit::Signature),
            self.edits.contains(&Edit::Body),
        ) {
            (false, false) => "7",
            (false, true) => "9",
            (true, false) => "\"seven\"",
            (true, true) => "\"nine\"",
        };
        let instance = if self.edits.contains(&Edit::Instance) {
            ""
        } else {
            "instance Sized Int =\n  let size n = n\n"
        };
        let base = format!(
            "module A.Base exposing ({exports})\nclass Sized a =\n  size : a -> Int\n{instance}value : {ty}\nlet value = {literal}\n"
        );
        let imports = if self.edits.contains(&Edit::Import) {
            "import A.Base exposing (Sized(..))\nimport A.Other exposing (value)"
        } else {
            "import A.Base exposing (Sized(..), value)"
        };
        let proof = if self.edits.contains(&Edit::Proof) {
            "proof stable where equal 7 7 = refl\n"
        } else {
            ""
        };
        let user = format!(
            "module A.Use exposing (result)\n{imports}\nresult : Int\nlet result = size (value : Int)\n{proof}"
        );
        let mut files = BTreeMap::from([
            (PathBuf::from("/p/src/A/Resource.fl"), "module A.Resource exposing (message)\nimport Pairs exposing (plugin read_file)\nmessage : String\nlet message = read_file \"message.txt\" {}\n".into()),
            (PathBuf::from("/p/src/A/Base.fl"), base),
            (PathBuf::from("/p/src/A/Use.fl"), user),
        ]);
        if !self.edits.contains(&Edit::Remove) {
            let gate = if self.edits.contains(&Edit::Gate) {
                "@when \"go\"\n"
            } else {
                ""
            };
            files.insert(
                "/p/src/A/Other.fl".into(),
                format!("{gate}module A.Other exposing (value)\nvalue : Int\nlet value = 2\n"),
            );
        }
        super::super::plugins_tests::history_host(
            files,
            if self.edits.contains(&Edit::Resource) {
                "changed"
            } else {
                "initial"
            },
        )
    }
}

#[derive(Debug, PartialEq)]
struct Observation {
    diagnostics: Vec<Diagnostic>,
    evidence: BTreeMap<String, BTreeMap<types::Range, Vec<types::Dict>>>,
    modules: BTreeMap<String, ModuleIr>,
    interfaces: BTreeMap<String, String>,
    wire_ir: Vec<u8>,
}

fn observe(
    rev: &Revision,
    host: &dyn Host,
    mode: Mode,
    cache: Option<&mut ModuleCache>,
) -> Observation {
    let mut sources = SourceMap::default();
    let mut project = library(&mut sources);
    project.config.dependencies.push(Dependency {
        name: "pairs".into(),
        source: Source::Path("../pairs".into()),
        span: Span::new(project.config_file, 0, 0),
    });
    project
        .config
        .plugins
        .entry("pairs".into())
        .or_default()
        .fs_read
        .push("message.txt".into());
    project.config.build.target = Some("js".into());
    let target = TargetOverride {
        rt: Some(!rev.edits.contains(&Edit::Target)),
        ..Default::default()
    };
    let roots = ["/p/src/A/Resource.fl".into(), "/p/src/A/Use.fl".into()];
    let out = super::super::run_in(
        host,
        &mut sources,
        Some(&project),
        &roots,
        mode,
        cache,
        None,
        Some(&target),
    );
    let evidence = out
        .analyzed
        .into_iter()
        .map(|m| {
            (
                m.name,
                m.typing
                    .dicts
                    .iter()
                    .map(|(pos, ds)| (*pos, ds.clone()))
                    .collect(),
            )
        })
        .collect();
    let mut modules = BTreeMap::new();
    let mut interfaces = BTreeMap::new();
    // A cached editor analysis keeps the typing evidence and can skip lowering.
    for m in out
        .compilation
        .modules
        .into_iter()
        .filter(|_| mode == Mode::Compile)
    {
        interfaces.insert(
            m.name.clone(),
            iface::write(&m.interface).expect("publishable compiled interface"),
        );
        modules.insert(m.name, m.ir);
    }
    let wire_ir = flick_ir::Program::new(
        crate::VERSION,
        modules.values().map(|m| (**m).clone()).collect(),
        ir::lang_items(),
        &|id| sources.get(id).path.clone(),
    )
    .to_cbor();
    Observation {
        diagnostics: out.diagnostics,
        evidence,
        modules,
        interfaces,
        wire_ir,
    }
}

/// What a run with a cache says otherwise than one without.
fn difference(warm: &Observation, cold: &Observation) -> Option<&'static str> {
    [
        (
            warm.diagnostics == cold.diagnostics,
            "diagnostics, spans or fixes",
        ),
        (warm.evidence == cold.evidence, "selected dictionaries"),
        (warm.modules == cold.modules, "lowered IR"),
        (warm.interfaces == cold.interfaces, "published interfaces"),
        (warm.wire_ir == cold.wire_ir, "portable IR artifact"),
    ]
    .into_iter()
    .find_map(|(same, what)| (!same).then_some(what))
}

/// The first of `edits` after which a run that keeps its cache in memory, or
/// one that starts from what earlier processes saved, differs from a run
/// without a cache. Those with one check their modules in the order that
/// `schedule` chooses, if any.
fn first_difference(
    edits: &[Edit],
    stale: bool,
    schedule: Option<u64>,
) -> Option<(usize, &'static str)> {
    let mut current = Revision::default();
    let mut previous = Vec::new();
    let mut saved = Saved::default();
    let mut caches = [ModuleCache::default(), ModuleCache::default()];
    for cache in &mut caches {
        if stale {
            cache.shown = Shown::Unrecorded;
        }
    }
    for (step, edit) in iter::once(None)
        .chain(edits.iter().copied().map(Some))
        .enumerate()
    {
        if let Some(edit) = edit {
            current.apply(edit, &mut previous);
            if edit == Edit::ClearCache {
                caches = [ModuleCache::default(), ModuleCache::default()];
                saved = Saved::default();
            }
        }
        let host = current.sources();
        for (mode, cache) in [Mode::Analyze, Mode::Compile].into_iter().zip(&mut caches) {
            let cold = observe(&current, &host, mode, None);
            if step == 0 {
                assert!(cold.diagnostics.is_empty(), "{:?}", cold.diagnostics);
                if mode == Mode::Analyze {
                    assert!(cold.evidence["A.Use"].values().flatten().any(|d| matches!(d, types::Dict::Instance { module, name, .. } if module == "A.Base" && name.contains("Sized"))));
                } else {
                    assert!(ir::print(&cold.modules["A.Base"]).contains('7'));
                    assert!(ir::print(&cold.modules["A.Resource"]).contains("\"initial\""));
                }
            }
            let warm = scheduled(schedule, || observe(&current, &host, mode, Some(cache)));
            if let Some(what) = difference(&warm, &cold) {
                return Some((step, what));
            }
        }
        // a check and then a build of it, each a process of its own
        for mode in [Mode::Check, Mode::Compile] {
            let mut process = ModuleCache::of_process("one", &saved);
            let warm = scheduled(schedule, || {
                observe(&current, &host, mode, Some(&mut process))
            });
            let cold = observe(&current, &host, mode, None);
            if let Some(what) = difference(&warm, &cold) {
                return Some((step, what));
            }
        }
    }
    None
}

fn history(mut seed: u64) -> Vec<Edit> {
    let mut edits = vec![
        Edit::Body,
        Edit::Signature,
        Edit::Export,
        Edit::Instance,
        Edit::Import,
        Edit::Remove,
        Edit::Proof,
        Edit::Target,
        Edit::Resource,
        Edit::Gate,
        Edit::ClearCache,
    ];
    for i in (1..edits.len()).rev() {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        let j = ((seed >> 32) as usize) % (i + 1);
        edits.swap(i, j);
    }
    edits.extend(iter::repeat_n(Edit::Undo, edits.len() - 1));
    edits
}

#[test]
fn seeded_edits_match_independent_analysis_and_build_after_every_step() {
    for seed in [42, 1451, 1502] {
        let edits = history(seed);
        for schedule in [None, Some(seed), Some(seed + 1)] {
            assert_eq!(
                first_difference(&edits, false, schedule),
                None,
                "seed {seed}, schedule {schedule:?}: {edits:?}"
            );
        }
    }
}

/// A module that leads to one the environment lacks, and the way back.
#[test]
fn a_gate_that_opens_and_closes_matches_independent_runs() {
    let edits = [
        Edit::Import,
        Edit::Gate,
        Edit::Body,
        Edit::Gate,
        Edit::Undo,
        Edit::Import,
    ];
    let gated = Revision {
        edits: BTreeSet::from([Edit::Import, Edit::Gate]),
    };
    let said = observe(&gated, &gated.sources(), Mode::Check, None).diagnostics;
    assert!(said.iter().any(|d| d.code == codes::P064), "{said:?}");
    assert_eq!(first_difference(&edits, false, None), None);
}

#[test]
fn a_stale_import_shrinks_to_one_replayable_edit() {
    const REPLAY: &str = "FLICK_TEST_STALE_IMPORT_REPLAY";
    if env::var(REPLAY).as_deref() == Ok("signature") {
        assert_eq!(
            first_difference(&[Edit::Signature], true, None),
            Some((1, "diagnostics, spans or fixes"))
        );
        return;
    }
    let mut edits = vec![Edit::Body, Edit::Signature, Edit::Target];
    let (step, what) = first_difference(&edits, true, None).expect("stale importer diverges");
    assert_eq!((step, what), (2, "diagnostics, spans or fixes"));
    edits.truncate(step);
    for i in (0..edits.len()).rev() {
        let mut shorter = edits.clone();
        shorter.remove(i);
        if first_difference(&shorter, true, None).is_some() {
            edits = shorter;
        }
    }
    assert_eq!(edits, [Edit::Signature]);
    assert_eq!(first_difference(&edits, false, None), None);
    let current = thread::current();
    let replay = Command::new(env::current_exe().expect("test program"))
        .args(["--exact", current.name().expect("test name")])
        .env(REPLAY, "signature")
        .output()
        .expect("fresh replay process");
    assert!(
        replay.status.success() && String::from_utf8_lossy(&replay.stdout).contains("1 passed"),
        "{replay:?}"
    );
}
