//! What a collection removes: only what no pinned program needs, and
//! nothing at all while a reader holds a lease or a pinned program does not
//! read.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

use super::action_tests::{action, artifact, lone_collector};
use super::package_tests::TempDir;
use super::program_tests::app_program;
use super::{
    ActionError, CollectError, Collected, Collector, ContentId, ContentStore, DecodeLimits,
    DirectoryHost, ManifestHash, PROGRAM_OUTPUT, ProgramManifest, VerifiedObject, publish_program,
    resolve_program,
};

/// A store that pins two programs which share the package of their entry's
/// library, each with an image recorded for it.
struct Pinned {
    root: TempDir,
    store: ContentStore<DirectoryHost>,
    programs: [ManifestHash; 2],
}

fn image(label: &str) -> VerifiedObject {
    artifact(format!("the image of {label}").as_bytes())
}

fn pinned(label: &str) -> Pinned {
    let checkout = TempDir::new(&format!("{label}-checkout"));
    let root = TempDir::new(label);
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    let programs = ["40", "41"].map(|body| {
        let build = app_program(&checkout.0, body);
        let program = publish_program(&store, &build).expect("published");
        let outputs = BTreeMap::from([
            ("image".to_owned(), image(body)),
            (
                PROGRAM_OUTPUT.to_owned(),
                build.manifest.object().expect("a manifest"),
            ),
        ]);
        (store.publish_action(action(body), &outputs)).expect("recorded");
        program
    });
    Pinned {
        root,
        store,
        programs,
    }
}

impl Pinned {
    fn collector(&self) -> Option<Collector> {
        Collector::new(DirectoryHost::new(&self.root.0)).expect("a store")
    }

    fn collect(&self, unpin: &[ManifestHash]) -> Result<Collected, CollectError> {
        let unpin: BTreeSet<_> = unpin.iter().copied().collect();
        lone_collector(&self.root).collect(&unpin)
    }

    fn restores(&self, program: ManifestHash) -> bool {
        resolve_program(&self.store, program, DecodeLimits::DEFAULT).is_ok()
    }

    fn files(&self) -> Vec<PathBuf> {
        let mut files = self.store.host().object_files().expect("objects");
        files.extend(self.store.host().action_files().expect("records"));
        files.sort();
        files
    }
}

#[test]
fn unpinning_a_program_keeps_all_another_needs() {
    let pinned = pinned("collect-shared");
    let [first, second] = pinned.programs;
    let before = pinned.files();
    let nothing = pinned.collect(&[]).expect("collected");
    assert_eq!(
        nothing.removed.objects, 0,
        "a publication leaves no garbage"
    );
    assert_eq!(nothing.programs.len(), 2);
    assert_eq!(pinned.files(), before);

    let one = pinned.collect(&[first]).expect("collected");
    let programs: Vec<_> = one.programs.iter().map(|(root, _)| *root).collect();
    assert_eq!(programs, [second]);
    assert!(one.removed.objects > 0 && one.removed.bytes > 0);
    assert!(pinned.restores(second) && !pinned.restores(first));
    assert!(pinned.store.resolve_action(action("41")).is_ok());
    assert!(matches!(
        pinned.store.resolve_action(action("40")),
        Err(ActionError::Unrecorded)
    ));
    assert!(matches!(pinned.store.get(image("40").id()), Ok(None)));

    let none = pinned.collect(&[second]).expect("collected");
    assert_eq!(none.kept.objects, 0);
    assert_eq!(pinned.files(), Vec::<PathBuf>::new());
    assert!(matches!(
        pinned.collect(&[second]),
        Err(CollectError::Unpinned(root)) if root == second
    ));
}

/// A reader stops after it reads a manifest: the collector stays out, and
/// every member the manifest names is still there.
#[test]
fn a_reader_keeps_the_members_of_the_manifest_it_read() {
    let pinned = pinned("collect-reader");
    let [first, _] = pinned.programs;
    let reader = ContentStore::new(DirectoryHost::new(&pinned.root.0).leased());
    let object = (reader.get(first.into())).expect("read").expect("a root");
    let manifest = ProgramManifest::from_object(&object, DecodeLimits::DEFAULT).expect("a program");

    assert!(pinned.collector().is_none());
    let closure = manifest.closure(&reader, DecodeLimits::DEFAULT);
    assert!(closure.is_ok(), "{closure:?}");

    drop(reader);
    pinned.collect(&[first]).expect("the last lease is gone");
    assert!(!pinned.restores(first));
}

/// A pinned program that does not read, or a file of another version, stops
/// the collection before it removes anything.
#[test]
fn what_does_not_read_stops_the_collection() {
    let pinned = pinned("collect-damaged");
    let [first, second] = pinned.programs;
    let closure = resolve_program(&pinned.store, second, DecodeLimits::DEFAULT).expect("whole");
    let only_second: Vec<ContentId> = {
        let other = resolve_program(&pinned.store, first, DecodeLimits::DEFAULT).expect("whole");
        (closure.objects.keys().copied())
            .filter(|id| !other.objects.contains_key(id))
            .collect()
    };
    let missing = pinned.store.host().path(only_second[0]);
    let kept = fs::read(&missing).expect("an object");
    fs::remove_file(&missing).expect("removed");
    let before = pinned.files();
    assert!(matches!(
        pinned.collect(&[first]),
        Err(CollectError::Program(root, _)) if root == second
    ));
    assert_eq!(pinned.files(), before);

    fs::write(&missing, kept).expect("back");
    let foreign = missing.with_file_name("ff".repeat(36));
    fs::write(&foreign, b"").expect("a file");
    let before = pinned.files();
    assert!(matches!(
        pinned.collect(&[first]),
        Err(CollectError::Unknown(path)) if path == foreign
    ));
    assert_eq!(pinned.files(), before);
    // the program that does not read is the one to unpin
    fs::remove_file(foreign).expect("removed");
    fs::remove_file(&missing).expect("removed");
    pinned.collect(&[second]).expect("collected");
    assert!(pinned.restores(first));
}
