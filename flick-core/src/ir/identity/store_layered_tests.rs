//! A local host in front of an in-memory remote: the cases of every host,
//! then a fetch kept locally, bad answers, refusals, outages and uploads.

use std::cell::{Cell, RefCell};
use std::io;
use std::rc::Rc;

use super::store_conformance::{conformance, interface_id, type_frame, type_id, type_object};
use super::{
    ContentId, ContentStore, InterfaceHash, LayeredHost, MemoryHost, StoreHost, VerifiedObject,
};

/// How the remote answers.
#[derive(Clone, Default)]
enum Mode {
    /// From the objects it keeps.
    #[default]
    Serve,
    /// These bytes to every read.
    Bytes(Vec<u8>),
    /// This failure to everything.
    Fail(io::ErrorKind),
}

/// A remote in memory that counts what it is asked; clones share it.
#[derive(Clone, Default)]
struct Remote(Rc<State>);

#[derive(Default)]
struct State {
    objects: MemoryHost,
    mode: RefCell<Mode>,
    asked: Cell<usize>,
}

impl Remote {
    fn set(&self, mode: Mode) {
        *self.0.mode.borrow_mut() = mode;
    }

    fn asked(&self) -> usize {
        self.0.asked.get()
    }

    fn keeps(&self, id: ContentId) -> bool {
        self.0.objects.contains(id).expect("memory")
    }

    fn answer<T>(&self, serve: impl FnOnce(&MemoryHost) -> io::Result<T>) -> io::Result<T> {
        self.0.asked.set(self.asked() + 1);
        match &*self.0.mode.borrow() {
            Mode::Fail(kind) => Err((*kind).into()),
            _ => serve(&self.0.objects),
        }
    }
}

impl StoreHost for Remote {
    fn contains(&self, id: ContentId) -> io::Result<bool> {
        self.answer(|objects| objects.contains(id))
    }

    fn read(&self, id: ContentId) -> io::Result<Option<Vec<u8>>> {
        let bytes = match &*self.0.mode.borrow() {
            Mode::Bytes(bytes) => Some(bytes.clone()),
            _ => None,
        };
        self.answer(|objects| bytes.map_or_else(|| objects.read(id), |bytes| Ok(Some(bytes))))
    }

    fn write(&self, id: ContentId, bytes: &[u8]) -> io::Result<()> {
        self.answer(|objects| objects.write(id, bytes))
    }
}

/// A local host that cannot keep anything, like a read-only directory.
#[derive(Default)]
struct ReadOnly;

impl StoreHost for ReadOnly {
    fn contains(&self, _: ContentId) -> io::Result<bool> {
        Ok(false)
    }

    fn read(&self, _: ContentId) -> io::Result<Option<Vec<u8>>> {
        Ok(None)
    }

    fn write(&self, _: ContentId, _: &[u8]) -> io::Result<()> {
        Err(io::ErrorKind::PermissionDenied.into())
    }
}

fn layered<L: StoreHost + Default>(
    remote: &Remote,
    upload: &[&str],
) -> ContentStore<LayeredHost<L, Remote>> {
    let upload = upload.iter().map(|kind| (*kind).to_owned()).collect();
    ContentStore::new(LayeredHost::new(L::default(), Some(remote.clone()), upload))
}

#[test]
fn a_layered_host_meets_the_conformance_cases() {
    conformance(|| LayeredHost::new(MemoryHost::default(), Some(Remote::default()), Vec::new()));
    conformance(|| LayeredHost::new(MemoryHost::default(), None::<Remote>, Vec::new()));
}

#[test]
fn a_missing_object_is_fetched_once_then_served_locally() {
    let remote = Remote::default();
    let object = type_object(b"fetched");
    remote
        .0
        .objects
        .write(object.id(), object.bytes())
        .expect("memory");
    let store = layered::<MemoryHost>(&remote, &[]);

    assert_eq!(store.get(object.id()).ok().flatten(), Some(object.clone()));
    assert_eq!(remote.asked(), 1);
    assert!(store.host().local().contains(object.id()).expect("memory"));

    remote.set(Mode::Fail(io::ErrorKind::ConnectionRefused));
    assert_eq!(store.get(object.id()).ok().flatten(), Some(object));
    assert_eq!(remote.asked(), 1, "the kept object needs no remote");
}

#[test]
fn bad_remote_bytes_stay_a_miss_until_the_object_arrives() {
    let object = type_object(b"wanted");
    let id = object.id();
    let bytes = object.bytes();
    let mut flipped = bytes.to_vec();
    flipped[bytes.len() - 1] ^= 1;
    let answers = [
        ("truncated", id, bytes[..bytes.len() / 2].to_vec()),
        ("flipped", id, flipped),
        ("another object", id, type_object(b"other").bytes().to_vec()),
        ("another kind", interface_id(bytes), bytes.to_vec()),
        (
            "another schema",
            type_id(&type_frame(2, b"wanted")),
            type_frame(2, b"wanted"),
        ),
    ];
    for (case, id, answer) in answers {
        let remote = Remote::default();
        remote.set(Mode::Bytes(answer));
        let store = layered::<MemoryHost>(&remote, &[]);
        for _ in 0..2 {
            assert!(matches!(store.get(id), Ok(None)), "{case}: a miss");
        }
        assert_eq!(remote.asked(), 2, "{case}: no miss is remembered");
        assert!(
            !store.host().local().contains(id).expect("memory"),
            "{case}: kept"
        );
    }

    let remote = Remote::default();
    remote.set(Mode::Bytes(bytes[1..].to_vec()));
    let store = layered::<MemoryHost>(&remote, &[]);
    assert!(matches!(store.get(id), Ok(None)));
    remote.set(Mode::Serve);
    remote.0.objects.write(id, bytes).expect("memory");
    assert_eq!(store.get(id).ok().flatten(), Some(object));
}

#[test]
fn an_unreachable_remote_is_asked_once() {
    let object = type_object(b"local");
    for kind in [
        io::ErrorKind::ConnectionRefused,
        io::ErrorKind::TimedOut,
        io::ErrorKind::Other,
    ] {
        let remote = Remote::default();
        remote.set(Mode::Fail(kind));
        let store = layered::<MemoryHost>(&remote, &["type"]);
        assert!(matches!(store.get(type_object(b"a").id()), Ok(None)));
        assert!(matches!(store.get(type_object(b"b").id()), Ok(None)));
        assert_eq!(store.put(&object).ok(), Some(object.id()), "{kind}");
        assert_eq!(store.get(object.id()).ok().flatten(), Some(object.clone()));
        assert_eq!(remote.asked(), 1, "{kind}: the remote is off");
    }
}

#[test]
fn a_refused_object_misses_alone() {
    let object = type_object(b"allowed");
    for kind in [io::ErrorKind::PermissionDenied, io::ErrorKind::InvalidData] {
        let remote = Remote::default();
        remote
            .0
            .objects
            .write(object.id(), object.bytes())
            .expect("memory");
        remote.set(Mode::Fail(kind));
        let store = layered::<MemoryHost>(&remote, &[]);
        assert!(matches!(store.get(object.id()), Ok(None)), "{kind}");
        remote.set(Mode::Serve);
        assert_eq!(store.get(object.id()).ok().flatten(), Some(object.clone()));
        assert_eq!(remote.asked(), 2, "{kind}: the remote stays on");
    }
}

#[test]
fn puts_reach_the_remote_only_for_the_listed_kinds() {
    let shared = type_object(b"shared");
    let private =
        VerifiedObject::from_payload(InterfaceHash::from_payload(b"private").into(), b"private")
            .expect("an interface object");

    let remote = Remote::default();
    let store = layered::<MemoryHost>(&remote, &["type"]);
    assert_eq!(store.put(&shared).ok(), Some(shared.id()));
    assert!(remote.keeps(shared.id()));
    assert_eq!(remote.asked(), 2, "a lookup, then the upload");
    assert_eq!(store.put(&shared).ok(), Some(shared.id()));
    assert_eq!(remote.asked(), 3, "a kept object is not sent again");
    assert_eq!(store.put(&private).ok(), Some(private.id()));
    assert_eq!(remote.asked(), 3, "an unlisted kind is never named");
    assert!(!remote.keeps(private.id()));

    let quiet = Remote::default();
    let store = layered::<MemoryHost>(&quiet, &[]);
    assert_eq!(store.put(&shared).ok(), Some(shared.id()));
    assert_eq!(quiet.asked(), 0, "no listed kind, no request");
}

#[test]
fn a_local_store_that_cannot_keep_it_still_serves_the_object() {
    let remote = Remote::default();
    let object = type_object(b"read-only");
    remote
        .0
        .objects
        .write(object.id(), object.bytes())
        .expect("memory");
    let store = layered::<ReadOnly>(&remote, &[]);
    for asked in 1..=2 {
        assert_eq!(store.get(object.id()).ok().flatten(), Some(object.clone()));
        assert_eq!(remote.asked(), asked);
    }
}

/// The layering reaches storage and the network only through its hosts.
#[test]
fn the_layered_source_names_no_file_socket_or_process() {
    let source = include_str!("store_layered.rs");
    for io in ["std::fs", "std::net", "std::process"] {
        assert!(!source.contains(io), "store_layered.rs names {io}");
    }
}
