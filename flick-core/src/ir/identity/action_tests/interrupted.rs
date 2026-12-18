//! A publication cut short at any write leaves the earlier complete result
//! or a miss, and the next complete publication answers.

use std::cell::Cell;
use std::io;

use super::{action, bytes, outputs};
use crate::ir::identity::{
    ActionError, ActionHost, ActionKey, ActionPart, ContentId, ContentStore, MemoryHost,
    StoreError, StoreHost,
};

/// A memory host whose writes fail from the `fail_at`-th one on, as a
/// process killed there would stop writing.
struct Interrupted {
    host: MemoryHost,
    writes: Cell<usize>,
    fail_at: Cell<usize>,
}

impl Interrupted {
    fn new() -> Self {
        Self {
            host: MemoryHost::default(),
            writes: Cell::new(0),
            fail_at: Cell::new(usize::MAX),
        }
    }

    /// Fails the `n`-th write from now and every one after it.
    fn cut(&self, n: usize) {
        self.writes.set(0);
        self.fail_at.set(n);
    }

    fn heal(&self) {
        self.fail_at.set(usize::MAX);
    }

    fn written(&self) -> io::Result<()> {
        let n = self.writes.get();
        self.writes.set(n + 1);
        if n >= self.fail_at.get() {
            Err(io::Error::other("killed"))
        } else {
            Ok(())
        }
    }
}

impl StoreHost for Interrupted {
    fn contains(&self, id: ContentId) -> io::Result<bool> {
        self.host.contains(id)
    }

    fn read(&self, id: ContentId) -> io::Result<Option<Vec<u8>>> {
        self.host.read(id)
    }

    fn write(&self, id: ContentId, bytes: &[u8]) -> io::Result<()> {
        self.written()?;
        self.host.write(id, bytes)
    }
}

impl ActionHost for Interrupted {
    fn read_action(&self, action: ActionKey) -> io::Result<Option<Vec<u8>>> {
        self.host.read_action(action)
    }

    fn write_action(&self, action: ActionKey, record: &[u8]) -> io::Result<()> {
        self.written()?;
        self.host.write_action(action, record)
    }
}

#[test]
fn an_interrupted_publication_leaves_the_earlier_result_or_a_miss() {
    let first = outputs(&[("a.js", b"a1"), ("b.js", b"b1"), ("c.js", b"c1")]);
    let second = outputs(&[("a.js", b"a2"), ("b.js", b"b2"), ("c.js", b"c2")]);
    // three outputs, the manifest and the record
    let writes = second.len() + 2;
    for cut in 0..writes {
        // a first publication cut short is a miss
        let store = ContentStore::new(Interrupted::new());
        let build = action("build");
        store.host().cut(cut);
        assert!(store.publish_action(build, &first).is_err(), "cut at {cut}");
        assert!(
            matches!(store.resolve_action(build), Err(ActionError::Unrecorded)),
            "cut at {cut}: a miss"
        );

        // a republication cut short leaves the earlier complete result
        store.host().heal();
        store.publish_action(build, &first).expect("published");
        store.host().cut(cut);
        let failed = store.publish_action(build, &second).expect_err("cut short");
        let part = match second.keys().nth(cut) {
            Some(name) => ActionPart::Output(name.clone()),
            None if cut == second.len() => ActionPart::Manifest,
            None => ActionPart::Record,
        };
        assert!(
            matches!(&failed, ActionError::Store(at, StoreError::Io(_)) if *at == part),
            "cut at {cut}: {failed}"
        );
        let hit = store.resolve_action(build).expect("the earlier result");
        assert_eq!(bytes(&hit.outputs), bytes(&first), "cut at {cut}");

        // the next complete publication answers
        store.host().heal();
        store.publish_action(build, &second).expect("published");
        let hit = store.resolve_action(build).expect("the new result");
        assert_eq!(bytes(&hit.outputs), bytes(&second), "cut at {cut}");
    }
}
