//! Finding at once which answers of before still stand.

use std::cell::{Cell, RefCell};

use super::engine::{Engine, Reads, Told};
use super::graph::{Gave, State};
use super::{Kind, Query};

/// What a look at a node gives.
enum Look {
    Stands,
    /// Something it reads is another now, or was never known.
    Fails,
    /// This node comes first.
    After(u32),
}

impl<C: ?Sized> Engine<'_, C> {
    /// Marks the answers to `Q` for `keys` whose reads are all as they were,
    /// with one hold of the graph. Requests from many threads would wait for
    /// each other more than they work. What it leaves, a request settles.
    pub(crate) fn settle<'k, Q: Query<C>>(&self, context: &C, keys: impl Iterator<Item = &'k str>) {
        let mut state = self.graph.lock();
        let kind = state.kind(Q::NAME, Q::VERSION);
        let mut fails = vec![false; state.nodes.len()];
        let mut waits = fails.clone();
        for key in keys {
            let Some(id) = state.known(kind, key) else {
                continue;
            };
            // each node with how many of its reads are as they were
            let mut path = vec![(id, 0)];
            while let Some((id, same)) = path.last_mut() {
                let id = *id as usize;
                waits[id] = true;
                match self.look(context, &mut state, &fails, id, same) {
                    Look::After(next) if !waits[next as usize] => path.push((next, 0)),
                    look => {
                        fails[id] = !matches!(look, Look::Stands);
                        waits[id] = false;
                        path.pop();
                    }
                }
            }
        }
    }

    /// Looks at node `id`, of which the first `same` reads are as they were.
    /// Like a request, it looks at no read after the first that is not.
    fn look(
        &self,
        context: &C,
        state: &mut State,
        fails: &[bool],
        id: usize,
        same: &mut usize,
    ) -> Look {
        let revision = self.graph.revision;
        let node = &state.nodes[id];
        let (kind, key) = (node.kind, &node.key);
        let (Some(answer), Some(provider)) = (&node.answer, self.provider(kind)) else {
            return Look::Fails;
        };
        if answer.verified == revision {
            return Look::Stands;
        }
        if answer.outdated || node.running {
            return Look::Fails;
        }
        let mut value = None;
        if provider.kind == Kind::Input {
            let reads = Reads {
                context,
                engine: self,
                stop: None,
                begun: Cell::new(false),
                standing: false,
                of: None,
                seen: RefCell::default(),
            };
            let Ok(made) = (provider.run)(&reads, key, self.values.is_some()) else {
                return Look::Fails;
            };
            let same = match made.told {
                Told::By(now) => now == answer.fingerprint,
                Told::ByComparing => {
                    (node.value.as_ref()).is_some_and(|old| (provider.same)(old, &made.value))
                }
                Told::ByReads => false,
            };
            if !same {
                return Look::Fails;
            }
            value = Some(made.value);
        }
        while let Some(read) = answer.reads.get(*same) {
            let now = state.nodes[read.node as usize].answer.as_ref();
            match now.filter(|now| now.verified == revision) {
                Some(now) if now.fingerprint == read.fingerprint => *same += 1,
                None if !fails[read.node as usize] => return Look::After(read.node),
                _ => return Look::Fails,
            }
        }
        let node = &mut state.nodes[id];
        if value.is_some() {
            node.value = value;
        }
        let answer = node.answer.as_mut().expect("the answer of before");
        (answer.verified, answer.idle) = (revision, 0);
        if provider.kind == Kind::Input {
            let id = u32::try_from(id).expect("a node");
            state.ran(id, None, Gave::Same);
        } else {
            #[cfg(feature = "native-project")]
            state.stands(kind, |stood| &mut stood.confirmed);
        }
        Look::Stands
    }
}
