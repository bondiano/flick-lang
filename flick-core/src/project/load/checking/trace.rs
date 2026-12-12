//! An ordered record of lookups made during one module check. Repeated reads
//! of the same view in an immutable snapshot have the same value.

use std::cell::RefCell;

#[cfg(feature = "native-project")]
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "native-project", derive(Serialize, Deserialize))]
pub(super) enum View {
    Visible,
    Raw,
}

#[derive(Clone)]
#[cfg_attr(feature = "native-project", derive(Serialize, Deserialize))]
pub(super) struct Lookup {
    pub(super) view: View,
    pub(super) module: String,
}

#[derive(Default)]
pub(super) struct Recorder(RefCell<Vec<Lookup>>);

impl Recorder {
    pub(super) fn record(&self, view: View, module: &str) {
        let mut keys = self.0.borrow_mut();
        if !keys
            .iter()
            .any(|key| key.view == view && key.module == module)
        {
            keys.push(Lookup {
                view,
                module: module.to_owned(),
            });
        }
    }

    pub(super) fn observe<T>(
        &self,
        mut read: impl FnMut(&Lookup) -> Option<T>,
    ) -> Option<Trace<T>> {
        self.0
            .borrow()
            .iter()
            .map(|key| Some((key.clone(), read(key)?)))
            .collect::<Option<_>>()
            .map(Trace)
    }
}

/// A declared import is already validated by the key. An additional lookup
/// (e.g. a type-support owner) can return a view or observe that it is absent.
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(feature = "native-project", derive(Serialize, Deserialize))]
pub(super) enum Observation<T> {
    Declared,
    Absent,
    Value(T),
}

#[derive(Clone)]
#[cfg_attr(feature = "native-project", derive(Serialize, Deserialize))]
pub(super) struct Trace<T>(Vec<(Lookup, T)>);

impl<T: PartialEq> Trace<T> {
    pub(super) fn valid(&self, mut read: impl FnMut(&Lookup) -> Option<T>) -> bool {
        self.0
            .iter()
            .all(|(key, expected)| read(key).as_ref() == Some(expected))
    }
}

impl super::Checking<'_> {
    pub(super) fn observe<T>(
        &self,
        loaded: &super::Loaded,
        interfaces: &[Option<super::Interface>],
        key: &Lookup,
        value: impl FnOnce(&super::Interface) -> Option<T>,
    ) -> Option<Observation<T>> {
        // The enclosing key has compared the selected source/configuration
        // and each explicit import. Do not compare a value projection again
        // against a broader view of the same interface.
        if key.view == View::Visible
            && loaded
                .syntax
                .imports
                .iter()
                .chain(&loaded.syntax.inline_imports)
                .chain(&loaded.syntax.implicit)
                .any(|i| i.module == key.module)
        {
            return Some(Observation::Declared);
        }
        let interface = match key.view {
            View::Visible => self.visible_interface(loaded, interfaces, &key.module),
            View::Raw => self.raw_interface(interfaces, &key.module),
        };
        match interface {
            None => Some(Observation::Absent),
            Some(interface) => value(interface).map(Observation::Value),
        }
    }
}

#[cfg(all(test, feature = "native-project"))]
mod tests {
    use super::{Lookup, Recorder, Trace, View};

    #[test]
    fn validating_stops_at_the_guard_and_rechecking_replaces_all_branch_reads() {
        let run = |flag: u8, value: u8| {
            let recorder = Recorder::default();
            let selected = if flag == 0 { "A" } else { "B" };
            for module in ["flag", selected, selected] {
                recorder.record(View::Visible, module);
            }
            recorder.record(View::Raw, selected);
            let trace = recorder
                .observe(|key| Some(if key.module == "flag" { flag } else { value }))
                .expect("readable snapshot");
            let bytes = serde_json::to_vec(&trace).expect("serializable trace");
            serde_json::from_slice::<Trace<u8>>(&bytes).expect("stored trace")
        };
        let before = run(0, 3);
        assert!(!before.valid(|key| {
            assert_eq!(key.module, "flag", "validation read the deleted branch");
            Some(1)
        }));
        let after = run(1, 8);
        let mut order = Vec::new();
        assert!(after.valid(|key: &Lookup| {
            order.push((key.module.clone(), key.view == View::Raw));
            match key.module.as_str() {
                "flag" => Some(1),
                "B" => Some(8),
                _ => panic!("read obsolete branch {}", key.module),
            }
        }));
        assert_eq!(
            order,
            [
                ("flag".into(), false),
                ("B".into(), false),
                ("B".into(), true)
            ]
        );
        assert!(!after.valid(|key| Some(if key.module == "flag" { 1 } else { 9 })));
    }
}
