//! An interface that a host kept, decoded when something looks into it: of
//! most modules a build asks nothing beyond a few facts.

use std::fmt;
use std::ops::Deref;
use std::sync::{Arc, OnceLock};

use crate::iface::Interface;

/// An interface, shared by all who hold it.
#[derive(Clone)]
pub struct KeptInterface(Arc<Held>);

struct Held {
    at_hand: OnceLock<Arc<Interface>>,
    /// The bytes that hold it as JSON, and where they do.
    #[cfg(feature = "native-project")]
    saved: Option<(Arc<Vec<u8>>, std::ops::Range<usize>)>,
}

impl KeptInterface {
    /// The interface in the `range` of `bytes`, which are as this compiler
    /// wrote them.
    #[cfg(feature = "native-project")]
    pub(crate) fn saved(bytes: Arc<Vec<u8>>, range: std::ops::Range<usize>) -> Self {
        Self(Arc::new(Held {
            at_hand: OnceLock::new(),
            saved: Some((bytes, range)),
        }))
    }

    pub fn shared(&self) -> &Arc<Interface> {
        #[cfg(feature = "native-project")]
        if let Some((bytes, range)) = &self.0.saved {
            let read = || serde_json::from_slice(&bytes[range.clone()]);
            return (self.0.at_hand)
                .get_or_init(|| read().expect("the interface this compiler kept"));
        }
        self.0.at_hand.get().expect("an interface at hand")
    }

    /// Whether `name` can be in it: the text of a kept one tells without
    /// being decoded.
    pub fn may_mention(&self, name: &str) -> bool {
        #[cfg(feature = "native-project")]
        if let Some((bytes, range)) = &self.0.saved {
            return str::from_utf8(&bytes[range.clone()]).is_ok_and(|text| text.contains(name));
        }
        let _ = name;
        true
    }

    /// Whether both are one interface in memory.
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl From<Arc<Interface>> for KeptInterface {
    fn from(interface: Arc<Interface>) -> Self {
        Self(Arc::new(Held {
            at_hand: OnceLock::from(interface),
            #[cfg(feature = "native-project")]
            saved: None,
        }))
    }
}

impl Deref for KeptInterface {
    type Target = Interface;

    fn deref(&self) -> &Interface {
        self.shared()
    }
}

impl AsRef<Interface> for KeptInterface {
    fn as_ref(&self) -> &Interface {
        self
    }
}

impl PartialEq for KeptInterface {
    fn eq(&self, other: &Self) -> bool {
        self.ptr_eq(other) || **self == **other
    }
}

impl fmt::Debug for KeptInterface {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        (**self).fmt(f)
    }
}
