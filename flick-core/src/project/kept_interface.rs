//! An interface that a host kept, decoded when something looks into it: of
//! most modules a build asks nothing beyond the names of their exports.

use std::fmt;
use std::ops::Deref;
#[cfg(feature = "native-project")]
use std::ops::Range;
use std::sync::{Arc, OnceLock};

use crate::iface::Interface;
#[cfg(feature = "native-project")]
use crate::project::deep_json;

/// An interface, shared by all who hold it. Code that looks into it sees the
/// [`Interface`] itself.
#[derive(Clone)]
pub struct KeptInterface(Arc<Held>);

struct Held {
    at_hand: OnceLock<Arc<Interface>>,
    #[cfg(feature = "native-project")]
    saved: Option<Saved>,
}

/// An interface as this compiler wrote it.
#[cfg(feature = "native-project")]
struct Saved {
    bytes: Arc<Vec<u8>>,
    /// The JSON of the interface in them.
    json: Range<usize>,
    outline: Option<Box<Interface>>,
}

#[cfg(feature = "native-project")]
impl Saved {
    fn json(&self) -> &[u8] {
        &self.bytes[self.json.clone()]
    }
}

impl KeptInterface {
    pub fn shared(&self) -> &Arc<Interface> {
        #[cfg(feature = "native-project")]
        if let Some(saved) = &self.0.saved {
            let read = || deep_json::read(saved.json());
            return (self.0.at_hand)
                .get_or_init(|| read().expect("the interface this compiler kept"));
        }
        self.0.at_hand.get().expect("an interface at hand")
    }

    /// The interface, perhaps without types, instances and comments: see
    /// [`Interface::outline`].
    pub fn outline(&self) -> &Interface {
        #[cfg(feature = "native-project")]
        if let Some(Saved { outline, .. }) = &self.0.saved
            && let Some(outline) = outline
            && self.0.at_hand.get().is_none()
        {
            return outline;
        }
        self.shared()
    }

    /// The text of a kept interface, whose names tell without being decoded
    /// what cannot be in it.
    pub fn text(&self) -> Option<&str> {
        #[cfg(feature = "native-project")]
        if let Some(saved) = &self.0.saved {
            return str::from_utf8(saved.json()).ok();
        }
        None
    }

    /// The interface to change, copied when others hold it too.
    pub(crate) fn make_mut(&mut self) -> &mut Interface {
        let interface = Arc::clone(self.shared());
        *self = interface.into();
        let held = Arc::get_mut(&mut self.0).expect("just made");
        Arc::make_mut(held.at_hand.get_mut().expect("just made"))
    }

    pub fn into_owned(self) -> Interface {
        let interface = Arc::clone(self.shared());
        drop(self);
        Arc::unwrap_or_clone(interface)
    }

    /// Whether both are one interface in memory.
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

#[cfg(feature = "native-project")]
impl KeptInterface {
    /// The interface whose JSON is at `json` in `bytes`.
    pub(crate) fn saved(bytes: Arc<Vec<u8>>, json: Range<usize>) -> Self {
        Self::of(bytes, json, None)
    }

    fn of(bytes: Arc<Vec<u8>>, json: Range<usize>, outline: Option<Box<Interface>>) -> Self {
        Self(Arc::new(Held {
            at_hand: OnceLock::new(),
            saved: Some(Saved {
                bytes,
                json,
                outline,
            }),
        }))
    }

    /// The bytes for [`Self::decode`]: the outline, if it has one, after its
    /// length, then the interface.
    pub(crate) fn encode(&self) -> Option<Vec<u8>> {
        let outline = self.shared().outline();
        let outline = outline.map_or(Ok(Vec::new()), |outline| serde_json::to_vec(&outline));
        let outline = outline.ok()?;
        let mut out = u32::try_from(outline.len()).ok()?.to_le_bytes().to_vec();
        out.extend(outline);
        serde_json::to_writer(&mut out, &**self.shared()).ok()?;
        Some(out)
    }

    pub(crate) fn decode(bytes: Vec<u8>) -> Option<Self> {
        let at = 0..bytes.len();
        Self::decode_at(&Arc::new(bytes), at)
    }

    /// The same of the bytes at `at`, which lie among others.
    pub(crate) fn decode_at(bytes: &Arc<Vec<u8>>, at: Range<usize>) -> Option<Self> {
        let (length, rest) = bytes.get(at.clone())?.split_first_chunk()?;
        let length = usize::try_from(u32::from_le_bytes(*length)).ok()?;
        let (outline, json) = rest.split_at_checked(length)?;
        if outline.is_empty() {
            let interface: Arc<Interface> = deep_json::read(json).ok()?;
            return Some(interface.into());
        }
        let outline = serde_json::from_slice(outline).ok()?;
        let json = at.end - json.len()..at.end;
        Some(Self::of(Arc::clone(bytes), json, Some(outline)))
    }

    /// The JSON of a kept interface with an outline.
    pub(crate) fn json(&self) -> Option<&str> {
        self.0.saved.as_ref()?.outline.as_ref()?;
        self.text()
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

impl From<Interface> for KeptInterface {
    fn from(interface: Interface) -> Self {
        Arc::new(interface).into()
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

#[cfg(all(test, feature = "native-project"))]
mod tests {
    use std::borrow::Cow;
    use std::collections::BTreeMap;

    use super::KeptInterface;
    use crate::iface::{self, Abi, Built, Target};
    use crate::types;

    #[test]
    fn a_kept_interface_says_the_same_unread() {
        let mut outlined = 0;
        for interface in types::builtins_of(false) {
            let kept = KeptInterface::from(interface.clone()).encode();
            let kept = KeptInterface::decode(kept.expect("closed")).expect("as encoded");
            let name = &interface.module;
            let unread = || kept.0.at_hand.get().is_none();
            if let Some(json) = kept.json() {
                outlined += 1;
                let named = kept.outline();
                assert_eq!(Some(named), interface.outline().as_ref(), "{name}");
                assert_eq!(named.runtime_values(), interface.runtime_values(), "{name}");
                let built = Built {
                    abi: Cow::Owned(Abi::default()),
                    dependencies: BTreeMap::from([("List".into(), "0123".into())]),
                    source: Some("src/Main.fl".into()),
                    targets: vec![Target::Js],
                    machines: Vec::new(),
                };
                let published = iface::write_compact(&built.interface(interface));
                assert_eq!(built.file(json), published, "{name}");
                assert!(unread(), "{name}");
            }
            assert_eq!(*kept, *interface, "{name}");
        }
        assert!(outlined > 50, "{outlined}");
    }

    #[test]
    fn a_change_of_an_interface_is_its_holders_alone() {
        let interface = types::builtins_of(false)[0].clone();
        let kept = KeptInterface::from(interface.clone()).encode();
        let kept = KeptInterface::decode(kept.expect("closed")).expect("as encoded");
        let mut changed = kept.clone();
        changed.make_mut().private = !interface.private;
        assert_eq!(*kept, interface);
        assert_eq!(changed.outline().private, !interface.private);
        assert!(changed.json().is_none());
    }
}
