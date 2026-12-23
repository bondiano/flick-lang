//! The names of type constructors, one text for each name: a program has few
//! of them, and its types repeat them without end.

use std::borrow::Borrow;
use std::cell::RefCell;
use std::collections::HashSet;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::ptr;
use std::sync::{Mutex, PoisonError};

use serde::de::Visitor;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// The name of a module or of a type in it. A copy is a pointer, and equal
/// names are one text.
// shortcut: a name is never freed, so an editor keeps each one it ever
// checked; count references when names of generated code are no longer few.
#[derive(Clone, Copy, PartialOrd, Ord)]
pub struct ConName(&'static str);

static NAMES: Mutex<Option<HashSet<&'static str>>> = Mutex::new(None);

thread_local! {
    /// The names this thread met, which it finds without the lock.
    static MET: RefCell<HashSet<&'static str>> = RefCell::new(HashSet::new());
}

impl ConName {
    pub fn new(text: &str) -> Self {
        MET.with_borrow_mut(|met| {
            if let Some(name) = met.get(text) {
                return Self(name);
            }
            let mut names = NAMES.lock().unwrap_or_else(PoisonError::into_inner);
            let names = names.get_or_insert_default();
            let name = names.get(text).copied().unwrap_or_else(|| {
                let name: &'static str = Box::leak(text.into());
                names.insert(name);
                name
            });
            met.insert(name);
            Self(name)
        })
    }

    pub fn as_str(self) -> &'static str {
        self.0
    }
}

impl Deref for ConName {
    type Target = str;

    fn deref(&self) -> &str {
        self.0
    }
}

impl AsRef<str> for ConName {
    fn as_ref(&self) -> &str {
        self.0
    }
}

impl Borrow<str> for ConName {
    fn borrow(&self) -> &str {
        self.0
    }
}

impl PartialEq for ConName {
    fn eq(&self, other: &Self) -> bool {
        ptr::eq(self.0, other.0)
    }
}

impl Eq for ConName {}

// as `str` hashes, which a map keyed by names is asked with
impl Hash for ConName {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl PartialEq<str> for ConName {
    fn eq(&self, other: &str) -> bool {
        self.0 == other
    }
}

impl PartialEq<&str> for ConName {
    fn eq(&self, other: &&str) -> bool {
        self.0 == *other
    }
}

impl PartialEq<String> for ConName {
    fn eq(&self, other: &String) -> bool {
        self.0 == other
    }
}

impl PartialEq<ConName> for str {
    fn eq(&self, other: &ConName) -> bool {
        self == other.0
    }
}

impl PartialEq<ConName> for &str {
    fn eq(&self, other: &ConName) -> bool {
        *self == other.0
    }
}

impl PartialEq<ConName> for String {
    fn eq(&self, other: &ConName) -> bool {
        self == other.0
    }
}

impl From<&str> for ConName {
    fn from(text: &str) -> Self {
        Self::new(text)
    }
}

impl From<&String> for ConName {
    fn from(text: &String) -> Self {
        Self::new(text)
    }
}

impl From<String> for ConName {
    fn from(text: String) -> Self {
        Self::new(&text)
    }
}

impl From<ConName> for String {
    fn from(name: ConName) -> Self {
        name.0.to_owned()
    }
}

impl fmt::Display for ConName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for ConName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.0, f)
    }
}

impl Serialize for ConName {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.0)
    }
}

impl<'de> Deserialize<'de> for ConName {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Text;
        impl Visitor<'_> for Text {
            type Value = ConName;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a name")
            }

            fn visit_str<E>(self, text: &str) -> Result<ConName, E> {
                Ok(ConName::new(text))
            }
        }
        deserializer.deserialize_str(Text)
    }
}
