//! Diagnostic code identity, formatting and plugin interning.
use super::{REGISTRY, named};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::{fmt, str};

/// A part of the diagnostic code registry: defines constants, a `named` lookup
/// and a `PART_REGISTRY` slice.
#[cfg(all(feature = "explain", not(target_arch = "wasm32")))]
macro_rules! codes_part {
    ($($name:ident = $area:ident $number:literal, $title:literal $(as $spelling:literal)?;)*) => {
        $(pub const $name: Code = Code { area: Area::$area, number: $number };)*

        pub(super) fn named(code: Code) -> Option<&'static str> {
            let _ = code;
            $($(if code == $name { return Some($spelling); })?)*
            None
        }

        pub(super) const PART_REGISTRY: &[CodeInfo] = &[$(CodeInfo {
            code: $name,
            title: $title,
            explain: include_str!(concat!("../explain/", stringify!($name), ".md")),
        },)*];
    };
}
#[cfg(not(all(feature = "explain", not(target_arch = "wasm32"))))]
macro_rules! codes_part {
    ($($name:ident = $area:ident $number:literal, $title:literal $(as $spelling:literal)?;)*) => {
        $(pub const $name: Code = Code { area: Area::$area, number: $number };)*

        pub(super) fn named(code: Code) -> Option<&'static str> {
            let _ = code;
            $($(if code == $name { return Some($spelling); })?)*
            None
        }

        pub(super) const PART_REGISTRY: &[CodeInfo] = &[$(CodeInfo {
            code: $name,
            title: $title,
            explain: "",
        },)*];
    };
}
pub(super) use codes_part;

/// The primary registry in `codes.rs`: defines constants, merges `platform`'s
/// registry, and publishes `REGISTRY` and `named`.
#[cfg(all(feature = "explain", not(target_arch = "wasm32")))]
macro_rules! codes {
    ($($name:ident = $area:ident $number:literal, $title:literal $(as $spelling:literal)?;)*) => {
        $(pub const $name: Code = Code { area: Area::$area, number: $number };)*

        pub(super) fn named(code: Code) -> Option<&'static str> {
            $($(if code == $name { return Some($spelling); })?)*
            platform::named(code)
        }

        const CORE_REGISTRY: &[CodeInfo] = &[$(CodeInfo {
            code: $name,
            title: $title,
            explain: include_str!(concat!("explain/", stringify!($name), ".md")),
        },)*];

        const REGISTRY_LEN: usize = CORE_REGISTRY.len() + platform::PART_REGISTRY.len();
        const MERGED_REGISTRY: [CodeInfo; REGISTRY_LEN] = {
            let mut out = [CORE_REGISTRY[0]; REGISTRY_LEN];
            let mut i = 0;
            while i < CORE_REGISTRY.len() {
                out[i] = CORE_REGISTRY[i];
                i += 1;
            }
            let mut j = 0;
            while j < platform::PART_REGISTRY.len() {
                out[i + j] = platform::PART_REGISTRY[j];
                j += 1;
            }
            out
        };

        pub static REGISTRY: &[CodeInfo] = &MERGED_REGISTRY;
    };
}
#[cfg(not(all(feature = "explain", not(target_arch = "wasm32"))))]
macro_rules! codes {
    ($($name:ident = $area:ident $number:literal, $title:literal $(as $spelling:literal)?;)*) => {
        $(pub const $name: Code = Code { area: Area::$area, number: $number };)*

        pub(super) fn named(code: Code) -> Option<&'static str> {
            $($(if code == $name { return Some($spelling); })?)*
            platform::named(code)
        }

        const CORE_REGISTRY: &[CodeInfo] = &[$(CodeInfo {
            code: $name,
            title: $title,
            explain: "",
        },)*];

        const REGISTRY_LEN: usize = CORE_REGISTRY.len() + platform::PART_REGISTRY.len();
        const MERGED_REGISTRY: [CodeInfo; REGISTRY_LEN] = {
            let mut out = [CORE_REGISTRY[0]; REGISTRY_LEN];
            let mut i = 0;
            while i < CORE_REGISTRY.len() {
                out[i] = CORE_REGISTRY[i];
                i += 1;
            }
            let mut j = 0;
            while j < platform::PART_REGISTRY.len() {
                out[i + j] = platform::PART_REGISTRY[j];
                j += 1;
            }
            out
        };

        pub static REGISTRY: &[CodeInfo] = &MERGED_REGISTRY;
    };
}
pub(super) use codes;

#[derive(Debug, Clone, Copy)]
pub struct CodeInfo {
    pub code: Code,
    pub title: &'static str,
    /// Text for `flick explain`: short explanation plus an example fix.
    pub explain: &'static str,
}

/// Finds a registered code by its public spelling or numeric key.
pub fn lookup(code: &str) -> Option<&'static CodeInfo> {
    let spelling = code.strip_prefix("FLICK-").unwrap_or(code);
    REGISTRY.iter().find(|info| {
        let code = info.code.to_string();
        code.strip_prefix("FLICK-").unwrap_or(&code) == spelling
            || info.code.key().to_string() == spelling
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Area {
    Syntax,
    Resolve,
    Types,
    Effects,
    Classes,
    Regions,
    Ffi,
    Schema,
    Sql,
    Ui,
    Cli,
    Project,
    /// The codes of plugins, outside the registry: the number of one is its
    /// place among the codes plugins gave in this process.
    Plugin,
}

impl Area {
    pub const ALL: [Area; 12] = [
        Area::Syntax,
        Area::Resolve,
        Area::Types,
        Area::Effects,
        Area::Classes,
        Area::Regions,
        Area::Ffi,
        Area::Schema,
        Area::Sql,
        Area::Ui,
        Area::Cli,
        Area::Project,
    ];

    pub const fn letter(self) -> char {
        match self {
            Area::Syntax => 'S',
            Area::Resolve => 'R',
            Area::Types => 'T',
            Area::Effects => 'E',
            Area::Classes => 'C',
            Area::Regions => 'G',
            Area::Ffi => 'F',
            Area::Schema => 'D',
            Area::Sql => 'Q',
            Area::Ui => 'U',
            Area::Cli => 'L',
            Area::Project => 'P',
            // never shown: a plugin's code is spelled whole
            Area::Plugin => '?',
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Code {
    pub area: Area,
    pub number: u16,
}

impl Code {
    pub(super) fn key(self) -> impl fmt::Display {
        NumericKey(self)
    }
}

struct NumericKey(Code);

impl fmt::Display for NumericKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}{:03}", self.0.area.letter(), self.0.number)
    }
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(name) = named(*self) {
            return f.write_str(name);
        }
        match self.area {
            Area::Plugin => f.write_str(plugin_codes()[usize::from(self.number)]),
            _ => write!(f, "FLICK-{}", self.key()),
        }
    }
}

// shortcut: a plugin's codes are interned for the process, a few strings per
// plugin; make `Code` carry its text if that ever grows without bound.
static PLUGIN_CODES: Mutex<Vec<&'static str>> = Mutex::new(Vec::new());

fn plugin_codes() -> MutexGuard<'static, Vec<&'static str>> {
    PLUGIN_CODES.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The code `code` a plugin of `package` gives, shown as `<package>/<code>`;
/// `None` when `code` is not capital letters and three digits, such as
/// `L001`, or plugins gave too many codes.
pub fn plugin(package: &str, code: &str) -> Option<Code> {
    if !code.is_ascii() {
        return None;
    }
    let (letters, digits) = code.split_at(code.len().checked_sub(3)?);
    let well_formed = (1..=4).contains(&letters.len())
        && letters.bytes().all(|b| b.is_ascii_uppercase())
        && digits.bytes().all(|b| b.is_ascii_digit());
    if !well_formed {
        return None;
    }
    let whole = format!("{package}/{code}");
    let mut codes = plugin_codes();
    let number = if let Some(i) = codes.iter().position(|c| *c == whole) {
        i
    } else {
        codes.push(whole.leak());
        codes.len() - 1
    };
    let number = u16::try_from(number).ok()?;
    Some(Code {
        area: Area::Plugin,
        number,
    })
}

/// As its spelling: the number of a plugin's code is of one process.
impl Serialize for Code {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for Code {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let spelling = String::deserialize(deserializer)?;
        (spelling.parse())
            .map_err(|()| D::Error::custom(format_args!("no diagnostic code `{spelling}`")))
    }
}

impl str::FromStr for Code {
    type Err = ();

    fn from_str(s: &str) -> Result<Self, ()> {
        if let Some(info) = lookup(s) {
            return Ok(info.code);
        }
        let (pkg, code) = s.split_once('/').ok_or(())?;
        let valid_pkg = !pkg.is_empty()
            && pkg.as_bytes()[0].is_ascii_lowercase()
            && pkg
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'-' | b'_'));
        if !valid_pkg {
            return Err(());
        }
        plugin(pkg, code).ok_or(())
    }
}
