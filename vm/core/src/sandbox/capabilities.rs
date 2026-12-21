//! Capability taxonomy, sets, and static link-time + dynamic checks.
//!
//! Pure computation and console output (`Host.Console`, `PrintLine`,
//! `StdoutWrite`, `StderrLine`) are always permitted. All external host
//! capabilities (`fs`, `net`, `process`, `env`, `clock`, `random`, `ffi`,
//! `plugins`, `graphics`, `window`, `input`) are denied by
//! [`CapabilitySet::default_untrusted`] unless explicitly granted by the host.

use std::str::FromStr;
use std::{error, fmt};

pub(super) use super::capabilities_host::classify_effect_name;
pub use super::capabilities_host::{
    graphics_host_binding, is_embed_host_module, missing_host_service_capability,
    required_capability_for_effect, required_capability_for_foreign_call,
    required_capability_for_host_primitive, required_capability_for_host_service,
    window_requires_graphics,
};
pub use super::capabilities_scan::check_program_capabilities;

/// Individual host capability that a sandboxed VM session may grant or deny.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Capability {
    /// Filesystem access (`File`, `FileSystem`, `Host.File`, `Host.FileSystem`).
    Fs,
    /// Network sockets, listeners, HTTP clients/servers, RPC servers, DNS.
    Net,
    /// Child process spawning and management (`ChildProcess`, `Host.Process`).
    Process,
    /// Process environment variables and CLI arguments (`Host.Environment`, `Host.Arguments`).
    Env,
    /// Real wall/monotonic host clocks (`Host.Clock`).
    Clock,
    /// Host entropy / randomness (`Host.Random`).
    Random,
    /// Foreign function calls and host bridge invocation (`ForeignCall`).
    Ffi,
    /// Compiler/runtime plugin hooks (`Plugin`, `Plugins`).
    Plugins,
    /// GPU devices, queues, and rendering.
    Graphics,
    /// Native windows and presentation frames.
    Window,
    /// Keyboard, pointer, and other interactive input.
    Input,
}

impl Capability {
    /// All defined capabilities in canonical order.
    pub const ALL: [Self; 11] = [
        Self::Fs,
        Self::Net,
        Self::Process,
        Self::Env,
        Self::Clock,
        Self::Random,
        Self::Ffi,
        Self::Plugins,
        Self::Graphics,
        Self::Window,
        Self::Input,
    ];

    /// Canonical lowercase CLI/diagnostic name of this capability.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Fs => "fs",
            Self::Net => "net",
            Self::Process => "process",
            Self::Env => "env",
            Self::Clock => "clock",
            Self::Random => "random",
            Self::Ffi => "ffi",
            Self::Plugins => "plugins",
            Self::Graphics => "graphics",
            Self::Window => "window",
            Self::Input => "input",
        }
    }

    const fn bit(self) -> u16 {
        match self {
            Self::Fs => 1 << 0,
            Self::Net => 1 << 1,
            Self::Process => 1 << 2,
            Self::Env => 1 << 3,
            Self::Clock => 1 << 4,
            Self::Random => 1 << 5,
            Self::Ffi => 1 << 6,
            Self::Plugins => 1 << 7,
            Self::Graphics => 1 << 8,
            Self::Window => 1 << 9,
            Self::Input => 1 << 10,
        }
    }
}

impl fmt::Display for Capability {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Error returned when parsing a [`Capability`] name fails.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseCapabilityError(pub String);

impl fmt::Display for ParseCapabilityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "unknown capability `{}` (expected one of: fs, net, process, env, clock, random, ffi, plugins, graphics, window, input)",
            self.0
        )
    }
}

impl error::Error for ParseCapabilityError {}

impl FromStr for Capability {
    type Err = ParseCapabilityError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "fs" => Ok(Self::Fs),
            "net" => Ok(Self::Net),
            "process" => Ok(Self::Process),
            "env" => Ok(Self::Env),
            "clock" => Ok(Self::Clock),
            "random" => Ok(Self::Random),
            "ffi" => Ok(Self::Ffi),
            "plugins" => Ok(Self::Plugins),
            "graphics" => Ok(Self::Graphics),
            "window" => Ok(Self::Window),
            "input" => Ok(Self::Input),
            other => Err(ParseCapabilityError(other.to_owned())),
        }
    }
}

/// Compact set of granted [`Capability`] values.
///
/// Defaults to [`CapabilitySet::default_untrusted`] (pure computation + console
/// only).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Hash)]
pub struct CapabilitySet {
    bits: u16,
}

impl CapabilitySet {
    const ALL_MASK: u16 = (1 << Capability::ALL.len()) - 1;

    /// Pure preset: allows only pure computation and console output.
    #[must_use]
    pub const fn pure() -> Self {
        Self { bits: 0 }
    }

    /// Default untrusted preset: identical to [`Self::pure`].
    #[must_use]
    pub const fn default_untrusted() -> Self {
        Self::pure()
    }

    /// Unrestricted preset granting every [`Capability`].
    #[must_use]
    pub const fn all() -> Self {
        Self {
            bits: Self::ALL_MASK,
        }
    }

    /// Returns a copy with `cap` granted.
    #[must_use]
    pub const fn allow(mut self, cap: Capability) -> Self {
        self.bits |= cap.bit();
        self
    }

    /// Returns a copy with `cap` denied.
    #[must_use]
    pub const fn deny(mut self, cap: Capability) -> Self {
        self.bits &= !cap.bit();
        self
    }

    /// Grants `cap` in place.
    pub const fn grant(&mut self, cap: Capability) {
        self.bits |= cap.bit();
    }

    /// Revokes `cap` in place.
    pub const fn revoke(&mut self, cap: Capability) {
        self.bits &= !cap.bit();
    }

    /// Returns whether `cap` is currently granted.
    #[must_use]
    pub const fn contains(self, cap: Capability) -> bool {
        (self.bits & cap.bit()) != 0
    }

    /// Returns whether no host capabilities are granted (pure + console only).
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.bits == 0
    }

    /// Returns whether every capability is granted.
    #[must_use]
    pub const fn is_all(self) -> bool {
        self.bits == Self::ALL_MASK
    }

    /// Returns the union of two capability sets.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self {
            bits: self.bits | other.bits,
        }
    }

    /// Returns the intersection of two capability sets.
    #[must_use]
    pub const fn intersection(self, other: Self) -> Self {
        Self {
            bits: self.bits & other.bits,
        }
    }

    /// Iterates over all granted capabilities in canonical order.
    pub fn iter(self) -> impl Iterator<Item = Capability> {
        Capability::ALL
            .into_iter()
            .filter(move |&cap| self.contains(cap))
    }

    /// Encodes the granted capabilities into a compact bitmask.
    #[must_use]
    pub const fn to_bits(self) -> u16 {
        self.bits
    }

    /// Reconstructs a [`CapabilitySet`] from a bitmask, returning `None` if any
    /// unknown bit outside [`Capability::ALL`] is set.
    #[must_use]
    pub const fn from_bits(bits: u16) -> Option<Self> {
        if (bits & !Self::ALL_MASK) != 0 {
            None
        } else {
            Some(Self { bits })
        }
    }
}
