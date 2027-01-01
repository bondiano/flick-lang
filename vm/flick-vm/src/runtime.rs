//! Compiled VM services, independent of permissions, devices and installed packages.
use std::{fmt, str::FromStr};

use serde::{Deserialize, Serialize};

use crate::engine::native;

pub mod requirements;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "lowercase")]
#[repr(u8)]
pub enum Distribution {
    Custom = 0,
    Server = 1,
    Client = 2,
    Dev = 3,
    Mobile = 4,
}

impl fmt::Display for Distribution {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Custom => "custom",
            Self::Server => "server",
            Self::Client => "client",
            Self::Dev => "dev",
            Self::Mobile => "mobile",
        })
    }
}

impl FromStr for Distribution {
    type Err = String;

    fn from_str(name: &str) -> Result<Self, String> {
        match name {
            "server" => Ok(Self::Server),
            "client" => Ok(Self::Client),
            "dev" => Ok(Self::Dev),
            "mobile" => Ok(Self::Mobile),
            _ => Err(format!(
                "invalid VM runtime `{name}`; expected server, client, mobile or dev"
            )),
        }
    }
}

/// Bit positions are part of the native executable stamp. Record only
/// implemented services. A device or optional package can still be absent.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
#[repr(u8)]
pub enum Service {
    NativeHost = 0,
    HttpListener = 1,
    NativeFfi = 2,
    VmPlugins = 3,
    Sqlite = 4,
    HostBridge = 5,
    Graphics = 6,
    Window = 7,
    Input = 8,
}

impl Service {
    #[cfg(not(target_arch = "wasm32"))]
    const ALL: [Self; 9] = [
        Self::NativeHost,
        Self::HttpListener,
        Self::NativeFfi,
        Self::VmPlugins,
        Self::Sqlite,
        Self::HostBridge,
        Self::Graphics,
        Self::Window,
        Self::Input,
    ];

    const fn bit(self) -> u16 {
        1 << (self as u8)
    }
}

impl fmt::Display for Service {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::NativeHost => "native-host",
            Self::HttpListener => "http-listener",
            Self::NativeFfi => "native-ffi",
            Self::VmPlugins => "vm-plugins",
            Self::Sqlite => "sqlite",
            Self::HostBridge => "host-bridge",
            Self::Graphics => "graphics",
            Self::Window => "window",
            Self::Input => "input",
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Runtime {
    pub distribution: Distribution,
    services: u16,
    pub native_regions: bool,
}

impl Runtime {
    // Touch and drawing arrive through the embedding API. The mobile app
    // does not supply the desktop VM's built-in window or input services.
    const MOBILE: Self = Self {
        distribution: Distribution::Mobile,
        services: 0,
        native_regions: false,
    };

    #[must_use]
    pub const fn compiled() -> Self {
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        let (native, http, sqlite, bridge, graphics, window) = (
            true,
            flick_vm_host::HTTP_ENABLED,
            flick_vm_host::SQLITE_ENABLED,
            flick_vm_host::BRIDGE_ENABLED,
            flick_vm_host::GRAPHICS_ENABLED,
            flick_vm_host::WINDOW_ENABLED,
        );
        #[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
        let (native, http, sqlite, bridge, graphics, window) =
            (false, false, false, false, false, false);

        let plugins = cfg!(feature = "vm-plugins");
        let distribution = match (
            cfg!(feature = "dist-server"),
            cfg!(feature = "dist-client"),
            cfg!(feature = "dist-dev"),
            cfg!(feature = "dist-mobile"),
        ) {
            (true, false, false, false) if http && !plugins && !graphics && !window => {
                Distribution::Server
            }
            (false, true, false, false) if native && !http && !plugins && graphics && window => {
                Distribution::Client
            }
            (false, false, true, false) if http && graphics && window => Distribution::Dev,
            (false, false, false, true)
                if !native && !plugins && !native::is_native_regions_enabled() =>
            {
                Distribution::Mobile
            }
            _ => Distribution::Custom,
        };
        let mut services = 0;
        if native {
            services |= Service::NativeHost.bit();
        }
        if http {
            services |= Service::HttpListener.bit();
        }
        if bridge {
            services |= Service::HostBridge.bit();
        }
        if bridge {
            services |= Service::NativeFfi.bit();
        }
        if plugins {
            services |= Service::VmPlugins.bit();
        }
        if graphics {
            services |= Service::Graphics.bit();
        }
        if window {
            services |= Service::Window.bit() | Service::Input.bit();
        }
        if sqlite {
            services |= Service::Sqlite.bit();
        }
        Self {
            distribution,
            services,
            native_regions: native::is_native_regions_enabled(),
        }
    }

    #[must_use]
    pub const fn has(self, service: Service) -> bool {
        self.services & service.bit() != 0
    }

    /// Restrict the embedded runtime to a production surface. Never grant a
    /// service that this process cannot supply.
    pub fn select(distribution: Distribution) -> Result<Self, String> {
        if distribution == Distribution::Mobile {
            return Ok(Self::MOBILE);
        }
        let mut runtime = Self::compiled();
        if distribution == Distribution::Custom {
            return Ok(runtime);
        }
        if !runtime.has(Service::NativeHost)
            || (distribution != Distribution::Client && !runtime.has(Service::HttpListener))
        {
            return Err(format!(
                "VM runtime `{distribution}` is unavailable in this build; install the full dev CLI or rebuild with the native host and `http` feature"
            ));
        }
        runtime.distribution = distribution;
        if distribution == Distribution::Server {
            runtime.services &=
                !(Service::Graphics.bit() | Service::Window.bit() | Service::Input.bit());
        }
        if distribution == Distribution::Client {
            runtime.services &= !Service::HttpListener.bit();
        }
        if distribution != Distribution::Dev {
            runtime.services &= !Service::VmPlugins.bit();
        }
        Ok(runtime)
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) const fn stamp(self) -> [u8; 4] {
        let [lo, hi] = self.services.to_le_bytes();
        [self.distribution as u8, lo, hi, self.native_regions as u8]
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn from_stamp([id, lo, hi, native]: [u8; 4]) -> Option<Self> {
        if id == Distribution::Mobile as u8 {
            return ([id, lo, hi, native] == Self::MOBILE.stamp()).then_some(Self::MOBILE);
        }
        let services = u16::from_le_bytes([lo, hi]);
        let distribution = [
            Distribution::Custom,
            Distribution::Server,
            Distribution::Client,
            Distribution::Dev,
        ]
        .into_iter()
        .find(|dist| *dist as u8 == id)?;
        if native > 1 || services >> Service::ALL.len() != 0 {
            return None;
        }
        let runtime = Self {
            distribution,
            services,
            native_regions: native == 1,
        };
        if (runtime.has(Service::Window) && !runtime.has(Service::Graphics))
            || runtime.has(Service::Input) != runtime.has(Service::Window)
            || (runtime.has(Service::Graphics)
                && (!runtime.has(Service::NativeHost) || distribution == Distribution::Server))
        {
            return None;
        }
        if distribution != Distribution::Custom
            && (!runtime.has(Service::NativeHost)
                || runtime.has(Service::HttpListener) != (distribution != Distribution::Client)
                || (distribution != Distribution::Dev && runtime.has(Service::VmPlugins)))
        {
            return None;
        }
        Some(runtime)
    }

    /// Machine-readable inventory for packaging and diagnostics, without any
    /// host initialization or hardware probe.
    #[cfg(not(target_arch = "wasm32"))]
    #[must_use]
    pub fn inventory(self) -> serde_json::Value {
        use crate::image::{IMAGE_FORMAT_VERSION, compiler_hash, format_hash, memory_ir_hash};
        use std::env::consts::{ARCH, OS};
        let services: Vec<_> = Service::ALL.into_iter().filter(|s| self.has(*s)).collect();
        serde_json::json!({
            "schema": 1,
            "version": env!("CARGO_PKG_VERSION"),
            "distribution": self.distribution,
            "platform": {"os": OS, "arch": ARCH},
            "image_format": IMAGE_FORMAT_VERSION,
            "host_abi": HOST_ABI,
            "compiler_hash": format_hash(&compiler_hash()),
            "memory_ir_hash": format_hash(&memory_ir_hash()),
            "services": services,
            "tiers": ["reference", "engine"],
            "native_regions": self.native_regions,
        })
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) const HOST_ABI: &str = "flick-vm-host/2";

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::{Distribution, Runtime, Service};

    #[test]
    fn mobile_has_no_builtin_services_or_native_regions() {
        let mobile = Runtime::select("mobile".parse().expect("mobile name")).expect("mobile");
        assert_eq!(mobile.distribution, Distribution::Mobile);
        assert_eq!(mobile.distribution.to_string(), "mobile");
        assert_eq!(mobile.inventory()["distribution"], "mobile");
        assert_eq!(mobile.stamp(), [4, 0, 0, 0]);
        #[cfg(all(
            feature = "dist-mobile",
            not(any(
                feature = "native-host",
                feature = "vm-plugins",
                feature = "native-regions"
            ))
        ))]
        assert_eq!(Runtime::compiled(), mobile);
        assert_eq!(Runtime::from_stamp(mobile.stamp()), Some(mobile));
        for invalid in [[4, 1, 0, 0], [4, 0, 1, 0], [4, 0, 0, 1]] {
            assert_eq!(Runtime::from_stamp(invalid), None);
        }
    }

    #[test]
    fn inventory_reports_compiled_services_and_select_never_adds_one() {
        let runtime = Runtime::compiled();
        assert_eq!(Runtime::from_stamp(runtime.stamp()), Some(runtime));
        let mut invalid = runtime.stamp();
        invalid[2] |= 0x02;
        assert_eq!(Runtime::from_stamp(invalid), None);
        let inventory = runtime.inventory();
        assert_eq!(inventory["distribution"], runtime.distribution.to_string());
        for service in Service::ALL {
            assert_eq!(
                serde_json::to_value(service).expect("service"),
                service.to_string()
            );
        }
        let native = runtime.has(Service::NativeHost);
        for dist in [
            Distribution::Server,
            Distribution::Client,
            Distribution::Dev,
        ] {
            let selected = Runtime::select(dist);
            let needs_http = dist != Distribution::Client;
            assert_eq!(
                selected.is_ok(),
                native && (!needs_http || runtime.has(Service::HttpListener))
            );
            if let Ok(selected) = selected {
                assert_eq!(selected.services & !runtime.services, 0);
                assert_eq!(Runtime::from_stamp(selected.stamp()), Some(selected));
                for service in [Service::Graphics, Service::Window, Service::Input] {
                    assert_eq!(
                        selected.has(service),
                        dist != Distribution::Server && runtime.has(service)
                    );
                }
                assert_eq!(selected.has(Service::HttpListener), needs_http);
                assert_eq!(
                    selected.has(Service::HostBridge),
                    runtime.has(Service::HostBridge)
                );
                assert_eq!(
                    selected.has(Service::VmPlugins),
                    dist == Distribution::Dev && runtime.has(Service::VmPlugins)
                );
            }
        }
        assert!("custom".parse::<Distribution>().is_err());
    }

    #[cfg(any(
        all(feature = "dist-mobile", feature = "native-host"),
        all(feature = "dist-mobile", feature = "native-regions"),
        all(feature = "dist-mobile", feature = "vm-plugins"),
        all(feature = "dist-server", feature = "vm-plugins"),
        all(feature = "dist-server", feature = "graphics"),
        all(feature = "dist-client", feature = "vm-plugins"),
        all(feature = "dist-server", feature = "dist-client"),
        all(feature = "dist-server", feature = "dist-dev"),
        all(feature = "dist-client", feature = "dist-dev"),
        all(feature = "dist-client", feature = "http"),
    ))]
    #[test]
    fn mixed_features_do_not_claim_a_named_distribution() {
        assert_eq!(Runtime::compiled().distribution, Distribution::Custom);
    }
}
