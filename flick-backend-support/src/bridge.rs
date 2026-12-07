/// Whether an RT build may use the separately installed Effect adapter,
/// and which opaque value families belong to the adapter.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EffectBridge(u8);

const AVAILABLE: u8 = 1 << 0;
const UI: u8 = 1 << 1;
const WEB: u8 = 1 << 2;
const STREAM: u8 = 1 << 3;

#[allow(non_upper_case_globals)]
impl EffectBridge {
    pub const Absent: Self = Self(0);

    pub const Available: Self = Self(AVAILABLE);

    /// Opaque UI values and registries belong to the Effect adapter.
    pub const AvailableWithUi: Self = Self(AVAILABLE | UI);

    /// Http, RPC and server-function values belong to the Effect adapter.
    pub const AvailableWithWeb: Self = Self(AVAILABLE | WEB);

    /// Stream, Channel, Sink, `ChannelSchema` and `ExecutionPlan` values belong to the Effect adapter.
    pub const AvailableWithStream: Self = Self(AVAILABLE | STREAM);

    /// Both UI and web values belong to the Effect adapter.
    pub const AvailableWithUiAndWeb: Self = Self(AVAILABLE | UI | WEB);

    pub const fn available(self) -> bool {
        (self.0 & AVAILABLE) != 0
    }

    /// The available bridge with the families whose values the adapter owns.
    pub const fn owning(ui: bool, web: bool, stream: bool) -> Self {
        let mut bits = AVAILABLE;
        if ui {
            bits |= UI;
        }
        if web {
            bits |= WEB;
        }
        if stream {
            bits |= STREAM;
        }
        Self(bits)
    }

    pub const fn ui(self) -> bool {
        (self.0 & UI) != 0
    }

    pub const fn web(self) -> bool {
        (self.0 & WEB) != 0
    }

    pub const fn stream(self) -> bool {
        (self.0 & STREAM) != 0
    }
}
