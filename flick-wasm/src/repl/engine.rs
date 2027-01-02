//! Target execution engine selection (`"vm"`, `"js"`, or `"both"`) for browser REPL phrases.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum EngineMode {
    Vm,
    Js,
    Both,
}

impl EngineMode {
    pub(super) fn parse(engine: &str) -> Result<Self, String> {
        match engine {
            "vm" => Ok(Self::Vm),
            "js" => Ok(Self::Js),
            "both" => Ok(Self::Both),
            _ => Err(format!(
                "invalid REPL engine `{engine}`: expected \"vm\", \"js\", or \"both\""
            )),
        }
    }

    pub(super) fn default_for_target() -> Self {
        #[cfg(target_arch = "wasm32")]
        {
            Self::Vm
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            Self::Both
        }
    }

    pub(super) const fn needs_vm(self) -> bool {
        matches!(self, Self::Vm | Self::Both)
    }

    pub(super) const fn needs_js(self) -> bool {
        matches!(self, Self::Js | Self::Both)
    }
}
