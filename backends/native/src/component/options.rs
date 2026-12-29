//! Official `flick/native` CLI and target option descriptors.

use flick_backend::{OptionDescriptor, Parameter, ValueKind, Verb};

use super::policy;

#[expect(
    clippy::too_many_lines,
    reason = "declares official flick/native CLI and target option descriptors in one table"
)]
pub(super) fn native_options() -> Vec<OptionDescriptor> {
    let mut opts = vec![
        OptionDescriptor {
            parameter: Parameter {
                name: "triple".into(),
                kind: ValueKind::Text,
                help: "Explicit LLVM target triple (x86_64-unknown-linux-gnu, aarch64-unknown-linux-gnu, or wasm32-unknown-unknown)."
                    .into(),
                required: false,
                multiple: false,
            },
            default: None,
            implicit_value: None,
            choices: Vec::new(),
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "ir-only".into(),
                kind: ValueKind::Flag,
                help: "Emit verified LLVM IR, export metadata, and source map without invoking host linkers."
                    .into(),
                required: false,
                multiple: false,
            },
            default: Some("false".into()),
            implicit_value: None,
            choices: Vec::new(),
            verbs: vec![Verb::Build],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "range-opt".into(),
                kind: ValueKind::Text,
                help: "Enable proved bounded-Int loop specialization (urem + justified no-wrap) with signed fallback."
                    .into(),
                required: false,
                multiple: false,
            },
            default: Some("true".into()),
            implicit_value: None,
            choices: vec!["true".into(), "false".into()],
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "dense-simd".into(),
                kind: ValueKind::Text,
                help: "Enable proved dense collection loop hoisting, overlap guards, and SIMD vectorization."
                    .into(),
                required: false,
                multiple: false,
            },
            default: Some("true".into()),
            implicit_value: None,
            choices: vec!["true".into(), "false".into()],
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "auto-arenas".into(),
                kind: ValueKind::Text,
                help: "Infer bounded bump arenas for non-escaping request and parsing temporaries (defaults to true in release)."
                    .into(),
                required: false,
                multiple: false,
            },
            default: None,
            implicit_value: None,
            choices: vec!["true".into(), "false".into()],
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "target-features".into(),
                kind: ValueKind::Text,
                help: "Optional explicit target SIMD features (`baseline`, `scalar`, `+sse2`, `+avx2`, or `+simd128` on wasm32)."
                    .into(),
                required: false,
                multiple: false,
            },
            default: Some("baseline".into()),
            implicit_value: None,
            choices: ["baseline", "scalar", "+sse2", "+avx2", "+simd128"]
                .map(str::to_owned)
                .into(),
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "cgu-mode".into(),
                kind: ValueKind::Text,
                help: "LLVM codegen unit partitioning (`auto`, `module`, or `whole-program`)."
                    .into(),
                required: false,
                multiple: false,
            },
            default: Some("auto".into()),
            implicit_value: None,
            choices: ["auto", "module", "whole-program"]
                .map(str::to_owned)
                .into(),
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "strip".into(),
                kind: ValueKind::Flag,
                help: "Strip symbol tables during linking without rebuilding object files.".into(),
                required: false,
                multiple: false,
            },
            default: Some("false".into()),
            implicit_value: None,
            choices: Vec::new(),
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "wasm-cabi".into(),
                kind: ValueKind::Flag,
                help: "Link freestanding Canonical ABI arena, Perceus heap counters, and UTF-16/list/handle adapters on wasm32."
                    .into(),
                required: false,
                multiple: false,
            },
            default: Some("false".into()),
            implicit_value: None,
            choices: Vec::new(),
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "wasm-async-callbacks".into(),
                kind: ValueKind::Flag,
                help: "Opt in to async callback and cancellation ticket exports on wasm32 profiles declaring async support."
                    .into(),
                required: false,
                multiple: false,
            },
            default: Some("false".into()),
            implicit_value: None,
            choices: Vec::new(),
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "wit".into(),
                kind: ValueKind::Path,
                help: "WIT file or package directory describing a wasm32 component.".into(),
                required: false,
                multiple: false,
            },
            default: None,
            implicit_value: None,
            choices: Vec::new(),
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "world".into(),
                kind: ValueKind::Text,
                help: "WIT world exported by a wasm32 component (built-in worlds include plugin and backend)."
                    .into(),
                required: false,
                multiple: false,
            },
            default: None,
            implicit_value: None,
            choices: Vec::new(),
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "stubs".into(),
                kind: ValueKind::Path,
                help: "Project-relative C99 stub source files compiled as isolated cacheable toolchain steps."
                    .into(),
                required: false,
                multiple: true,
            },
            default: None,
            implicit_value: None,
            choices: Vec::new(),
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "include".into(),
                kind: ValueKind::Path,
                help: "Project-relative header include directories exposed to declared C99 stub steps."
                    .into(),
                required: false,
                multiple: true,
            },
            default: None,
            implicit_value: None,
            choices: Vec::new(),
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "link".into(),
                kind: ValueKind::Text,
                help: "Structural system library names linked via -l<name>.".into(),
                required: false,
                multiple: true,
            },
            default: None,
            implicit_value: None,
            choices: Vec::new(),
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "pkg-config".into(),
                kind: ValueKind::Text,
                help: "Structural pkg-config module names declared for native linking.".into(),
                required: false,
                multiple: true,
            },
            default: None,
            implicit_value: None,
            choices: Vec::new(),
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "cflags".into(),
                kind: ValueKind::Text,
                help: "Raw C compiler flags passed to stub compile steps (root project only; refused in dependencies)."
                    .into(),
                required: false,
                multiple: true,
            },
            default: None,
            implicit_value: None,
            choices: Vec::new(),
            verbs: vec![Verb::Build, Verb::Run],
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "ldflags".into(),
                kind: ValueKind::Text,
                help: "Raw linker flags passed to the native link step (root project only; refused in dependencies)."
                    .into(),
                required: false,
                multiple: true,
            },
            default: None,
            implicit_value: None,
            choices: Vec::new(),
            verbs: vec![Verb::Build, Verb::Run],
        },
    ];
    opts.extend(policy::option_descriptors());
    opts
}
