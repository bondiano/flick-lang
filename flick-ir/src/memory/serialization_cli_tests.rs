#[test]
#[cfg(feature = "json")]
fn cli_intrinsics_round_trip() {
    let mut operations = Vec::new();
    push_intrinsics(
        &mut operations,
        &[
            Intrinsic::Cli(CliIntrinsic::Command),
            Intrinsic::Cli(CliIntrinsic::Description),
            Intrinsic::Cli(CliIntrinsic::Flag),
            Intrinsic::Cli(CliIntrinsic::Arg),
            Intrinsic::Cli(CliIntrinsic::Subcommand),
            Intrinsic::Cli(CliIntrinsic::Handle),
            Intrinsic::Cli(CliIntrinsic::Group),
            Intrinsic::Cli(CliIntrinsic::Required),
            Intrinsic::Cli(CliIntrinsic::Optional),
            Intrinsic::Cli(CliIntrinsic::Many),
            Intrinsic::Cli(CliIntrinsic::RunVersion),
        ],
    );
    round_trip_operations(&operations);
}

#[test]
#[cfg(feature = "json")]
fn foreign_call_operation_round_trips() {
    let spec = Box::new(ForeignCallSpec {
        module: "App.Main".into(),
        source_dir: Some("/repo/tests/run/ffi".into()),
        from: Some("./bindings.mjs".into()),
        name: "readText".into(),
        mode: crate::ForeignMode::Async,
        dicts: 0,
        arity: 1,
        taken: 1,
        runtime: true,
        has_catch: true,
        adapter: crate::Adapter {
            words: vec![crate::BackendAdapter {
                name: "cancel".into(),
                args: vec![crate::AdapterArg::Word("signal".into())],
                span: crate::Span::new(crate::FileId::new(0), 0, 13),
            }],
            ..crate::Adapter::default()
        },
        arg_hints: vec![WireHint::Any, WireHint::Unit],
        result_hint: WireHint::Record(vec![
            ("id".into(), WireHint::Float),
            ("raw".into(), WireHint::Opaque),
        ]),
        remaining_stages: vec![true],
        #[cfg(not(target_arch = "wasm32"))]
        native_abi: None,
        #[cfg(not(target_arch = "wasm32"))]
        decl_span: None,
    });
    let operations = vec![Operation::ForeignCall {
        spec,
        args: vec![0, 1],
    }];
    round_trip_operations(&operations);
}
