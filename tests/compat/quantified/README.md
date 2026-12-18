# Quantified Superclass Compatibility Fixtures

Pinned `.iface` and portable IR (`flick-ir`) fixtures qualifying cross-version
and cross-revision compatibility for quantified superclasses (issue #1984).

## Producer / Consumer Revisions and Version Decisions

| Milestone | Commit | `IFACE_VERSION` | `flick_ir::VERSION` | Backend `ir` range | Notes |
| --- | --- | --- | --- | --- | --- |
| Pre-#1965 | `86f55e758` (`56de11088~1`) | `51` | `0.24.0` | `[0.24.0, 0.25.0)` | Plain superclasses only (`Dict::Instance`, `Dict::Super`); no `Dict::Lambda`/`Dict::Apply`. |
| #1965 landing | `56de11088` | `51` | `0.25.0` | `[0.25.0, 0.26.0)` | Added quantified superclasses (`Type::Forall` in `Form::Class.supers`) and `Dict::Lambda`/`Dict::Apply`. |
| Quantified superclass baseline | `5a91ed016` | `52` | `0.26.0` | `[0.26.0, 0.27.0)` | No extra bump required: `IFACE_VERSION = 52` and `flick_ir::VERSION = 0.26.0` already cleanly reject pre-#1965 and #1965 artifacts before decoding incompatible payloads. |
| Inline hints | this change | `53` | `0.28.0` | `[0.28.0, 0.29.0)` | `ItemKind::Value.inline` and the `inline` of an ABI value summary carry the `@inline` hint, so readers of the previous versions are refused by version rather than dropping the field. |

## Fixture Matrix

### `.iface` fixtures (verified by `flick-core::iface::quantified_compat_tests`)

- `iface_v51_pre1965_plain.json` — pre-#1965 v51 plain class interface; rejected by the v53 reader with `` `iface-version` 51 is not supported; this compiler reads 53 ``.
- `iface_v51_1965_quantified.json` — #1965 v51 quantified superclass interface; rejected by the v53 reader with `` `iface-version` 51 is not supported; this compiler reads 53 ``.
- `iface_v52_quantified.json` — v52 quantified superclass interface, written before value summaries carried inline hints; rejected by the v53 reader with `` `iface-version` 52 is not supported; this compiler reads 53 ``.
- `iface_v53_quantified.json` — current v53 quantified superclass interface (`Compat.Quant`: higher-kinded `MonadTrans`, `ReaderT` instances + ABI superclass slots, `linear` `LinWrap`, capture-qualified `CapLift`, and `type module TransContract`); accepted by the v53 reader, roundtrips identically, and checks `Compat.Use` from `.iface` alone.
- `iface_v54_future_unknown_form.json` — future v54 interface with unknown `Form` variant; rejected by the v53 reader with `` `iface-version` 54 is not supported; this compiler reads 53 `` rather than an opaque deserialization error.

### Portable IR fixtures (verified by `flick-ir::program::tests`)

- `ir_0_24_pre1965_plain.json` — pre-#1965 IR `0.24.0`; rejected with `Error::Version { found: "0.24.0" }` in JSON and CBOR.
- `ir_0_25_1965_quantified.json` — #1965 IR `0.25.0` (`Dict::Lambda`/`Dict::Apply`); rejected with `Error::Version { found: "0.25.0" }` in JSON and CBOR.
- `ir_0_26_quantified.json` — quantified superclass IR `0.26.0`; rejected with `Error::Version { found: "0.26.0" }` in JSON and CBOR.
- `ir_0_28_quantified.json` — current IR `0.28.0` (`Dict::Lambda` in `InstanceInfo.supers`, `Dict::Apply` in `ExprKind::Method`); accepted in JSON and CBOR, roundtrips losslessly, and passes `flick_ir::validate`.
- `ir_0_29_future_unknown_dict.json` — future IR `0.29.0` with unknown `Dict` variant; rejected with `Error::Version { found: "0.29.0" }` in JSON and CBOR.
- `ir_0_28_malformed_unknown_dict.json` — same-version IR `0.28.0` with unknown `Dict` variant; rejected with `Error::Format(...)` in JSON and CBOR.
