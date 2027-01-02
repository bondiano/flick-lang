# Quantified Superclass Compatibility Fixtures

Pinned `.iface` and portable IR (`flick-ir`) fixtures qualifying cross-version
and cross-revision compatibility for quantified superclasses (issue #1984) and
quantified constraints held by GADT constructors.

## Producer / Consumer Revisions and Version Decisions

| Milestone | Commit | `IFACE_VERSION` | `flick_ir::VERSION` | Backend `ir` range | Notes |
| --- | --- | --- | --- | --- | --- |
| Pre-#1965 | `86f55e758` (`56de11088~1`) | `51` | `0.24.0` | `[0.24.0, 0.25.0)` | Plain superclasses only (`Dict::Instance`, `Dict::Super`); no `Dict::Lambda`/`Dict::Apply`. |
| #1965 landing | `56de11088` | `51` | `0.25.0` | `[0.25.0, 0.26.0)` | Added quantified superclasses (`Type::Forall` in `Form::Class.supers`) and `Dict::Lambda`/`Dict::Apply`. |
| Quantified superclass baseline | `5a91ed016` | `52` | `0.26.0` | `[0.26.0, 0.27.0)` | No extra bump required: `IFACE_VERSION = 52` and `flick_ir::VERSION = 0.26.0` already cleanly reject pre-#1965 and #1965 artifacts before decoding incompatible payloads. |
| Held quantified constraints | #2194 | `52` | `0.27.0` | `[0.27.0, 0.28.0)` | `Constraint.quantified` (binders and premises) lets `ConstructorDecl.constraints` describe a held `forall`, so its dictionary count agrees with `Constructor.dicts`. An IR `0.26.0` reader would drop the field, so the IR minor moves. The `.iface` schema already carries `Type::Forall` in constructor schemes: `IFACE_VERSION` stays `52`. |
| Inline hints | `72b3eff87` | `53` | `0.28.0` | `[0.28.0, 0.29.0)` | `ItemKind::Value.inline` and the `inline` of an ABI value summary carry the `@inline` hint, so readers of the previous versions are refused by version rather than dropping the field. |
| Named parameters & as-patterns | #2278 / #2280 | `54` | `0.29.0` | `[0.29.0, 0.30.0)` | `.iface` v54 adds optional `param_name` on `fun` arrows (excluded from fingerprints); IR `0.29.0` adds `Pat::As(Box<Pat>, String)` so older readers fail closed by version. |
| Unified effects & contravariant stage lifts | #2279 | `55` | `0.30.0` | `[0.30.0, 0.31.0)` | `.iface` v55 adds sealed `Alloc`/`State`/`IO` impurity hierarchy and `ServiceImplIn` with unified pure/empty-row arrows; IR `0.30.0` adds contravariant `param: Option<Box<Lift>>` on `Lift::Stage`. |
| Budgeted arenas | #2036 | `55` | `0.31.0` | `[0.31.0, 0.32.0)` | IR `0.31.0` adds `Intrinsic::Arena` (`ArenaIntrinsic`) for budgeted arenas and their buffers, so older readers are refused by version rather than misreading an unknown intrinsic; `.iface` is unchanged. |
| Storage capability contracts | #1280 | `56` | `0.31.0` | `[0.31.0, 0.32.0)` | `.iface` v56 adds the `capabilities` contracts (`Send`, `Share`, `DeepImmutable`) an opaque type publishes from its representation; a v55 reader would drop them and refuse capabilities the type has. IR is unchanged. |
| Buffer pools | #2037 | `56` | `0.32.0` | `[0.32.0, 0.33.0)` | IR `0.32.0` adds the buffer pool arena intrinsics and the pool slot storage operations, so older readers are refused by version; `.iface` is unchanged. |
| Storage requirements per reached item | #2381 | `56` | `0.33.0` | `[0.33.0, 0.34.0)` | IR `0.33.0` counts the storage capabilities of the items a program runs, not of every item of a module it reaches; a 0.32.0 component would count more and refuse the host's narrower capability list, so it is refused by version. The form is unchanged; `.iface` is unchanged. |
| Static reservations | #2039 | `56` | `0.34.0` | `[0.34.0, 0.35.0)` | IR `0.34.0` adds the arena intrinsic `StaticArea`, which makes the storage of a `Static.area`, so older readers are refused by version; `.iface` is unchanged. |
| Owner element in capture rows | #1280 | `57` | `0.34.0` | `[0.34.0, 0.35.0)` | `.iface` v57 writes the owner element (`^owner-local`) into capture rows: every written qualifier but `^{}` admits storage only its owner may use, and a v56 reader would take `^{s}` as ruling it out. IR is unchanged. |
| Canonical pure arrows | #2350 | `58` | `0.34.0` | `[0.34.0, 0.35.0)` | `.iface` v58 stores every solved pure arrow in one canonical form (`effects` omitted) with `"stage": "runtime"` for runtime-staged empty-row arrows (such as service operations); a v57 reader would drop `stage` and treat those operations as pure. IR is unchanged. |
| Borrowed foreign arguments | #2580 | `59` | `0.34.0` | `[0.34.0, 0.35.0)` | `.iface` v59 lists the arguments each foreign function borrows (`lends`), so an importer keeps what `retention call` lends; a v58 reader would drop the list and take a lent linear value as consumed. IR is unchanged. |
| Allocation-free functions | #2014 | `59` | `0.35.0` | `[0.35.0, 0.36.0)` | IR `0.35.0` adds `Exports.no_alloc`, the `@no_alloc` demands a backend confirms or refuses. An older reader would drop them and build a function nobody checked, so it is refused by version; `.iface` is unchanged. |
| Guaranteed host stack buffers | #2038 | `59` | `0.36.0` | `[0.36.0, 0.37.0)` | IR `0.36.0` adds `MemoryPlace::{HostStack, VmFrame}` and `StorageOp::StackBuffer*` (`memory.host-stack`), so older readers cannot silently drop host stack placement obligations; `.iface` is unchanged. |
| State machines of a module | #925 | `60` | `0.36.0` | `[0.36.0, 0.37.0)` | `.iface` v60 lists the `machine` blocks of a module (`machines`): graph, digest and, when published, the rules. A v59 reader would report that the module has none. IR is unchanged. |
| States inside others | #2419 | `61` | `0.36.0` | `[0.36.0, 0.37.0)` | The machine of a module in `.iface` v61 may have states inside others, entry and exit commands, internal events and limits, with the rules as the block has them beside the transitions. A v60 reader would take such a machine as a flat one. IR is unchanged. |
| Bytes at a foreign call | #2063 | `61` | `0.37.0` | `[0.37.0, 0.38.0)` | IR `0.37.0` adds `Shape::Bytes` and `Shape::Lent`: which parts of a foreign call are bytes to copy and which a loan of a range. An older reader would hand a host the runtime's own value, so it is refused by version; `.iface` is unchanged. |
| Types of lemmas | — | `62` | `0.37.0` | `[0.37.0, 0.38.0)` | `.iface` v62 gives each proof of a module its type as a lemma (`lemmas`): the types of its parameters, a proof of each premise and the proof of its goal. A v62 reader would take the lemma at arguments of other types, which proves `True = False`, so it is refused by version. IR is unchanged. |
| Operations of a record | #2889 | `62` | `0.38.0` | `[0.38.0, 0.39.0)` | IR `0.38.0` adds `Handled.record`: whether the operations are the fields of a record, as `provide S impl` gives them, and so fail where the program calls them. An older reader would take the failure to the handler, so it is refused by version; `.iface` is unchanged. |

## Fixture Matrix

### `.iface` fixtures (verified by `flick-core::iface::quantified_compat_tests`)

- `iface_v51_pre1965_plain.json` — pre-#1965 v51 plain class interface; rejected by the v62 reader with `` `iface-version` 51 is not supported; this compiler reads 62 ``.
- `iface_v51_1965_quantified.json` — #1965 v51 quantified superclass interface; rejected by the v62 reader with `` `iface-version` 51 is not supported; this compiler reads 62 ``.
- `iface_v52_quantified.json` — v52 quantified superclass interface, written before value summaries carried inline hints; rejected by the v62 reader with `` `iface-version` 52 is not supported; this compiler reads 62 ``.
- `iface_v53_quantified.json` — v53 quantified superclass interface, written before optional `param_name` on `fun`; rejected by the v62 reader with `` `iface-version` 53 is not supported; this compiler reads 62 ``.
- `iface_v54_quantified.json` — v54 quantified superclass interface, written before unified effects (`#2279`); rejected by the v62 reader with `` `iface-version` 54 is not supported; this compiler reads 62 ``.
- `iface_v55_quantified.json` — v55 quantified superclass interface, written before storage capability contracts (`#1280`); rejected by the v62 reader with `` `iface-version` 55 is not supported; this compiler reads 62 ``.
- `iface_v56_quantified.json` — v56 quantified superclass interface, written before the owner element in capture rows (`#1280`); rejected by the v62 reader with `` `iface-version` 56 is not supported; this compiler reads 62 ``.
- `iface_v57_quantified.json` — v57 quantified superclass interface, written before canonical pure arrows with `stage` (`#2350`); rejected by the v62 reader with `` `iface-version` 57 is not supported; this compiler reads 62 ``.
- `iface_v58_quantified.json` — v58 quantified superclass interface, written before the borrowed arguments of foreign functions (`#2580`); rejected by the v62 reader with `` `iface-version` 58 is not supported; this compiler reads 62 ``.
- `iface_v59_quantified.json` — v59 quantified superclass interface, written before the state machines of a module (`#925`); rejected by the v62 reader with `` `iface-version` 59 is not supported; this compiler reads 62 ``.
- `iface_v60_quantified.json` — v60 quantified superclass interface, written before the states inside others of a machine (`#2419`); rejected by the v62 reader with `` `iface-version` 60 is not supported; this compiler reads 62 ``.
- `iface_v61_quantified.json` — v61 quantified superclass interface, written before the types of lemmas; rejected by the v62 reader with `` `iface-version` 61 is not supported; this compiler reads 62 ``.
- `iface_v62_quantified.json` — current v62 quantified superclass interface (`Compat.Quant`: higher-kinded `MonadTrans`, `ReaderT` instances + ABI superclass slots, `linear` `LinWrap`, capture-qualified `CapLift`, and `type module TransContract`); accepted by the v62 reader, roundtrips identically, and checks `Compat.Use` from `.iface` alone.
- A GADT constructor holding a quantified constraint (`flick-core::iface::quantified_gadt_compat_tests`) writes and reads back the same v62 interface, and another module builds and matches the constructor from that interface alone.
- `iface_v63_future_unknown_form.json` — future v63 interface with unknown `Form` variant; rejected by the v62 reader with `` `iface-version` 63 is not supported; this compiler reads 62 `` rather than an opaque deserialization error.

### Portable IR fixtures (verified by `flick-ir::program::tests`)

- `ir_0_24_pre1965_plain.json` — pre-#1965 IR `0.24.0`; rejected with `Error::Version { found: "0.24.0" }` in JSON and CBOR.
- `ir_0_25_1965_quantified.json` — #1965 IR `0.25.0` (`Dict::Lambda`/`Dict::Apply`); rejected with `Error::Version { found: "0.25.0" }` in JSON and CBOR.
- `ir_0_26_quantified.json` — quantified superclass IR `0.26.0`; rejected with `Error::Version { found: "0.26.0" }` in JSON and CBOR.
- `ir_0_27_quantified.json` and `ir_0_27_quantified_gadt.json` — IR `0.27.0` with quantified superclasses and held constraints, rejected with `Error::Version` in JSON and CBOR.
- `ir_0_28_quantified.json` and `ir_0_28_quantified_gadt.json` — IR `0.28.0` before `Pat::As`, rejected with `Error::Version { found: "0.28.0" }` in JSON and CBOR.
- `ir_0_29_quantified.json` and `ir_0_29_quantified_gadt.json` — IR `0.29.0` before contravariant `Lift::Stage.param`, rejected with `Error::Version { found: "0.29.0" }` in JSON and CBOR.
- `ir_0_30_quantified.json` and `ir_0_30_quantified_gadt.json` — IR `0.30.0` before the budgeted arena intrinsics, rejected with `Error::Version { found: "0.30.0" }` in JSON and CBOR.
- `ir_0_31_quantified.json` and `ir_0_31_quantified_gadt.json` — IR `0.31.0` before the buffer pool intrinsics, rejected with `Error::Version { found: "0.31.0" }` in JSON and CBOR.
- `ir_0_32_quantified.json` and `ir_0_32_quantified_gadt.json` — IR `0.32.0`, which counted storage requirements per reached module, rejected with `Error::Version { found: "0.32.0" }` in JSON and CBOR.
- `ir_0_33_quantified.json` and `ir_0_33_quantified_gadt.json` — IR `0.33.0` before the static area intrinsic, rejected with `Error::Version { found: "0.33.0" }` in JSON and CBOR.
- `ir_0_34_quantified.json` and `ir_0_34_quantified_gadt.json` — IR `0.34.0` before the `@no_alloc` demands, rejected with `Error::Version { found: "0.34.0" }` in JSON and CBOR.
- `ir_0_35_quantified.json` and `ir_0_35_quantified_gadt.json` — IR `0.35.0` before host stack buffer storage operations, rejected with `Error::Version { found: "0.35.0" }` in JSON and CBOR.
- `ir_0_36_quantified.json` and `ir_0_36_quantified_gadt.json` — IR `0.36.0` before bytes and loans at a foreign call, rejected with `Error::Version { found: "0.36.0" }` in JSON and CBOR.
- `ir_0_37_quantified.json` and `ir_0_37_quantified_gadt.json` — IR `0.37.0` before the operations of a record, rejected with `Error::Version { found: "0.37.0" }` in JSON and CBOR.
- `ir_0_38_quantified.json` — current IR `0.38.0` (`Dict::Lambda` in `InstanceInfo.supers`, `Dict::Apply` in `ExprKind::Method`, `Pat::As`, contravariant `Lift::Stage.param`); accepted in JSON and CBOR, roundtrips losslessly, and passes `flick_ir::validate`.
- `ir_0_38_quantified_gadt.json` — current IR `0.38.0` emitted for a GADT constructor holding `forall a. Eq a => Eq (f a)`: a quantified `ConstructorDecl.constraints` entry, the `Dict::Lambda` a construction stores and the held dictionary a match binds; accepted, roundtrips and validates like the previous fixture.
- `ir_0_39_future_unknown_dict.json` — future IR `0.39.0` with unknown `Dict` variant; rejected with `Error::Version { found: "0.39.0" }` in JSON and CBOR.
- `ir_0_38_malformed_unknown_dict.json` — same-version IR `0.38.0` with unknown `Dict` variant; rejected with `Error::Format(...)` in JSON and CBOR.
