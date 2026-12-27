//! Synthetic `$rt` global resolution for `Path`, `DateTime`, `Graph`, `Config`, `Arbitrary`, `Layer`, and `Prelude`.

use flick_ir::memory::{
    ArbitraryIntrinsic, AsyncIntrinsic, BigDecimalIntrinsic, BigIntIntrinsic, BytesIntrinsic,
    ConfigIntrinsic, DateTimeIntrinsic, DurationIntrinsic, GraphIntrinsic, HamtIntrinsic,
    HostPrimitive, Intrinsic, LayerIntrinsic, PathIntrinsic, QueueIntrinsic, StringIntrinsic,
};

pub(super) fn ext_rt_intrinsic(name: &str) -> Option<Intrinsic> {
    let exact = match name {
        "Show" => Some(Intrinsic::Show),
        "String.Length" => Some(Intrinsic::StringLength),
        "String.CharCodeAt" => Some(Intrinsic::String(StringIntrinsic::CharCodeAt)),
        "String.Slice" => Some(Intrinsic::String(StringIntrinsic::Slice)),
        "String.ReplaceAll" => Some(Intrinsic::String(StringIntrinsic::ReplaceAll)),
        "String.ToLowerCase" => Some(Intrinsic::String(StringIntrinsic::ToLower)),
        "Bytes.EncodeUtf8" => Some(Intrinsic::Bytes(BytesIntrinsic::EncodeUtf8)),
        "Bytes.ToList" => Some(Intrinsic::Bytes(BytesIntrinsic::ToList)),
        "Bytes.Utf8Encode" => Some(Intrinsic::Bytes(BytesIntrinsic::LegacyUtf8Encode)),
        "Bytes.Utf8Decode" => Some(Intrinsic::Bytes(BytesIntrinsic::LegacyUtf8Decode)),
        "Layer.Succeed" => Some(Intrinsic::LayerSucceed),
        "Layer.Run" => Some(Intrinsic::LayerRun),
        "Prelude.FromResult" => Some(Intrinsic::FromResult),
        "Prelude.Raise" => Some(Intrinsic::Raise),
        "Effect.Exit" => Some(Intrinsic::EffectExit),
        "ScopeCurrent" => Some(Intrinsic::ScopeCurrent),
        "AcquireRelease" => Some(Intrinsic::AcquireRelease),
        "Host.RandomNext" => Some(Intrinsic::Host(HostPrimitive::RandomNext)),
        "Host.CurrentTimeMillis" => Some(Intrinsic::Host(HostPrimitive::CurrentTimeMillis)),
        "Host.CurrentTimeNanos" => Some(Intrinsic::Host(HostPrimitive::CurrentTimeNanos)),
        "Host.MonotonicTimeNanos" => Some(Intrinsic::Host(HostPrimitive::MonotonicTimeNanos)),
        "BigInt.FromString" => Some(Intrinsic::BigInt(BigIntIntrinsic::FromString)),
        "BigDecimal.FromInteger" => Some(Intrinsic::BigDecimal(BigDecimalIntrinsic::FromInteger)),
        "BigDecimal.Scale" => Some(Intrinsic::BigDecimal(BigDecimalIntrinsic::Scale)),
        _ => None,
    };
    if exact.is_some() {
        return exact;
    }
    let (prefix, op) = name.split_once('.')?;
    match prefix {
        "HostService" => {
            super::std_host_vm::host_service_intrinsic_by_name(op).map(Intrinsic::HostService)
        }
        "Layer" => layer_intrinsic_by_name(op).map(Intrinsic::Layer),
        "Duration" => duration_intrinsic_by_name(op).map(Intrinsic::Duration),
        "Async" => async_intrinsic_by_name(op).map(Intrinsic::Async),
        "Path" => path_intrinsic_by_name(op).map(Intrinsic::Path),
        "DateTime" => datetime_intrinsic_by_name(op).map(Intrinsic::DateTime),
        "Graph" => graph_intrinsic_by_name(op).map(Intrinsic::Graph),
        "Config" => config_intrinsic_by_name(op).map(Intrinsic::Config),
        "Arbitrary" => arbitrary_intrinsic_by_name(op).map(Intrinsic::Arbitrary),
        "Queue" => queue_intrinsic_by_name(op).map(Intrinsic::Queue),
        "Hamt" => hamt_intrinsic_by_name(op).map(Intrinsic::Hamt),
        _ => None,
    }
}

pub(super) fn hamt_intrinsic_by_name(name: &str) -> Option<HamtIntrinsic> {
    use HamtIntrinsic as H;
    Some(match name {
        "IsPrimDict" => H::IsPrimDict,
        "LookupBucket" => H::LookupBucket,
        "InsertFresh" => H::InsertFresh,
        "SetBucket" => H::SetBucket,
        "Size" => H::Size,
        "Collect" => H::Collect,
        "Build" => H::Build,
        "PrimInsert" => H::PrimInsert,
        "PrimRemove" => H::PrimRemove,
        "PrimGet" => H::PrimGet,
        "PrimHas" => H::PrimHas,
        "PrimInsertMany" => H::PrimInsertMany,
        "PrimRemoveMany" => H::PrimRemoveMany,
        "PrimUnion" => H::PrimUnion,
        "SessionBegin" => H::SessionBegin,
        "SessionIsPrim" => H::SessionIsPrim,
        "SessionWitness" => H::SessionWitness,
        "SessionPrimInsert" => H::SessionPrimInsert,
        "SessionPrimRemove" => H::SessionPrimRemove,
        "SessionPrimGet" => H::SessionPrimGet,
        "SessionLookupBucket" => H::SessionLookupBucket,
        "SessionInsertFresh" => H::SessionInsertFresh,
        "SessionSetBucket" => H::SessionSetBucket,
        "SessionFreeze" => H::SessionFreeze,
        "SessionAbort" => H::SessionAbort,
        "TrieSessionBegin" => H::TrieSessionBegin,
        "TrieSessionInsert" => H::TrieSessionInsert,
        "TrieSessionRemove" => H::TrieSessionRemove,
        "TrieSessionGet" => H::TrieSessionGet,
        "TrieSessionFreeze" => H::TrieSessionFreeze,
        "TrieSessionAbort" => H::TrieSessionAbort,
        "HashRingSessionBegin" => H::HashRingSessionBegin,
        "HashRingSessionKey" => H::HashRingSessionKey,
        "HashRingSessionAdd" => H::HashRingSessionAdd,
        "HashRingSessionRemove" => H::HashRingSessionRemove,
        "HashRingSessionFreeze" => H::HashRingSessionFreeze,
        "HashRingSessionAbort" => H::HashRingSessionAbort,
        _ => return None,
    })
}

fn layer_intrinsic_by_name(name: &str) -> Option<LayerIntrinsic> {
    use LayerIntrinsic as L;
    Some(match name {
        "OwnerNew" => L::OwnerNew,
        "OwnerRun" => L::OwnerRun,
        "OwnerClose" => L::OwnerClose,
        "EnvCapture" => L::EnvCapture,
        "EnvRun" => L::EnvRun,
        "ProvideContext" => L::LayerProvideContext,
        "LookupService" => L::LayerLookupService,
        "Build" => L::LayerBuild,
        "ContextMake" => L::ContextMake,
        "ContextReference" => L::ContextReference,
        "ContextRead" => L::ContextRead,
        "ContextWithReference" => L::ContextWithReference,
        _ => return None,
    })
}

fn duration_intrinsic_by_name(name: &str) -> Option<DurationIntrinsic> {
    use DurationIntrinsic as D;
    Some(match name {
        "Millis" => D::Millis,
        "ToMillis" => D::ToMillis,
        "IsPositive" => D::IsPositive,
        _ => return None,
    })
}

fn async_intrinsic_by_name(name: &str) -> Option<AsyncIntrinsic> {
    use AsyncIntrinsic as A;
    Some(match name {
        "FiberSpawn" => A::FiberSpawn,
        "FailureInspect" => A::FailureInspect,
        "RaceFirst" => A::RaceFirst,
        "TimeoutOrElse" => A::TimeoutOrElse,
        "EffectYieldNow" => A::EffectYieldNow,
        "EffectSleep" => A::EffectSleep,
        "EffectNever" => A::EffectNever,
        _ => return None,
    })
}

fn config_intrinsic_by_name(name: &str) -> Option<ConfigIntrinsic> {
    use ConfigIntrinsic as C;
    Some(match name {
        "ConfigCase" => C::ConfigCase,
        "ParseDotEnv" => C::ParseDotEnv,
        "ParseUrl" => C::ParseUrl,
        "ParseDate" => C::ParseDate,
        "DecodeByteSize" => C::DecodeByteSize,
        "DecodeNumber" => C::DecodeNumber,
        "SegmentInfo" => C::SegmentInfo,
        "UnknownNode" => C::UnknownNode,
        "EnvNode" => C::EnvNode,
        _ => return None,
    })
}

fn arbitrary_intrinsic_by_name(name: &str) -> Option<ArbitraryIntrinsic> {
    use ArbitraryIntrinsic as A;
    Some(match name {
        "HashSeed" => A::HashSeed,
        "AttemptRandom" => A::AttemptRandom,
        "XoshiroNext" => A::XoshiroNext,
        "XoshiroDouble" => A::XoshiroDouble,
        "RandomInt" => A::RandomInt,
        "RandomNumber" => A::RandomNumber,
        "RandomBigIntBiased" => A::RandomBigIntBiased,
        "RandomDecimal" => A::RandomDecimal,
        "RandomString" => A::RandomString,
        "RandomCodePointString" => A::RandomCodePointString,
        "ShrinkNumber" => A::ShrinkNumber,
        "ShrinkBigInt" => A::ShrinkBigInt,
        "ShrinkDecimalCands" => A::ShrinkDecimalCands,
        "DecimalMidpoint" => A::DecimalMidpoint,
        "ShrinkString" => A::ShrinkString,
        "NumberBounds" => A::NumberBounds,
        "ExtractConstraint" => A::ExtractConstraint,
        "MergeConstraint" => A::MergeConstraint,
        "FormatSpaced" => A::FormatSpaced,
        "MakeDuration" => A::MakeDuration,
        "IsNonNegativeDuration" => A::IsNonNegativeDuration,
        "MakeZonedDateTime" => A::MakeZonedDateTime,
        "MakeZone" => A::MakeZone,
        "JsString" => A::JsString,
        "QuoteJson" => A::QuoteJson,
        _ => return None,
    })
}

fn path_intrinsic_by_name(name: &str) -> Option<PathIntrinsic> {
    use PathIntrinsic as P;
    Some(match name {
        "Basename" => P::Basename,
        "BasenameWithout" => P::BasenameWithout,
        "Dirname" => P::Dirname,
        "Extname" => P::Extname,
        "Format" => P::Format,
        "FromFileUrl" => P::FromFileUrl,
        "IsAbsolute" => P::IsAbsolute,
        "Join" => P::Join,
        "Normalize" => P::Normalize,
        "Parse" => P::Parse,
        "Relative" => P::Relative,
        "Resolve" => P::Resolve,
        "ResolveWithin" => P::ResolveWithin,
        "ToFileUrl" => P::ToFileUrl,
        "ToNamespacedPath" => P::ToNamespacedPath,
        _ => return None,
    })
}

fn datetime_intrinsic_by_name(name: &str) -> Option<DateTimeIntrinsic> {
    use DateTimeIntrinsic as D;
    Some(match name {
        "IsUtc" => D::IsUtc,
        "ToEpochMillis" => D::ToEpochMillis,
        "WithEpochMillis" => D::WithEpochMillis,
        "UnsafeFromEpochMillis" => D::UnsafeFromEpochMillis,
        "Compare" => D::Compare,
        _ => return None,
    })
}

fn graph_intrinsic_by_name(name: &str) -> Option<GraphIntrinsic> {
    use GraphIntrinsic as G;
    Some(match name {
        "ToSnapshot" => G::ToSnapshot,
        "GetNode" => G::GetNode,
        "GetEdge" => G::GetEdge,
        "UpdateNodeData" => G::UpdateNodeData,
        "UpdateEdgeData" => G::UpdateEdgeData,
        "ReplaceNodes" => G::ReplaceNodes,
        "ReplaceEdges" => G::ReplaceEdges,
        "FilterMapNodesApply" => G::FilterMapNodesApply,
        "FilterMapEdgesApply" => G::FilterMapEdgesApply,
        "Combine" => G::Combine,
        "ComplementPairs" => G::ComplementPairs,
        "ComplementBuild" => G::ComplementBuild,
        "LabelText" => G::LabelText,
        "ToGraphVizRender" => G::ToGraphVizRender,
        "ToMermaidRender" => G::ToMermaidRender,
        "MaximumFlow" => G::MaximumFlow,
        "MinimumCut" => G::MinimumCut,
        "MinimumSpanningForest" => G::MinimumSpanningForest,
        "Dijkstra" => G::Dijkstra,
        "Astar" => G::Astar,
        "BellmanFord" => G::BellmanFord,
        "FloydWarshall" => G::FloydWarshall,
        "AllShortestPaths" => G::AllShortestPaths,
        "JsonDecode" => G::JsonDecode,
        "JsonEncode" => G::JsonEncode,
        _ => return None,
    })
}

pub(super) fn queue_intrinsic_by_name(name: &str) -> Option<QueueIntrinsic> {
    use QueueIntrinsic as Q;
    Some(match name {
        "New" => Q::New,
        "OfferFast" => Q::OfferFast,
        "OfferPark" => Q::OfferPark,
        "OfferAllFast" => Q::OfferAllFast,
        "TakeFast" => Q::TakeFast,
        "TakeStep" => Q::TakeStep,
        "PeekFast" => Q::PeekFast,
        "PeekStep" => Q::PeekStep,
        "TakeAllStep" => Q::TakeAllStep,
        "TakeUpTo" => Q::TakeUpTo,
        "Clear" => Q::Clear,
        "Finish" => Q::Finish,
        "ParkTake" => Q::ParkTake,
        "DrainTakes" => Q::DrainTakes,
        "CancelOffer" => Q::CancelOffer,
        "CancelTake" => Q::CancelTake,
        "DoneDeferred" => Q::DoneDeferred,
        "Size" => Q::Size,
        "IsFull" => Q::IsFull,
        _ => return None,
    })
}
