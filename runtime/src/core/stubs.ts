// What compiled code names but Flick's runtime does not implement: a built-in
// module still imports such a binding when it loads, and a build sends a
// call of one to the Effect adapter. Each throws when called.

// a JS function ignores the arguments it is called with beyond its parameters
const needsEffect =
  (name: string) =>
  (): never => {
    throw new Error(`\`${name}\` needs the Effect adapter, which this program does not load`);
  };

/** The `Effect` combinators compiled effectful code calls. */
export const Effect = /*#__PURE__*/ Object.freeze({
  gen: needsEffect("Effect.gen"),
  map: needsEffect("Effect.map"),
  succeed: needsEffect("Effect.succeed"),
  suspend: needsEffect("Effect.suspend"),
  sync: needsEffect("Effect.sync"),
});

/** A service tag: a built-in module declares its services when it loads. */
export const service = (key: string): Readonly<{ key: string }> => Object.freeze({ key });

export const awaitEff = /*#__PURE__*/ needsEffect("awaitEff");
export const bindEff = /*#__PURE__*/ needsEffect("bindEff");
export const codecBlock = /*#__PURE__*/ needsEffect("codecBlock");
export const codecField = /*#__PURE__*/ needsEffect("codecField");
export const codecRecord = /*#__PURE__*/ needsEffect("codecRecord");
export const codecFieldsEmpty = Object.freeze([]);
export const codecIgnoreExtra = /*#__PURE__*/ needsEffect("codecIgnoreExtra");
export const codecInt = /*#__PURE__*/ needsEffect("codecInt");
export const codecNumberFinite = /*#__PURE__*/ needsEffect("codecNumberFinite");
export const codecNumberLossless = /*#__PURE__*/ needsEffect("codecNumberLossless");
export const codecOptionNull = /*#__PURE__*/ needsEffect("codecOptionNull");
export const codecOptionNullish = /*#__PURE__*/ needsEffect("codecOptionNullish");
export const codecString = /*#__PURE__*/ needsEffect("codecString");
export const dslField = /*#__PURE__*/ needsEffect("dslField");
export const dslFieldEffect = /*#__PURE__*/ needsEffect("dslFieldEffect");
export const dslOnMissing = /*#__PURE__*/ needsEffect("dslOnMissing");
export const dslOnMissingEffect = /*#__PURE__*/ needsEffect("dslOnMissingEffect");
export const dslOptionalField = /*#__PURE__*/ needsEffect("dslOptionalField");
export const flatMapEff = /*#__PURE__*/ needsEffect("flatMapEff");
export const foreignAsync = /*#__PURE__*/ needsEffect("foreignAsync");
export const foreignEffect = /*#__PURE__*/ needsEffect("foreignEffect");
export const foreignSync = /*#__PURE__*/ needsEffect("foreignSync");
export const fromResult = /*#__PURE__*/ needsEffect("fromResult");
export const label = /*#__PURE__*/ needsEffect("label");
export const lazyDone = /*#__PURE__*/ needsEffect("lazyDone");
export const lazyForce = /*#__PURE__*/ needsEffect("lazyForce");
export const lazyMake = /*#__PURE__*/ needsEffect("lazyMake");
export const lazyMakeLocal = /*#__PURE__*/ needsEffect("lazyMakeLocal");
export const listEachEffect = /*#__PURE__*/ needsEffect("listEachEffect");
export const listFoldEffect = /*#__PURE__*/ needsEffect("listFoldEffect");
export const listMapEffect = /*#__PURE__*/ needsEffect("listMapEffect");
export const mapEff = /*#__PURE__*/ needsEffect("mapEff");
export const map2Eff = /*#__PURE__*/ needsEffect("map2Eff");
export const seqEachEffect = /*#__PURE__*/ needsEffect("seqEachEffect");
export const seqFoldEffect = /*#__PURE__*/ needsEffect("seqFoldEffect");
export const seqIn = /*#__PURE__*/ needsEffect("seqIn");
export const sync = /*#__PURE__*/ needsEffect("sync");
export const syncContext = /*#__PURE__*/ needsEffect("syncContext");
export const syncOperation = /*#__PURE__*/ needsEffect("syncOperation");
export const fiberContext = /*#__PURE__*/ needsEffect("fiberContext");
export const runIn = /*#__PURE__*/ needsEffect("runIn");
export const operation = /*#__PURE__*/ needsEffect("operation");
export const parallel = /*#__PURE__*/ needsEffect("parallel");
export const parallelAll = /*#__PURE__*/ needsEffect("parallelAll");
export const parallelExits = /*#__PURE__*/ needsEffect("parallelExits");
export const parallelResults = /*#__PURE__*/ needsEffect("parallelResults");
export const handle = /*#__PURE__*/ needsEffect("handle");
export const layerRun = /*#__PURE__*/ needsEffect("layerRun");
export const scopeRun = /*#__PURE__*/ needsEffect("scopeRun");
export const scopeCurrent = /*#__PURE__*/ needsEffect("scopeCurrent");
export const readOwnerEvidence = /*#__PURE__*/ needsEffect("readOwnerEvidence");
export const withOwnerEvidence = /*#__PURE__*/ needsEffect("withOwnerEvidence");
export const raceFirst = /*#__PURE__*/ needsEffect("raceFirst");
export const raceSuccess = /*#__PURE__*/ needsEffect("raceSuccess");
export const markInert = <A>(value: A): A => value;
export const schemaAdt = /*#__PURE__*/ needsEffect("schemaAdt");
export const schemaFlnCodec = /*#__PURE__*/ needsEffect("schemaFlnCodec");
export const schemaFloat32 = /*#__PURE__*/ needsEffect("schemaFloat32");
export const schemaInt8 = /*#__PURE__*/ needsEffect("schemaInt8");
export const schemaInt16 = /*#__PURE__*/ needsEffect("schemaInt16");
export const schemaInt64 = /*#__PURE__*/ needsEffect("schemaInt64");
export const schemaUInt8 = /*#__PURE__*/ needsEffect("schemaUInt8");
export const schemaUInt16 = /*#__PURE__*/ needsEffect("schemaUInt16");
export const schemaUInt32 = /*#__PURE__*/ needsEffect("schemaUInt32");
export const schemaUInt64 = /*#__PURE__*/ needsEffect("schemaUInt64");
export const schemaJsonCodec = /*#__PURE__*/ needsEffect("schemaJsonCodec");
export const routeCodec = /*#__PURE__*/ needsEffect("routeCodec");
export const routeWords = /*#__PURE__*/ needsEffect("routeWords");
export const routeNested = /*#__PURE__*/ needsEffect("routeNested");
export const formSpec = /*#__PURE__*/ needsEffect("formSpec");
export const syncExport = /*#__PURE__*/ needsEffect("syncExport");
export const schemaList = /*#__PURE__*/ needsEffect("schemaList");
export const schemaOption = /*#__PURE__*/ needsEffect("schemaOption");
export const schemaRedacted = /*#__PURE__*/ needsEffect("schemaRedacted");
export const scope = /*#__PURE__*/ needsEffect("scope");
export const succeed = /*#__PURE__*/ needsEffect("succeed");
export const timeout = /*#__PURE__*/ needsEffect("timeout");
export const timeoutOption = /*#__PURE__*/ needsEffect("timeoutOption");
export const tryWith = /*#__PURE__*/ needsEffect("tryWith");
export const within = /*#__PURE__*/ needsEffect("within");
