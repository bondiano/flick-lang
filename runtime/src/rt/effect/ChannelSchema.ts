// The bindings of `ChannelSchema` on Flick's own runtime: each chunk is
// decoded or encoded as a list with the codec, failing with `SchemaError`.
import { fail, raise } from "../cause.ts";
import { codecDecode, codecEncode, codecList } from "../codec.ts";
import { type Run, asExit, exitOf } from "../fiber.ts";
import { SCHEMA_ERROR, type SchemaError, type SchemaIssue, type Witness } from "../schema_core.ts";
import {
  type Channel,
  Done,
  type Pull,
  channelOf,
  firstTypedError,
  fromTransform,
  isStep,
} from "../stream/pull.ts";
import { channelPipeTo } from "../stream/channel_core.ts";

const sanitizeIssue = (issue: SchemaIssue): SchemaIssue => {
  const msg = issue.message;
  if (msg.startsWith("expected ")) {
    const at = msg.indexOf(", got ");
    if (at >= 0) return { path: issue.path, message: msg.slice(0, at) };
  }
  if (msg.endsWith(" has no JSON form")) {
    return { path: issue.path, message: "expected a finite number" };
  }
  return issue;
};

const isSchemaError = (value: unknown): value is SchemaError =>
  typeof value === "object" &&
  value !== null &&
  Reflect.get(value, "_tag") === SCHEMA_ERROR &&
  Array.isArray(Reflect.get(value, "_0"));

function* codecPullStep(
  upstream: Pull,
  listCodec: Witness,
  encode: boolean,
): Run {
  const raw = upstream();
  const item = isStep(raw) ? yield raw : raw;
  if (item instanceof Done) return item;
  const exit = asExit(
    yield exitOf(() => (encode ? codecEncode(listCodec, item) : codecDecode(listCodec, item))),
  );
  if (exit.cause === undefined) return exit.value;
  const typed = firstTypedError(exit.cause);
  if (typed !== undefined && isSchemaError(typed[0])) {
    const cleaned: SchemaError = {
      _tag: SCHEMA_ERROR,
      _0: typed[0]._0.map(sanitizeIssue),
    };
    return raise(fail(cleaned));
  }
  return raise(exit.cause);
}

const channelCodec = (codec: Witness, encode: boolean): Channel => {
  const listCodec = codecList(codec);
  return fromTransform((upstream) => () => codecPullStep(upstream, listCodec, encode));
};

export const flickDecode = (codec: Witness): Channel => channelCodec(codec, false);
export const flickEncode = (codec: Witness): Channel => channelCodec(codec, true);

export const flickDuplex =
  (options: { readonly inputSchema: Witness; readonly outputSchema: Witness }) =>
  (self: Channel): Channel =>
    channelPipeTo(
      channelPipeTo(flickEncode(options.inputSchema), channelOf(self)),
      flickDecode(options.outputSchema),
    );
