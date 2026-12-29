// Preloaded by flick run --devtools to send spans and debug logs.
import { Effect, Layer, References } from "effect";

import { devToolsLayer } from "../effect/devtools/DevTools.ts";
import { aroundMain } from "../entry.ts";
import { env } from "../host.ts";

const layer = Layer.merge(
  devToolsLayer(env("FLICK_DEVTOOLS") ?? "ws://localhost:34437"),
  Layer.succeed(References.MinimumLogLevel, "Debug"),
);

aroundMain((program) => Effect.provide(program, layer));
