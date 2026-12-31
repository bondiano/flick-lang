import { Effect } from "effect";
import * as Core from "@flick-lang/runtime/core/js_buffer";

export * from "@flick-lang/runtime/core/js_buffer";

export const jsBufferLend = <A>(...loan: Parameters<typeof Core.jsBufferLend<A>>): Effect.Effect<A> =>
  Effect.sync(() => Core.jsBufferLend(...loan));
