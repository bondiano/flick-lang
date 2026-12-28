import { type BrowserConfig, connect } from "@flick-lang/runtime/rt/browser";
import { Effect } from "effect";
import { promiseFacade } from "./stdlib/callbacks.ts";

// The release callback returned to Flick has an IO row. On this adapter
// Resource.bracket therefore expects it to return an Effect when called.
export const browserMount = (config: BrowserConfig): (() => Effect.Effect<void>) => {
  const close = connect(config, promiseFacade);
  return () => Effect.sync(close);
};
