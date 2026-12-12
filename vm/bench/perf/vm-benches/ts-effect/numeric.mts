// Non-budgeted TypeScript + Effect comparison point for the Numeric benchmark.
import { Effect } from "../../../../../packages/effect-ts/node_modules/effect/dist/index.js";

const sumMod7 = (n: number): number => {
  let i = n;
  let acc = 0;
  while (i > 0) {
    acc = (acc + (i % 7)) | 0;
    i -= 1;
  }
  return acc;
};

const program = Effect.sync(() => sumMod7(1_000_000));
console.log(String(Effect.runSync(program)));
