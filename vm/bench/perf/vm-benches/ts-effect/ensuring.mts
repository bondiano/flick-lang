// Non-budgeted TypeScript + Effect comparison point for the Ensuring benchmark.
import { Effect, Ref } from "../../../../../packages/effect-ts/node_modules/effect/dist/index.js";

const count = Number(process.argv[2] ?? 200_000);

const program = Effect.gen(function* () {
  const closed = yield* Ref.make(0);
  let sum = 0;
  for (let left = count; left > 0; left--) {
    const body = Effect.sync(() => (left * 173 + 13849) % 65521);
    const n = yield* Effect.ensuring(body, Ref.update(closed, (at) => at + 1));
    sum = (sum * 31 + n) % 1000003;
  }
  return `${sum} ${yield* Ref.get(closed)}`;
});
console.log(await Effect.runPromise(program));
