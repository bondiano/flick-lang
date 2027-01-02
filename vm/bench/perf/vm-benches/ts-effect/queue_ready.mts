// Non-budgeted TypeScript + Effect comparison point for the QueueReady benchmark.
import { Effect, Queue } from "../../../../../packages/effect-ts/node_modules/effect/dist/index.js";

const count = Number(process.argv[2] ?? 200_000);

const program = Effect.gen(function* () {
  const queue = yield* Queue.bounded<number>(16);
  let sum = 0;
  for (let from = 0; from < count; from += 16) {
    for (let at = from; at < from + 16; at++) yield* Queue.offer(queue, at);
    for (let left = 16; left > 0; left--) sum = (sum * 31 + (yield* Queue.take(queue))) % 1000003;
  }
  return sum;
});
console.log(String(await Effect.runPromise(program)));
