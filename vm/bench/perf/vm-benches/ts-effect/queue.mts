// Non-budgeted TypeScript + Effect comparison point for the Queue benchmark.
import { Cause, Effect, Queue } from "../../../../../packages/effect-ts/node_modules/effect/dist/index.js";

const count = Number(process.argv[2] ?? 200_000);

const program = Effect.gen(function* () {
  const queue = yield* Queue.bounded<number, Cause.Done>(16);
  yield* Effect.forkChild(
    Effect.gen(function* () {
      for (let at = 0; at < count; at++) yield* Queue.offer(queue, at);
      yield* Queue.end(queue);
    }),
  );
  let sum = 0;
  const receive = Effect.gen(function* () {
    while (true) sum = (sum * 31 + (yield* Queue.take(queue))) % 1000003;
  });
  yield* Effect.catchCause(receive, () => Effect.void);
  return sum;
});
console.log(String(await Effect.runPromise(program)));
