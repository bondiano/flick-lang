// Non-budgeted TypeScript + Effect comparison point for the Stream benchmark.
import { Context, Effect } from "../../../../../packages/effect-ts/node_modules/effect/dist/index.js";

class Source extends Context.Service<Source, { readonly piece: (at: number) => Effect.Effect<number> }>()(
  "Source",
) {}
class View extends Context.Service<View, { readonly paint: (piece: number) => Effect.Effect<number> }>()(
  "View",
) {}

const answer = Effect.fnUntraced(function* (id: number, length: number) {
  const source = yield* Source;
  const view = yield* View;
  let state = id;
  for (let at = 0; at < length; at++) {
    const piece = yield* source.piece(state + at);
    const width = yield* view.paint(piece);
    state = (state * 31 + piece + width) % 1000003;
  }
  return state;
});

const painted = (id: number, length: number) =>
  Effect.suspend(() => {
    const pieces: number[] = [];
    return answer(id, length).pipe(
      Effect.provideService(Source, { piece: (at) => Effect.sync(() => (at * 173 + 13849) % 65521) }),
      Effect.provideService(View, {
        paint: (piece) =>
          Effect.sync(() => {
            pieces.push(piece);
            return [piece % 7, piece % 11, piece % 13].reduce((a, b) => a + b, 0);
          }),
      }),
      Effect.map((state) => pieces.reduceRight((rest, piece) => (rest * 3 + piece) % 1000003, state)),
    );
  });

const program = Effect.forEach(
  Array.from({ length: 200 }, (_, id) => id),
  (id) => painted(id, 500),
  { concurrency: 4 },
).pipe(Effect.map((answers) => answers.reduce((sum, n) => (sum * 31 + n) % 1000003, 0)));
console.log(String(await Effect.runPromise(program)));
