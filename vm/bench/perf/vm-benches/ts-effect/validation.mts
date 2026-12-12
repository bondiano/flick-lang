// Non-budgeted TypeScript + Effect comparison point for the Validation benchmark.
import { Context, Data, Effect } from "../../../../../packages/effect-ts/node_modules/effect/dist/index.js";

class Config extends Context.Service<Config, { readonly limit: () => Effect.Effect<number> }>()("Bench/Config") {}
class Policy extends Context.Service<Policy, { readonly validate: (x: number) => Effect.Effect<number> }>()("Bench/Policy") {}
class BadInput extends Data.TaggedError("BadInput")<{ readonly raw: number }> {}

const deriveLimit = (seed: number): number => {
  let acc = seed;
  for (let k = 1; k <= 20; k++) {
    acc = (acc + k * 3) | 0;
  }
  return acc;
};

const checkRow = (maxAllowed: number, raw: number): Effect.Effect<number, BadInput> =>
  raw < 0 || raw > maxAllowed ? Effect.fail(new BadInput({ raw })) : Effect.succeed((raw * 3 + 7) | 0);

const validateUnitPolicy = (n: number, seed: number): Effect.Effect<number, never, Config> =>
  Effect.gen(function* () {
    const config = yield* Config;
    let state = seed;
    let acc = 0;
    for (let i = 0; i < n; i++) {
      state = (state * 173 + 13849) % 65521;
      const cap = yield* config.limit();
      const raw = (state % 1200) - 100;
      const val = yield* Effect.catchTag(checkRow(cap, raw), "BadInput", (err) => Effect.succeed((0 - err.raw) | 0));
      acc = (acc + val) | 0;
    }
    return acc;
  });

const validateScalarPolicy = (n: number, seed: number): Effect.Effect<number, never, Policy> =>
  Effect.gen(function* () {
    const policy = yield* Policy;
    let state = seed;
    let acc = 0;
    for (let i = 0; i < n; i++) {
      state = (state * 173 + 13849) % 65521;
      const raw = (state % 5000) - 500;
      acc = (acc + (yield* policy.validate(raw))) | 0;
    }
    return acc;
  });

const runUnitPolicy = (n: number, seed: number): Effect.Effect<number> =>
  Effect.provideService(validateUnitPolicy(n, seed), Config, {
    limit: () => Effect.sync(() => deriveLimit(400)),
  });

const runScalarPolicy = (n: number, seed: number): Effect.Effect<number> => {
  const minBound = 10;
  const maxBound = 4000;
  const weight = 3;
  return Effect.provideService(validateScalarPolicy(n, seed), Policy, {
    validate: (x) =>
      Effect.succeed(
        x < minBound
          ? (minBound * weight) | 0
          : x > maxBound
            ? (maxBound * weight) | 0
            : ((x + minBound) * weight) | 0,
      ),
  });
};

const program = Effect.gen(function* () {
  const unitSum = yield* runUnitPolicy(10_000, 12_345);
  const scalarSum = yield* runScalarPolicy(10_000, 12_345);
  return `${unitSum} ${scalarSum}`;
});

console.log(Effect.runSync(program));
