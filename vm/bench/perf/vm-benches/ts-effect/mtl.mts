// Non-budgeted TypeScript + Effect comparison point for the MTL planner benchmark.
import { Context, Effect, Ref } from "../../../../../packages/effect-ts/node_modules/effect/dist/index.js";

interface PlanConfig {
  readonly budget: number;
  readonly overhead: number;
}

interface PlanState {
  readonly remaining: number;
  readonly completed: ReadonlyArray<string>;
}

class ConfigService extends Context.Service<ConfigService, PlanConfig>()("Bench/PlanConfig") {}
class StateService extends Context.Service<StateService, Ref.Ref<PlanState>>()("Bench/PlanState") {}

const CATALOG: ReadonlyArray<readonly [string, number]> = [
  ["docs", 20],
  ["tests", 30],
  ["lint", 10],
];

const lookupDuration = (name: string): number | undefined => {
  for (const [candidate, duration] of CATALOG) {
    if (candidate === name) return duration;
  }
  return undefined;
};

const schedule = (name: string): Effect.Effect<void, "stop", ConfigService | StateService> =>
  Effect.gen(function* () {
    const config = yield* ConfigService;
    const stateRef = yield* StateService;
    const state = yield* Ref.get(stateRef);
    const minutes = lookupDuration(name);
    if (minutes === undefined || minutes > state.remaining - config.overhead) {
      return yield* Effect.fail("stop" as const);
    }
    yield* Ref.set(stateRef, {
      remaining: state.remaining - config.overhead - minutes,
      completed: [...state.completed, name],
    });
  });

const plan = (config: PlanConfig, tasks: ReadonlyArray<string>): Effect.Effect<readonly [boolean, PlanState]> =>
  Effect.gen(function* () {
    const stateRef = yield* Ref.make<PlanState>({ remaining: config.budget, completed: [] });
    let ok = true;
    for (const name of tasks) {
      const stepped = yield* Effect.result(
        Effect.provideService(Effect.provideService(schedule(name), StateService, stateRef), ConfigService, config),
      );
      if (stepped._tag === "Failure") {
        ok = false;
        break;
      }
    }
    const finalState = yield* Ref.get(stateRef);
    return [ok, finalState] as const;
  });

const TASKS: ReadonlyArray<ReadonlyArray<string>> = [
  ["docs", "tests", "lint"],
  ["lint", "docs", "lint", "tests"],
  ["tests", "docs", "lint", "docs"],
  ["docs", "unknown", "lint"],
];

const runPlans = (rounds: number): Effect.Effect<number> =>
  Effect.gen(function* () {
    let checksum = 0;
    for (let i = 0; i < rounds; i++) {
      const cfg: PlanConfig = {
        budget: 50 + (i % 5) * 15,
        overhead: (Math.trunc(i / 5) % 3) * 5,
      };
      const [ok, state] = yield* plan(cfg, TASKS[i % 4]);
      checksum = (checksum + (ok ? 1000 : 0) + state.completed.length * 100 + Math.trunc(state.remaining)) | 0;
    }
    return checksum;
  });

console.log(String(Effect.runSync(runPlans(1000))));
