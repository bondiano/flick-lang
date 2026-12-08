// Live `Host.*` service implementations: re-exported from `../entry.ts` so the
// launcher loads one runtime module while keeping `@flick-lang/runtime/rt/runner/host` intact.
export {
  type HostService,
  browserLiveServices,
  hostArguments,
  hostClock,
  hostClockHooks,
  hostConsole,
  hostEnvironment,
  hostLiveServices,
  hostProcess,
  hostRandom,
  hostRandomHooks,
  processHooks,
  processSpawn,
  withHost,
} from "../entry.ts";
