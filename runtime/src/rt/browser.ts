import { mount } from "@flick-lang/runtime/browser";
import type { Result } from "../core/data.ts";
import { promiseFacade } from "./facade.ts";

export interface BrowserConfig {
  readonly id: string;
  readonly app: object;
  readonly project: unknown;
  readonly validate: unknown;
  readonly execute: unknown;
}

type Facade = (fn: unknown, arity: number) => (...args: unknown[]) => Promise<Result<unknown, unknown>>;

// Both runtimes supply cancellable task runners. A response from a closed
// root must never reach the next program mounted in the same container.
export const connect = ({ id, app, project, validate, execute }: BrowserConfig, facade: Facade): (() => void) => {
  const container = document.getElementById(id);
  if (!container) throw new Error("Missing browser root #" + id);
  const run = facade(execute, 1);
  const root = mount(container, app, {
    project, validate,
    onCommand(command, signal) {
      run(command, { signal }).then(result => {
        if (signal.aborted) return;
        if (result._tag === "Failure") throw result.failure;
        root.send(result.success);
      }).catch((error: unknown) => {
        if (!signal.aborted) {
          root.close();
          console.error(error);
        }
      });
    },
  });
  return () => root.close();
};

export const browserMount = (config: BrowserConfig): (() => void) => connect(config, promiseFacade);
