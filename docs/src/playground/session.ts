// What each request says about the module's surroundings, given to a session
// once: the official packages it sees, and the other modules of its project.
import { registerBundled, type Registry } from "./bundled-packages.ts";
import { PROJECT } from "./diagnostics.ts";

interface Selecting extends Registry {
  select_packages(names: Array<string>): unknown;
}

export class Surroundings<S extends Selecting> {
  readonly #make: () => S;
  #session: S | undefined;
  // the selection the session has, as the requests name it
  #selected = "std";
  #modules = "{}";

  constructor(make: () => S) {
    this.#make = make;
  }

  get session(): S {
    return this.#session ??= this.#make();
  }

  /** The session, seeing the official packages `packages`: one selection serves its check, queries and emit. */
  async select(packages: ReadonlyArray<string> = ["std"]): Promise<S> {
    const { session } = this;
    await registerBundled(session, packages);
    const key = packages.join(",");
    if (key !== this.#selected) {
      session.select_packages([...packages]);
      this.#selected = key;
    }
    return session;
  }

  /** Gives the session the modules a project's module can import: they are a package of their own to it. */
  surround(modules: Readonly<Record<string, string>> = {}): void {
    const next = JSON.stringify(modules);
    if (next === this.#modules) return;
    this.session.register_package(PROJECT, next);
    this.#modules = next;
  }
}
