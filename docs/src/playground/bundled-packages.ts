// The official packages with a compiler plugin that a worker fetches when a
// module first sees them; `docs/scripts/bundle-packages.mjs` writes the files.
import { PluginComponent } from "./plugin-component.ts";

/** What a compiler session needs of a package that is not built into it. */
export interface Registry {
  register_package(name: string, sources: string): void;
  register_plugin(name: string, plugin: PluginComponent): void;
}

const FILES: Readonly<Record<string, { readonly sources: URL; readonly manifest: URL; readonly plugin: URL }>> = {
  ui: {
    sources: new URL("./wasm/ui-sources.json", import.meta.url),
    manifest: new URL("./wasm/ui-manifest.json", import.meta.url),
    plugin: new URL("./wasm/ui-plugin.wasm", import.meta.url),
  },
  machine: {
    sources: new URL("./wasm/machine-sources.json", import.meta.url),
    manifest: new URL("./wasm/machine-manifest.json", import.meta.url),
    plugin: new URL("./wasm/machine-plugin.wasm", import.meta.url),
  },
};

const get = async (url: URL, what: string): Promise<Response> => {
  const response = await fetch(url);
  if (!response.ok) throw new Error(`Failed to fetch ${what} (HTTP ${response.status})`);
  return response;
};

const load = async (name: string): Promise<{ readonly sources: string; readonly plugin: PluginComponent }> => {
  const files = FILES[name]!;
  const [sources, manifest, wasm] = await Promise.all([
    get(files.sources, `${name} package sources`).then((response) => response.text()),
    get(files.manifest, `${name} plugin manifest`).then((response) => response.json() as Promise<{ readonly sha256: string }>),
    get(files.plugin, `${name} plugin component`).then((response) => response.arrayBuffer()),
  ]);
  return { sources, plugin: await PluginComponent.load(name, new Uint8Array(wasm), manifest.sha256) };
};

const registered = new WeakMap<Registry, Set<string>>();
const loading = new Map<string, ReturnType<typeof load>>();

/** Gives `session` those of `packages` that it has to be given, each once. */
export const registerBundled = async (session: Registry, packages: ReadonlyArray<string>): Promise<void> => {
  const held = registered.get(session) ?? new Set<string>();
  registered.set(session, held);
  for (const name of packages) {
    if (!(name in FILES) || held.has(name)) continue;
    const pending = loading.get(name) ?? load(name);
    loading.set(name, pending);
    try {
      const { sources, plugin } = await pending;
      session.register_package(name, sources);
      session.register_plugin(name, plugin);
      held.add(name);
    } catch (error) {
      // the next request fetches the package again
      loading.delete(name);
      throw error;
    }
  }
};
