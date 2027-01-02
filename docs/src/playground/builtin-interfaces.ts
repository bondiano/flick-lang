// The checked interfaces of the built-in modules, which `just wasm` saves
// beside the compiler. A worker fetches them while the compiler loads; the
// compiler refuses a file of another build and checks the modules itself.
const savedUrl = new URL("./wasm/builtin-interfaces.json", import.meta.url);

/** The saved interfaces, or `undefined`: a session then only starts slower. */
const fetchSaved = async (): Promise<Uint8Array | undefined> => {
  try {
    const response = await fetch(savedUrl);
    return response.ok ? new Uint8Array(await response.arrayBuffer()) : undefined;
  } catch {
    return undefined;
  }
};

/** Loads the compiler with `init` and gives it the saved interfaces with `install`. */
export const loadCompiler = async (init: () => Promise<unknown>, install: (saved: Uint8Array) => unknown): Promise<void> => {
  const [saved] = await Promise.all([fetchSaved(), init()]);
  if (saved !== undefined) install(saved);
};
