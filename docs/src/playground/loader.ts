// Runs the output of `build` from flick-wasm without a file system: each
// compiled module becomes a module URL whose imports point at the URLs of
// the modules it imports, and each package it imports (the runtime and its
// subpaths) becomes a module re-exporting a namespace loaded by the host.

export type Files = Readonly<Record<string, string>>;

/** A module namespace, as `import()` gives it. */
export type Namespace = Readonly<Record<string, unknown>>;

/**
 * `import … from "x"`, `export … from "x"` and `import "x"`. The compiler
 * writes each of them on a line of its own and no `import()`; anchoring
 * them to the start of a line keeps a string such as `"from "` text.
 */
const SPECIFIER = /^((?:import|export)\b[^"\n]*?\bfrom\s*|import\s*)"([^"]+)"/gm;

const isRelative = (spec: string): boolean => spec.startsWith("./") || spec.startsWith("../");

/** `spec` imported from `from`, both paths of the output directory. */
export const resolve = (from: string, spec: string): string => {
  const parts = from.split("/").slice(0, -1);
  for (const part of spec.split("/")) {
    if (part === "..") parts.pop();
    else if (part !== ".") parts.push(part);
  }
  return parts.join("/");
};

/** The specifiers `code` imports. */
export const imports = (code: string): Array<string> => [...code.matchAll(SPECIFIER)].map((m) => m[2] ?? "");

/** Only follow modules reached from this entry. Tests and other entries can
 * live in the same output directory as a preview. */
const graph = (files: Files, entry: string) => {
  const seen = new Set<string>();
  const external = new Set<string>();
  const visit = (path: string): void => {
    if (seen.has(path)) return;
    seen.add(path);
    for (const spec of imports(files[path] ?? "")) {
      if (isRelative(spec)) visit(resolve(path, spec));
      else external.add(spec);
    }
  };
  visit(entry);
  return { seen, external };
};

/** The packages the modules reachable from `entry` import. */
export const packages = (files: Files, entry: string): Array<string> =>
  [...graph(files, entry).external].sort();

/** Portable UI modules can run in a worker. Only browser mounts need the
 * isolated preview frame. Release builds can inline the mounting helper. */
export const needsPreview = (files: Files, entry: string): boolean => {
  const { seen, external } = graph(files, entry);
  return external.has("@flick-lang/runtime/browser") ||
    [...seen].some((path) => /(?:^|\/)Ui\/Browser\.js$/.test(path) ||
      /^(?:import\b[^"\n]*\bbrowserMount\b|[^"\n]*\.browserMount\b)/m.test(files[path] ?? ""));
};

/**
 * A module re-exporting the namespace the host stored under `key`. Each
 * name goes through a local, so a reserved word (`Effect.catch`) or any
 * other string is a valid export name.
 */
export const facade = (key: string, namespace: Namespace): string => {
  const names = Object.keys(namespace);
  const lines = [`const m = globalThis.__flickPackages[${JSON.stringify(key)}];`];
  names.forEach((name, i) => lines.push(`const $e${i} = m[${JSON.stringify(name)}];`));
  const exported = names.map((name, i) => `$e${i} as ${JSON.stringify(name)}`);
  if (exported.length > 0) lines.push(`export { ${exported.join(", ")} };`);
  return lines.join("\n");
};

/** Persistent URL cache for incremental multi-phrase module linking (web REPL). */
export interface LinkCache {
  readonly linked: Map<string, string>;
  readonly external: Map<string, string>;
}

/** Creates an empty {@link LinkCache} for an incremental REPL session. */
export const createLinkCache = (): LinkCache => ({
  linked: new Map(),
  external: new Map(),
});

/**
 * The URL of `entry` with every module it reaches linked: `url` turns module
 * text into a URL (a blob URL in a browser, a `data:` URL in Node), and the
 * namespaces of the packages are already in `globalThis.__flickPackages`.
 * When `cache` is provided, already-linked modules keep their prior URLs so
 * stateful modules (such as earlier REPL phrases) are not re-instantiated.
 */
export const link = (
  files: Files,
  entry: string,
  url: (code: string) => string,
  cache?: LinkCache,
): string => {
  const store = (globalThis as { __flickPackages?: Record<string, Namespace> }).__flickPackages ?? {};
  const linked = cache?.linked ?? new Map<string, string>();
  const external = cache?.external ?? new Map<string, string>();
  const packageUrl = (spec: string): string => {
    let found = external.get(spec);
    if (found === undefined) {
      const namespace = store[spec];
      if (namespace === undefined) throw new Error(`the playground cannot load ${spec}`);
      found = url(facade(spec, namespace));
      external.set(spec, found);
    }
    return found;
  };
  const visit = (path: string): string => {
    const done = linked.get(path);
    if (done !== undefined) return done;
    const code = files[path];
    if (code === undefined) throw new Error(`the build has no ${path}`);
    const rewritten = code
      .replace(/^[ \t]*\/\/# sourceMappingURL=.*$/gm, "")
      .replace(SPECIFIER, (_, head: string, spec: string) => {
        const target = isRelative(spec) ? visit(resolve(path, spec)) : packageUrl(spec);
        return `${head}${JSON.stringify(target)}`;
      });
    const result = url(rewritten);
    linked.set(path, result);
    return result;
  };
  return visit(entry);
};
