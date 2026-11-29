// Shared RFC 6901 JSON Pointer and RFC 6902 JSON Patch (add/remove/replace) helpers.

export interface JsonPatchOp {
  readonly op: "add" | "remove" | "replace";
  readonly path: string;
  readonly value?: unknown;
}

const INVALID_ESCAPE = /~(?:[^01]|$)/;
const ARRAY_INDEX = /^(?:0|[1-9]\d*)$/;

const isRecord = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null && !Array.isArray(value);

export const escapeToken = (token: string): string => token.replaceAll("~", "~0").replaceAll("/", "~1");
export const unescapeToken = (token: string): string => token.replaceAll("~1", "/").replaceAll("~0", "~");

const decodeUriFragment = (fragment: string): string | undefined => {
  if (fragment.length === 0 || fragment === "#") return "";
  if (!fragment.startsWith("#")) return undefined;
  const encoded = fragment.slice(1);
  try {
    if (encodeURI(encoded).replaceAll("%25", "%").replaceAll("#", "%23") !== encoded) return undefined;
    const pointer = decodeURIComponent(encoded);
    return pointer.startsWith("/") && !INVALID_ESCAPE.test(pointer) ? pointer : undefined;
  } catch {
    return undefined;
  }
};

export const parseUriFragment = (fragment: string): Array<string> | undefined => {
  const pointer = decodeUriFragment(fragment);
  if (pointer === undefined) return undefined;
  return pointer.length === 0 ? [] : pointer.slice(1).split("/").map(unescapeToken);
};

export const formatUriFragment = (tokens: ReadonlyArray<string>): string =>
  `#${tokens.map((token) => `/${encodeURI(escapeToken(token)).replaceAll("#", "%23")}`).join("")}`;

export const tokenizePointer = (pointer: string): Array<string> => {
  if (pointer === "") return [];
  if (!pointer.startsWith("/")) {
    throw new Error(`Invalid JSON Pointer, it must start with "/": ${JSON.stringify(pointer)}`);
  }
  if (INVALID_ESCAPE.test(pointer)) {
    throw new Error(`Invalid JSON Pointer escape: ${JSON.stringify(pointer)}`);
  }
  return pointer.slice(1).split("/").map(unescapeToken);
};

export const parseArrayIndex = (token: string): number => {
  if (!ARRAY_INDEX.test(token)) throw new Error(`Invalid array index: "${token}"`);
  return Number(token);
};

const assignProperty = (target: Record<string, unknown>, key: string, value: unknown): void => {
  Object.defineProperty(target, key, { value, writable: true, enumerable: true, configurable: true });
};

export const applyJsonPatchOp = (source: unknown, patch: JsonPatchOp): unknown => {
  const action = patch.op;
  if (patch.path === "") {
    if (action === "remove") throw new Error("Unsupported operation at the root");
    return patch.value;
  }
  const segments = tokenizePointer(patch.path);
  const copy: unknown = structuredClone(source);
  const notFound = (): never => {
    throw new Error(`Cannot ${action} at "${patch.path}" (parent not found or not a container).`);
  };
  let parent: unknown = copy;
  for (const segment of segments.slice(0, -1)) {
    if (Array.isArray(parent)) {
      const index = parseArrayIndex(segment);
      if (index >= parent.length) notFound();
      parent = parent[index];
    } else if (isRecord(parent)) {
      if (!Object.hasOwn(parent, segment)) notFound();
      parent = parent[segment];
    } else {
      notFound();
    }
  }
  const key = segments.at(-1) ?? "";
  if (Array.isArray(parent)) {
    if (key === "-" && action !== "add") {
      throw new Error(`"-" is not valid for ${action} at "${patch.path}".`);
    }
    const index = key === "-" ? parent.length : parseArrayIndex(key);
    const maxIndex = action === "add" ? parent.length : parent.length - 1;
    if (index > maxIndex) throw new Error(`Array index out of bounds at "${patch.path}".`);
    if (action === "remove") parent.splice(index, 1);
    else if (action === "add") parent.splice(index, 0, patch.value);
    else parent[index] = patch.value;
  } else if (isRecord(parent)) {
    if (action !== "add" && !Object.hasOwn(parent, key)) {
      throw new Error(`Property "${key}" does not exist at "${patch.path}".`);
    }
    if (action === "remove") Reflect.deleteProperty(parent, key);
    else assignProperty(parent, key, patch.value);
  } else {
    notFound();
  }
  return copy;
};
