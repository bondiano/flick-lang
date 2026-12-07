// `Path.layer` (platform-independent POSIX paths in pure TypeScript) and
// `Path.node` (Node.js `node:path` via `getBuiltinModule`) on Flick's own
// runtime, structured as layers over operation tables.
import { type Option, none, some } from "../../core/data.ts";
import { fail, raise } from "../cause.ts";
import { type Layer, constant, memoizable } from "../layer.ts";
import { nodePath, nodeUrl } from "../node/builtins.ts";
import { badArgument } from "./PlatformError.ts";

export interface ParsedPath {
  readonly root: string;
  readonly dir: string;
  readonly base: string;
  readonly ext: string;
  readonly name: string;
}

export interface PathOps {
  readonly sep: (unit: undefined) => string;
  readonly basename: (p: string) => string;
  readonly basename_without: (suffix: string) => (p: string) => string;
  readonly dirname: (p: string) => string;
  readonly extname: (p: string) => string;
  readonly format: (parsed: ParsedPath) => string;
  readonly from_file_url: (url: string) => string;
  readonly is_absolute: (p: string) => boolean;
  readonly join: (paths: ReadonlyArray<string>) => string;
  readonly normalize: (p: string) => string;
  readonly parse: (p: string) => ParsedPath;
  readonly relative: (from: string) => (to: string) => string;
  readonly resolve: (paths: ReadonlyArray<string>) => string;
  readonly resolve_within: (root: string) => (input: string) => Option<string>;
  readonly to_file_url: (p: string) => string;
  readonly to_namespaced_path: (p: string) => string;
}

const currentCwd = (): string => {
  const p = (globalThis as { process?: { cwd?: () => string } }).process;
  if (typeof p?.cwd === "function") {
    try {
      return p.cwd().replaceAll("\\", "/");
    } catch {
      return "/";
    }
  }
  return "/";
};

// ---------------------------------------------------------------------------
// Pure TypeScript POSIX path implementation (same on every OS & browser)
// ---------------------------------------------------------------------------

const SLASH = 47;
const DOT = 46;

const posixNormalizeString = (path: string, allowAboveRoot: boolean): string => {
  let res = "";
  let lastSegment = 0;
  let lastSlash = -1;
  let dots = 0;
  let code = 0;
  for (let i = 0; i <= path.length; i++) {
    if (i < path.length) {
      code = path.charCodeAt(i);
    } else if (code === SLASH) {
      break;
    } else {
      code = SLASH;
    }
    if (code !== SLASH) {
      if (code === DOT && dots !== -1) dots++;
      else dots = -1;
      continue;
    }
    if (lastSlash === i - 1 || dots === 1) {
      // NOOP
    } else if (dots === 2) {
      if (res.length < 2 || lastSegment !== 2 || !res.endsWith("..")) {
        if (res.length > 2) {
          const last = res.lastIndexOf("/");
          if (last !== res.length - 1) {
            if (last === -1) {
              res = "";
              lastSegment = 0;
            } else {
              res = res.slice(0, last);
              lastSegment = res.length - 1 - res.lastIndexOf("/");
            }
            lastSlash = i;
            dots = 0;
            continue;
          }
        } else if (res.length === 2 || res.length === 1) {
          res = "";
          lastSegment = 0;
          lastSlash = i;
          dots = 0;
          continue;
        }
      }
      if (allowAboveRoot) {
        res = res.length > 0 ? `${res}/..` : "..";
        lastSegment = 2;
      }
    } else {
      const seg = path.slice(lastSlash + 1, i);
      res = res.length > 0 ? `${res}/${seg}` : seg;
      lastSegment = i - lastSlash - 1;
    }
    lastSlash = i;
    dots = 0;
  }
  return res;
};

const posixResolve = (paths: ReadonlyArray<string>): string => {
  let resolved = "";
  let absolute = false;
  for (let i = paths.length - 1; i >= -1 && !absolute; i--) {
    const p = i >= 0 ? paths[i] : currentCwd();
    if (!p) continue;
    resolved = `${p}/${resolved}`;
    absolute = p.charCodeAt(0) === SLASH;
  }
  resolved = posixNormalizeString(resolved, !absolute);
  if (absolute) return `/${resolved}`;
  return resolved.length > 0 ? resolved : ".";
};

const posixNormalize = (path: string): string => {
  if (path.length === 0) return ".";
  const absolute = path.charCodeAt(0) === SLASH;
  const trailing = path.charCodeAt(path.length - 1) === SLASH;
  let res = posixNormalizeString(path, !absolute);
  if (res.length === 0 && !absolute) res = ".";
  if (res.length > 0 && trailing) res += "/";
  return absolute ? `/${res}` : res;
};

const posixJoin = (paths: ReadonlyArray<string>): string => {
  let joined = "";
  let any = false;
  for (const p of paths) {
    if (p.length === 0) continue;
    if (any) joined += `/${p}`;
    else {
      joined = p;
      any = true;
    }
  }
  return any ? posixNormalize(joined) : ".";
};

const posixRootEnd = (p: string): number => {
  let i = 1;
  while (i < p.length && p.charCodeAt(i) === SLASH) i++;
  return i;
};

const posixRelative = (fromIn: string, toIn: string): string => {
  if (fromIn === toIn) return "";
  const from = posixResolve([fromIn]);
  const to = posixResolve([toIn]);
  if (from === to) return "";
  const fromStart = posixRootEnd(from);
  let toStart = posixRootEnd(to);
  const fromLen = from.length - fromStart;
  const toLen = to.length - toStart;
  const length = Math.min(fromLen, toLen);
  let lastCommonSep = -1;
  let i = 0;
  for (; i <= length; i++) {
    if (i === length) {
      if (toLen > length) {
        if (to.charCodeAt(toStart + i) === SLASH) return to.slice(toStart + i + 1);
        if (i === 0) return to.slice(toStart + i);
      } else if (fromLen > length) {
        if (from.charCodeAt(fromStart + i) === SLASH) lastCommonSep = i;
        else if (i === 0) lastCommonSep = 0;
      }
      break;
    }
    const fc = from.charCodeAt(fromStart + i);
    const tc = to.charCodeAt(toStart + i);
    if (fc !== tc) break;
    if (fc === SLASH) lastCommonSep = i;
  }
  let out = "";
  for (i = fromStart + lastCommonSep + 1; i <= from.length; i++) {
    if (i === from.length || from.charCodeAt(i) === SLASH) {
      out = out.length === 0 ? ".." : `${out}/..`;
    }
  }
  if (out.length > 0) return out + to.slice(toStart + lastCommonSep);
  toStart += lastCommonSep;
  if (toStart < to.length && to.charCodeAt(toStart) === SLASH) toStart++;
  return to.slice(toStart);
};

const posixDirname = (path: string): string => {
  if (path.length === 0) return ".";
  const hasRoot = path.charCodeAt(0) === SLASH;
  let end = -1;
  let matchedSlash = true;
  for (let i = path.length - 1; i >= 1; i--) {
    if (path.charCodeAt(i) === SLASH) {
      if (!matchedSlash) {
        end = i;
        break;
      }
    } else {
      matchedSlash = false;
    }
  }
  if (end === -1) return hasRoot ? "/" : ".";
  if (hasRoot && end === 1) return "//";
  return path.slice(0, end);
};

const posixBasename = (path: string, ext: string): string => {
  let start = 0;
  let end = -1;
  let matchedSlash = true;
  if (ext.length > 0 && ext.length <= path.length) {
    if (ext === path) return "";
    let extIdx = ext.length - 1;
    let firstNonSlashEnd = -1;
    for (let i = path.length - 1; i >= 0; i--) {
      if (path.charCodeAt(i) === SLASH) {
        if (!matchedSlash) {
          start = i + 1;
          break;
        }
        continue;
      }
      if (firstNonSlashEnd === -1) {
        matchedSlash = false;
        firstNonSlashEnd = i + 1;
      }
      if (extIdx >= 0) {
        if (path.charCodeAt(i) === ext.charCodeAt(extIdx)) {
          if (--extIdx === -1) end = i;
        } else {
          extIdx = -1;
          end = firstNonSlashEnd;
        }
      }
    }
    if (start === end) end = firstNonSlashEnd;
    else if (end === -1) end = path.length;
    return path.slice(start, end);
  }
  for (let i = path.length - 1; i >= 0; i--) {
    if (path.charCodeAt(i) === SLASH) {
      if (!matchedSlash) {
        start = i + 1;
        break;
      }
    } else if (end === -1) {
      matchedSlash = false;
      end = i + 1;
    }
  }
  return end === -1 ? "" : path.slice(start, end);
};

const posixScan = (path: string, start: number): [number, number, number] => {
  let startPart = 0;
  let startDot = -1;
  let end = -1;
  let matchedSlash = true;
  let preDotState = 0;
  for (let i = path.length - 1; i >= start; i--) {
    const code = path.charCodeAt(i);
    if (code === SLASH) {
      if (!matchedSlash) {
        startPart = i + 1;
        break;
      }
      continue;
    }
    if (end === -1) {
      matchedSlash = false;
      end = i + 1;
    }
    if (code === DOT) {
      if (startDot === -1) startDot = i;
      else if (preDotState !== 1) preDotState = 1;
    } else if (startDot !== -1) {
      preDotState = -1;
    }
  }
  if (startDot === -1 || end === -1 || preDotState === 0 || (preDotState === 1 && startDot === end - 1 && startDot === startPart + 1)) {
    startDot = -1;
  }
  return [startPart, startDot, end];
};

const posixExtname = (path: string): string => {
  const [, dot, end] = posixScan(path, 0);
  return dot === -1 ? "" : path.slice(dot, end);
};

const posixParse = (path: string): ParsedPath => {
  let root = "";
  let dir = "";
  let base = "";
  let ext = "";
  let name = "";
  if (path.length > 0) {
    const absolute = path.charCodeAt(0) === SLASH;
    const start = absolute ? 1 : 0;
    if (absolute) root = "/";
    const [startPart, dot, end] = posixScan(path, start);
    const from = startPart === 0 && absolute ? 1 : startPart;
    if (dot === -1) {
      if (end !== -1) {
        base = path.slice(from, end);
        name = base;
      }
    } else {
      name = path.slice(from, dot);
      base = path.slice(from, end);
      ext = path.slice(dot, end);
    }
    if (startPart > 0) dir = path.slice(0, startPart - 1);
    else if (absolute) dir = "/";
  }
  return { root, dir, base, ext, name };
};

const posixFormat = (parsed: ParsedPath): string => {
  const dir = parsed.dir || parsed.root;
  const base = parsed.base || `${parsed.name}${parsed.ext}`;
  if (!dir) return base;
  if (dir === parsed.root) return `${dir}${base}`;
  return `${dir}/${base}`;
};

const posixFromFileUrl = (urlText: string): string => {
  let url: URL;
  try {
    url = new URL(urlText);
  } catch {
    return raise(fail(badArgument("Path", "fromFileUrl", `invalid URL ${urlText}`)));
  }
  if (url.protocol !== "file:") {
    return raise(fail(badArgument("Path", "fromFileUrl", "URL must be of scheme file")));
  }
  if (url.hostname !== "") {
    return raise(fail(badArgument("Path", "fromFileUrl", "Invalid file URL host")));
  }
  if (/%2f/i.test(url.pathname)) {
    return raise(fail(badArgument("Path", "fromFileUrl", "must not include encoded / characters")));
  }
  try {
    return decodeURIComponent(url.pathname);
  } catch {
    return raise(fail(badArgument("Path", "fromFileUrl", `invalid URL ${urlText}`)));
  }
};

const escapeUrlPath = (resolved: string): string =>
  resolved
    .replaceAll("%", "%25")
    .replaceAll("\\", "%5C")
    .replaceAll("\n", "%0A")
    .replaceAll("\r", "%0D")
    .replaceAll("\t", "%09")
    .replaceAll("?", "%3F")
    .replaceAll("#", "%23");

const posixToFileUrl = (p: string): string => {
  let resolved = posixResolve([p]);
  if (p.endsWith("/") && !resolved.endsWith("/")) resolved += "/";
  try {
    return new URL(`file://${escapeUrlPath(resolved)}`).href;
  } catch (err) {
    return raise(fail(badArgument("Path", "toFileUrl", err instanceof Error ? err.message : String(err))));
  }
};

const posixResolveWithin = (root: string, input: string): Option<string> => {
  if (posixParse(input).root !== "") return none;
  const base = posixResolve([root]);
  const candidate = posixResolve([base, input]);
  const rel = posixRelative(base, candidate);
  if (rel === ".." || rel.startsWith("../") || rel.startsWith("/")) return none;
  return some(candidate);
};

export const posixPathOps: PathOps = {
  sep: () => "/",
  basename: (p: string) => posixBasename(p, ""),
  basename_without: (suffix: string) => (p: string) => posixBasename(p, suffix),
  dirname: posixDirname,
  extname: posixExtname,
  format: posixFormat,
  from_file_url: posixFromFileUrl,
  is_absolute: (p: string) => p.charCodeAt(0) === SLASH,
  join: posixJoin,
  normalize: posixNormalize,
  parse: posixParse,
  relative: (from: string) => (to: string) => posixRelative(from, to),
  resolve: posixResolve,
  resolve_within: (root: string) => (input: string) => posixResolveWithin(root, input),
  to_file_url: posixToFileUrl,
  to_namespaced_path: (p: string) => p,
};

// ---------------------------------------------------------------------------
// Node.js path operations via `getBuiltinModule`
// ---------------------------------------------------------------------------

export const makeNodePathOps = (): PathOps => {
  const path = nodePath();
  const url = nodeUrl();
  const resolveWithin = (root: string, input: string): Option<string> => {
    if (path.parse(input).root !== "") return none;
    const base = path.resolve(root);
    const candidate = path.resolve(base, input);
    const rel = path.relative(base, candidate);
    if (rel === ".." || rel.startsWith(`..${path.sep}`) || path.isAbsolute(rel)) return none;
    return some(candidate);
  };
  return {
    sep: () => path.sep,
    basename: (p: string) => path.basename(p),
    basename_without: (suffix: string) => (p: string) => path.basename(p, suffix),
    dirname: (p: string) => path.dirname(p),
    extname: (p: string) => path.extname(p),
    format: (parsed: ParsedPath) => path.format(parsed),
    from_file_url: (urlText: string) => {
      let parsed: URL;
      try {
        parsed = new URL(urlText);
      } catch {
        return raise(fail(badArgument("Path", "fromFileUrl", `invalid URL ${urlText}`)));
      }
      try {
        return url.fileURLToPath(parsed);
      } catch (err) {
        return raise(fail(badArgument("Path", "fromFileUrl", err instanceof Error ? err.message : String(err))));
      }
    },
    is_absolute: (p: string) => path.isAbsolute(p),
    join: (paths: ReadonlyArray<string>) => path.join(...paths),
    normalize: (p: string) => path.normalize(p),
    parse: (p: string) => path.parse(p),
    relative: (from: string) => (to: string) => path.relative(from, to),
    resolve: (paths: ReadonlyArray<string>) => path.resolve(...paths),
    resolve_within: (root: string) => (input: string) => resolveWithin(root, input),
    to_file_url: (p: string) => {
      try {
        return url.pathToFileURL(p).href;
      } catch (err) {
        return raise(fail(badArgument("Path", "toFileUrl", err instanceof Error ? err.message : String(err))));
      }
    },
    to_namespaced_path: (p: string) => path.toNamespacedPath(p),
  };
};

/** `Path.layer`: platform-independent POSIX paths. */
export const flickLayer = (key: object): Layer => constant([[key, posixPathOps]]);

/** `Path.node`: Node.js platform paths. */
export const flickNode = (key: object): Layer => memoizable(() => [[key, makeNodePathOps()]]);
