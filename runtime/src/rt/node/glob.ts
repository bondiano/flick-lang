// Glob pattern compilation and async directory walk over `node:fs/promises`,
// matching Effect's `FileSystem.glob` and Go's `fsGlob` semantics (brace
// expansion, `*`, `?`, `[...]`, `**`, `exclude`, no extglob).
import type * as FsPromises from "node:fs/promises";

import { nodeFsPromises } from "./builtins.ts";

const MAX_EXPANSIONS = 10_000;
const MAX_BRACE_DEPTH = 64;

/** Expands `{a,b}` brace groups with nesting up to `MAX_BRACE_DEPTH`. */
const expandBraces = (pattern: string, depth = 0): Array<string> => {
  if (depth > MAX_BRACE_DEPTH) return [pattern];
  let open = -1;
  let braceDepth = 0;
  let inClass = false;
  let escaped = false;
  const parts: Array<string> = [];
  let partStart = 0;
  let close = -1;

  for (let i = 0; i < pattern.length; i++) {
    const ch = pattern[i];
    if (escaped) {
      escaped = false;
      continue;
    }
    if (ch === "\\") {
      escaped = true;
      continue;
    }
    if (inClass) {
      if (ch === "]") inClass = false;
      continue;
    }
    if (ch === "[") {
      inClass = true;
      continue;
    }
    if (ch === "{") {
      if (braceDepth === 0) {
        open = i;
        partStart = i + 1;
        parts.length = 0;
      }
      braceDepth++;
    } else if (ch === "," && braceDepth === 1) {
      parts.push(pattern.slice(partStart, i));
      partStart = i + 1;
    } else if (ch === "}") {
      if (braceDepth > 0) {
        braceDepth--;
        if (braceDepth === 0) {
          parts.push(pattern.slice(partStart, i));
          if (parts.length > 1) {
            close = i;
            break;
          }
          // Single-item `{x}` is treated literally; keep scanning after `i`.
          open = -1;
          parts.length = 0;
        }
      }
    }
  }

  if (open === -1 || close === -1 || parts.length <= 1) return [pattern];
  const prefix = pattern.slice(0, open);
  const suffix = pattern.slice(close + 1);
  const expandedSuffixes = expandBraces(suffix, depth + 1);
  const out: Array<string> = [];
  for (const part of parts) {
    const expandedParts = expandBraces(part, depth + 1);
    for (const ep of expandedParts) {
      for (const es of expandedSuffixes) {
        out.push(prefix + ep + es);
        if (out.length >= MAX_EXPANSIONS) return out;
      }
    }
  }
  return out;
};

const escapeRegex = (ch: string): string =>
  /[\\^$.*+?()[\]{}|]/.test(ch) ? `\\${ch}` : ch;

interface CompiledSegment {
  readonly kind: "globstar" | "literal" | "wildcard";
  readonly value: string;
  readonly regex?: RegExp;
  readonly leadingDot?: boolean;
}

interface CompiledPattern {
  readonly segments: ReadonlyArray<CompiledSegment>;
  readonly directoryOnly: boolean;
}

const compileSegment = (seg: string): CompiledSegment => {
  if (seg === "**") return { kind: "globstar", value: seg };
  let hasWild = false;
  let literal = "";
  let re = "^";
  let i = 0;
  const leadingDot = seg.startsWith(".") || seg.startsWith("\\.");
  while (i < seg.length) {
    const ch = seg.charAt(i);
    if (ch === "\\" && i + 1 < seg.length) {
      const next = seg.charAt(i + 1);
      literal += next;
      re += escapeRegex(next);
      i += 2;
      continue;
    }
    if (ch === "*") {
      hasWild = true;
      re += "[^/]*";
      i++;
      continue;
    }
    if (ch === "?") {
      hasWild = true;
      re += "[^/]";
      i++;
      continue;
    }
    if (ch === "[") {
      let j = i + 1;
      let negate = false;
      if (j < seg.length && (seg[j] === "!" || seg[j] === "^")) {
        negate = true;
        j++;
      }
      if (j < seg.length && seg[j] === "]") j++;
      while (j < seg.length && seg[j] !== "]") {
        if (seg[j] === "\\" && j + 1 < seg.length) j += 2;
        else j++;
      }
      if (j < seg.length && seg[j] === "]") {
        hasWild = true;
        const inner = seg.slice(i + 1 + (negate ? 1 : 0), j);
        re += `[${negate ? "^" : ""}${inner}]`;
        i = j + 1;
        continue;
      }
    }
    literal += ch;
    re += escapeRegex(ch);
    i++;
  }
  re += "$";
  if (!hasWild) return { kind: "literal", value: literal };
  return { kind: "wildcard", value: seg, regex: new RegExp(re), leadingDot };
};

const compilePatterns = (patterns: ReadonlyArray<string>): Array<CompiledPattern> => {
  const out: Array<CompiledPattern> = [];
  for (const raw of patterns) {
    for (const expanded of expandBraces(raw)) {
      if (expanded === "") continue;
      const normalized = expanded.replaceAll("\\", "/");
      const directoryOnly = normalized.endsWith("/");
      const trimmed = normalized.replace(/\/+$/, "");
      if (trimmed === "") continue;
      const parts = trimmed.split("/").filter((s) => s !== "" && s !== ".");
      const segments: Array<CompiledSegment> = [];
      for (const part of parts) {
        const compiled = compileSegment(part);
        if (compiled.kind === "globstar" && segments[segments.length - 1]?.kind === "globstar") {
          continue;
        }
        segments.push(compiled);
      }
      if (segments.length > 0) out.push({ segments, directoryOnly });
    }
  }
  return out;
};

const matchSegment = (seg: CompiledSegment, name: string, dot: boolean): boolean => {
  if (seg.kind === "literal") return seg.value === name;
  if (seg.kind === "globstar") return dot || !name.startsWith(".");
  if (!dot && name.startsWith(".") && !seg.leadingDot) return false;
  return seg.regex?.test(name) ?? false;
};

const matchSegmentsAt = (
  segs: ReadonlyArray<CompiledSegment>,
  si: number,
  parts: ReadonlyArray<string>,
  pi: number,
  dot: boolean,
): boolean => {
  const seg = segs[si];
  if (seg === undefined) return pi === parts.length;
  if (seg.kind === "globstar") {
    // Match zero segments
    if (matchSegmentsAt(segs, si + 1, parts, pi, dot)) return true;
    // Match one or more segments
    const part = parts[pi];
    if (part !== undefined && (dot || !part.startsWith("."))) {
      return matchSegmentsAt(segs, si, parts, pi + 1, dot);
    }
    return false;
  }
  const part = parts[pi];
  if (part === undefined) return false;
  if (!matchSegment(seg, part, dot)) return false;
  return matchSegmentsAt(segs, si + 1, parts, pi + 1, dot);
};

const matchesAny = (
  patterns: ReadonlyArray<CompiledPattern>,
  parts: ReadonlyArray<string>,
  isDir: boolean,
  dot: boolean,
): boolean => {
  for (const p of patterns) {
    if (p.directoryOnly && !isDir) continue;
    if (matchSegmentsAt(p.segments, 0, parts, 0, dot)) return true;
  }
  return false;
};

/** Whether `parts` could be a prefix of any path matched by `patterns`. */
const canDescend = (
  patterns: ReadonlyArray<CompiledPattern>,
  parts: ReadonlyArray<string>,
  dot: boolean,
): boolean => {
  for (const p of patterns) {
    if (canDescendPattern(p.segments, 0, parts, 0, dot)) return true;
  }
  return false;
};

const canDescendPattern = (
  segs: ReadonlyArray<CompiledSegment>,
  si: number,
  parts: ReadonlyArray<string>,
  pi: number,
  dot: boolean,
): boolean => {
  const part = parts[pi];
  if (part === undefined) return si < segs.length;
  const seg = segs[si];
  if (seg === undefined) return false;
  if (seg.kind === "globstar") {
    if (canDescendPattern(segs, si + 1, parts, pi, dot)) return true;
    if (dot || !part.startsWith(".")) {
      return canDescendPattern(segs, si, parts, pi + 1, dot);
    }
    return false;
  }
  if (!matchSegment(seg, part, dot)) return false;
  return canDescendPattern(segs, si + 1, parts, pi + 1, dot);
};

const isIgnorableCode = (err: unknown): boolean => {
  const code: unknown = typeof err === "object" && err !== null ? Reflect.get(err, "code") : undefined;
  return code === "ENOENT" || code === "ENOTDIR" || code === "EACCES" || code === "EPERM" || code === "ELOOP";
};

/** Walks `root` (or `.`) and collects `/`-separated matches of `pattern` excluding `excludes`. */
export const globWalk = async (
  pattern: string,
  root: string | undefined,
  excludes: ReadonlyArray<string>,
): Promise<Array<string>> => {
  const compiled = compilePatterns([pattern]);
  if (compiled.length === 0) return [];
  const compiledExcludes = compilePatterns(excludes);
  const fs: typeof FsPromises = nodeFsPromises();
  const baseDir = root && root !== "" ? root : ".";
  const results: Array<string> = [];

  const walk = async (dirFsPath: string, relParts: ReadonlyArray<string>): Promise<void> => {
    let entries;
    try {
      entries = await fs.readdir(dirFsPath, { withFileTypes: true });
    } catch (err) {
      if (isIgnorableCode(err)) return;
      throw err;
    }
    entries.sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
    for (const entry of entries) {
      const nextParts = [...relParts, entry.name];
      const nextFsPath = dirFsPath === "." ? entry.name : `${dirFsPath}/${entry.name}`;
      let isDir = entry.isDirectory();
      const isLink = entry.isSymbolicLink();
      if (isLink) {
        try {
          // oxlint-disable-next-line eslint/no-await-in-loop -- deterministic depth-first directory traversal
          const st = await fs.stat(nextFsPath);
          isDir = st.isDirectory();
        } catch {
          isDir = false;
        }
      }
      if (compiledExcludes.length > 0 && matchesAny(compiledExcludes, nextParts, isDir, true)) {
        continue;
      }
      if (matchesAny(compiled, nextParts, isDir, false)) {
        results.push(nextParts.join("/"));
      }
      if (isDir && !isLink && canDescend(compiled, nextParts, false)) {
        // oxlint-disable-next-line eslint/no-await-in-loop -- deterministic depth-first directory traversal
        await walk(nextFsPath, nextParts);
      }
    }
  };

  await walk(baseDir, []);
  return results;
};
