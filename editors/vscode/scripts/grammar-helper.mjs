import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const grammarPath = path.join(root, "syntaxes", "flick.tmLanguage.json");
export const grammar = JSON.parse(readFileSync(grammarPath, "utf8"));

export function compilePatterns(node, visited = new Set()) {
  if (!node || typeof node !== "object" || visited.has(node)) return;
  visited.add(node);
  for (const field of ["match", "begin", "end"]) {
    if (typeof node[field] === "string") {
      // Replace TextMate backreference `\1` in `end` when validating JS compilation.
      const sanitized = field === "end" ? node[field].replace(/\\\d+/g, "") : node[field];
      new RegExp(sanitized, "g");
    }
  }
  for (const value of Object.values(node)) {
    if (Array.isArray(value)) {
      for (const item of value) compilePatterns(item, visited);
    } else if (value && typeof value === "object") {
      compilePatterns(value, visited);
    }
  }
}

function expandIncludes(patterns, repo, rootPatterns, seen = new Set()) {
  const out = [];
  for (const rule of patterns ?? []) {
    if (rule.include === "$self") {
      if (!seen.has("$self")) {
        seen.add("$self");
        out.push(...expandIncludes(rootPatterns, repo, rootPatterns, seen));
      }
    } else if (typeof rule.include === "string" && rule.include.startsWith("#")) {
      const key = rule.include.slice(1);
      if (!seen.has(key)) {
        seen.add(key);
        const target = repo[key];
        assert.ok(target, `missing repository rule ${rule.include}`);
        if (!target.begin && !target.match && Array.isArray(target.patterns)) {
          out.push(...expandIncludes(target.patterns, repo, rootPatterns, seen));
        } else {
          out.push(target);
        }
      }
    } else {
      out.push(rule);
    }
  }
  return out;
}

function execAt(pattern, line, from) {
  const re = new RegExp(pattern, "g");
  re.lastIndex = from;
  return re.exec(line);
}

function applyCaptures(match, captures, baseScopes, tokens) {
  if (!captures) return;
  const entries = Object.entries(captures)
    .map(([idx, cfg]) => [Number(idx), cfg])
    .filter(([idx]) => Number.isInteger(idx) && idx > 0 && match[idx] !== undefined && match[idx].length > 0);
  if (entries.length === 0) return;

  let cursor = match.index;
  const fullText = match[0];
  const fullEnd = match.index + fullText.length;

  for (const [idx, cfg] of entries) {
    const sub = match[idx];
    const rel = fullText.indexOf(sub, cursor - match.index);
    if (rel < 0) continue;
    const start = match.index + rel;
    if (start > cursor) {
      tokens.push({ start, end: start, scopes: baseScopes, text: "" });
    }
    const end = start + sub.length;
    tokens.push({
      start,
      end,
      scopes: cfg.name ? [...baseScopes, cfg.name] : baseScopes,
      text: sub,
    });
    cursor = end;
  }
  if (cursor < fullEnd) {
    tokens.push({ start: cursor, end: fullEnd, scopes: baseScopes, text: fullText.slice(cursor - match.index) });
  }
}

/** Tokenizes a single line through the grammar's top-level rules. */
export function tokenizeLine(line) {
  const rules = expandIncludes(grammar.patterns, grammar.repository, grammar.patterns);
  const tokens = [];
  let pos = 0;

  while (pos < line.length) {
    let best = null;
    for (const rule of rules) {
      const pattern = rule.match ?? rule.begin;
      if (!pattern) continue;
      const m = execAt(pattern, line, pos);
      if (!m) continue;
      if (best === null || m.index < best.m.index) {
        best = { rule, m };
        if (m.index === pos) break;
      }
    }
    if (!best) {
      tokens.push({ start: pos, end: line.length, scopes: ["source.flick"], text: line.slice(pos) });
      break;
    }
    const { rule, m } = best;
    if (m.index > pos) {
      tokens.push({ start: pos, end: m.index, scopes: ["source.flick"], text: line.slice(pos, m.index) });
    }
    if (rule.match) {
      const base = rule.name ? ["source.flick", rule.name] : ["source.flick"];
      if (rule.captures) {
        applyCaptures(m, rule.captures, base, tokens);
      } else {
        tokens.push({ start: m.index, end: m.index + m[0].length, scopes: base, text: m[0] });
      }
      pos = Math.max(pos + 1, m.index + m[0].length);
    } else {
      // `begin`/`end` block on single line (e.g. strings, effect rows, cli).
      const endPattern = rule.end.replace(/\\\d+/g, "");
      const endMatch = execAt(endPattern, line, m.index + m[0].length);
      const endPos = endMatch ? endMatch.index + endMatch[0].length : line.length;
      const base = rule.name ? ["source.flick", rule.name] : ["source.flick"];
      tokens.push({ start: m.index, end: endPos, scopes: base, text: line.slice(m.index, endPos) });
      pos = Math.max(pos + 1, endPos);
    }
  }
  return tokens;
}

export function scopesFor(line, word) {
  const at = line.indexOf(word);
  assert.ok(at >= 0, `word "${word}" not found in "${line}"`);
  const tokens = tokenizeLine(line);
  const hit = tokens.find((t) => t.start <= at && at < t.end);
  assert.ok(hit, `no token covering "${word}" in "${line}"`);
  return hit.scopes;
}

