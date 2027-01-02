// Client-side lazy loader and fuzzy + Hoogle-style type-signature ranker for
// the Flick API search widget (`ApiSearch.fl`). State and UI live in Flick.
import { localePrefix } from "./browser.ts";

interface RawModule {
  readonly n: string;
  readonly p: string;
  readonly c: string;
  readonly s: string;
}

interface RawItem {
  readonly m: string;
  readonly r: string;
  readonly p: string;
  readonly k: string;
  readonly n: string;
  readonly a: string;
  readonly t: string;
  readonly s: string;
}

interface RawSearchIndex {
  readonly v: number;
  readonly m: ReadonlyArray<RawModule>;
  readonly i: ReadonlyArray<RawItem>;
}

export interface ApiHit {
  readonly item_kind: string;
  readonly pkg: string;
  readonly mod_name: string;
  readonly name: string;
  readonly signature: string;
  readonly summary: string;
  readonly url: string;
}

let indexPromise: Promise<RawSearchIndex> | null = null;

const loadIndex = (): Promise<RawSearchIndex> => {
  if (indexPromise !== null) return indexPromise;
  const base = import.meta.env.BASE_URL.replace(/\/$/, "");
  indexPromise = fetch(`${base}/api/search-index.json`)
    .then((res) => {
      if (!res.ok) throw new Error(`HTTP ${res.status}`);
      return res.json() as Promise<RawSearchIndex>;
    })
    .catch((err: unknown) => {
      indexPromise = null;
      throw err;
    });
  return indexPromise;
};

/** Splits a top-level Flick function signature on `->` outside parentheses/braces. */
const splitTopArrows = (sig: string): string[] => {
  const cleaned = sig.replace(/^forall\b[^.]*\.\s*/, "").replace(/^\([^)]+\)\s*=>\s*|^[A-Z][A-Za-z0-9_ ]*=>\s*/, "");
  const parts: string[] = [];
  let depth = 0;
  let start = 0;
  for (let i = 0; i < cleaned.length; i += 1) {
    const ch = cleaned[i];
    if (ch === "(" || ch === "{" || ch === "[") depth += 1;
    else if (ch === ")" || ch === "}" || ch === "]") depth = Math.max(0, depth - 1);
    else if (depth === 0 && ch === "-" && cleaned[i + 1] === ">") {
      parts.push(cleaned.slice(start, i).trim());
      i += 2;
      // Skip optional effect row `->{...}`
      if (cleaned[i] === "{") {
        let brace = 1;
        i += 1;
        while (i < cleaned.length && brace > 0) {
          if (cleaned[i] === "{") brace += 1;
          else if (cleaned[i] === "}") brace -= 1;
          i += 1;
        }
      }
      start = i;
      i -= 1;
    }
  }
  const last = cleaned.slice(start).trim();
  if (last) parts.push(last);
  return parts;
};

const extractConstructors = (text: string): string[] =>
  (text.match(/\b[A-Z][A-Za-z0-9_]*\b/g) ?? []).map((t) => t.toLowerCase());

const isTypeQuery = (q: string): boolean => q.includes("->") || q.includes("=>") || q.includes("{");

/** Scores how closely `sig` matches a Hoogle-style type query `query`. */
const scoreTypeSignature = (query: string, sig: string): number => {
  const qParts = splitTopArrows(query);
  const sParts = splitTopArrows(sig);
  if (qParts.length === 0 || sParts.length === 0) return 0;

  const qCons = extractConstructors(query);
  const sCons = extractConstructors(sig);
  const sConSet = new Set(sCons);

  // Every concrete constructor mentioned in the query must appear in the candidate signature.
  let matchedCons = 0;
  for (const c of qCons) {
    if (sConSet.has(c)) matchedCons += 1;
  }
  if (qCons.length > 0 && matchedCons < qCons.length) return 0;

  let score = 100 + matchedCons * 35;

  // Reward signatures whose concrete constructors match the query without introducing extra types (e.g. Bool/Result).
  const qConSet = new Set(qCons);
  let extraCons = 0;
  for (const c of sConSet) {
    if (!qConSet.has(c)) extraCons += 1;
  }
  if (extraCons === 0) score += 35;
  else score -= Math.min(45, extraCons * 18);

  // Exact arity match is a strong signal; extra arguments get a mild penalty.
  const arityDiff = Math.abs(qParts.length - sParts.length);
  if (arityDiff === 0) score += 50;
  else score -= Math.min(40, arityDiff * 15);

  // Return-type alignment (last arrow segment).
  const qRetCons = extractConstructors(qParts[qParts.length - 1] ?? "");
  const sRetCons = extractConstructors(sParts[sParts.length - 1] ?? "");
  if (qRetCons.length > 0 && qRetCons.every((c) => sRetCons.includes(c))) {
    score += 45;
  }

  // Higher-order argument check: query expects `(a -> b)` parameter.
  const qHasFnArg = qParts.slice(0, -1).some((p) => p.includes("->"));
  const sHasFnArg = sParts.slice(0, -1).some((p) => p.includes("->"));
  if (qHasFnArg && sHasFnArg) score += 40;
  else if (qHasFnArg && !sHasFnArg) score -= 50;

  // Bonus for matching argument positions in order.
  const minLen = Math.min(qParts.length, sParts.length);
  for (let i = 0; i < minLen; i += 1) {
    const qc = extractConstructors(qParts[i] ?? "");
    const sc = extractConstructors(sParts[i] ?? "");
    if (qc.length > 0 && qc.every((c) => sc.includes(c))) score += 20;
  }

  // Prefer concise signatures on ties.
  score -= Math.min(20, Math.floor(sig.length / 25));
  return Math.max(0, score);
};

const fuzzySubsequence = (needle: string, haystack: string): boolean => {
  let j = 0;
  for (let i = 0; i < haystack.length && j < needle.length; i += 1) {
    if (haystack[i] === needle[j]) j += 1;
  }
  return j === needle.length;
};

const scoreName = (qLower: string, name: string, modName: string, summary: string, sig: string): number => {
  const nLower = name.toLowerCase();
  const qnLower = `${modName.toLowerCase()}.${nLower}`;
  if (nLower === qLower || qnLower === qLower) return 1000;
  if (nLower.startsWith(qLower)) return 700 - Math.min(100, nLower.length);
  if (qnLower.startsWith(qLower)) return 650 - Math.min(100, qnLower.length);
  if (nLower.includes(qLower)) return 420 - nLower.indexOf(qLower) * 3;
  if (qnLower.includes(qLower)) return 360;
  const words = qLower.split(/\s+/).filter(Boolean);
  if (words.length > 1 && words.every((w) => qnLower.includes(w) || summary.toLowerCase().includes(w))) {
    return 320;
  }
  if (qLower.length >= 3 && fuzzySubsequence(qLower, nLower)) return 210;
  if (summary.toLowerCase().includes(qLower)) return 140;
  if (sig.toLowerCase().includes(qLower)) return 110;
  return 0;
};

const kindLabel = (k: string): string => {
  switch (k) {
    case "m": return "module";
    case "t": return "type";
    case "c": return "class";
    case "s": return "service";
    case "e": return "effect";
    default: return "value";
  }
};

export const searchApi = async (ru: boolean, rawQuery: string, filter: string): Promise<ApiHit[]> => {
  const query = rawQuery.trim();
  if (query === "") return [];
  const data = await loadIndex();
  const prefix = `${localePrefix(ru)}/api`;
  const typeMode = isTypeQuery(query);
  const qLower = query.toLowerCase();
  const scored: Array<{ score: number; hit: ApiHit }> = [];

  if (!typeMode && (filter === "all" || filter === "module")) {
    for (const mod of data.m) {
      const mLower = mod.n.toLowerCase();
      let score = 0;
      if (mLower === qLower) score = 1100;
      else if (mLower.startsWith(qLower)) score = 760 - Math.min(80, mLower.length);
      else if (mLower.includes(qLower)) score = 460;
      else if (mod.s.toLowerCase().includes(qLower)) score = 160;
      if (score > 0) {
        if (mod.p === "std" || mod.p === "core") score += 25;
        scored.push({
          score,
          hit: {
            item_kind: "module",
            pkg: mod.p,
            mod_name: mod.n,
            name: mod.n,
            signature: `module ${mod.n}`,
            summary: mod.s,
            url: `${prefix}/${mod.n.toLowerCase()}/`,
          },
        });
      }
    }
  }

  for (const item of data.i) {
    const kind = kindLabel(item.k);
    if (filter !== "all") {
      if (filter === "service" && kind !== "service" && kind !== "effect") continue;
      if (filter !== "service" && kind !== filter) continue;
    }
    let score = typeMode
      ? item.k === "v"
        ? scoreTypeSignature(query, item.t)
        : 0
      : scoreName(qLower, item.n, item.m, item.s, item.t);

    if (score > 0) {
      if (item.p === "std" || item.p === "core") score += 20;
      scored.push({
        score,
        hit: {
          item_kind: kind,
          pkg: item.p,
          mod_name: item.m,
          name: item.n,
          signature: item.t,
          summary: item.s,
          url: `${prefix}/${item.r}/#${item.a}`,
        },
      });
    }
  }

  scored.sort((a, b) => b.score - a.score || a.hit.name.localeCompare(b.hit.name));
  return scored.slice(0, 30).map((entry) => entry.hit);
};

export const openApiSearch = (): void => {
  const dialog = document.querySelector<HTMLDialogElement>("#flick-api-search-dialog");
  if (!dialog) return;
  if (!dialog.open) dialog.showModal();
  const input = dialog.querySelector<HTMLInputElement>("#flick-api-search-input");
  input?.focus();
  input?.select();
};

export const closeApiSearch = (): void => {
  document.querySelector<HTMLDialogElement>("#flick-api-search-dialog")?.close();
};

export const navigateTo = (url: string): void => {
  closeApiSearch();
  window.location.assign(url);
};
