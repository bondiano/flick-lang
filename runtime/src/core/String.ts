// The `String` bindings of the standard library without Effect: string
// operations on plain data, curried as the bindings call them.
import { constructorName } from "../tags.ts";
import { EQ, GT, LT, fromNullable, none, type Option, type Ordering, some } from "./data.ts";

/** A whole count, 0 for a negative one or NaN. */
const count = (n: number): number => (n > 0 ? Math.floor(n) : 0);

export const trim = (self: string): string => self.trim();
export const trimStart = (self: string): string => self.trimStart();
export const trimEnd = (self: string): string => self.trimEnd();
export const length = (self: string): number => self.length;
export const isNonEmpty = (self: string): boolean => self.length > 0;

/** `"".split("")` is `[]`; the result is `[self]` then. */
export const flickSplit = (separator: string, self: string): Array<string> => {
  const out = self.split(separator);
  return out.length > 0 ? out : [self];
};
export const split =
  (separator: string) =>
  (self: string): Array<string> =>
    flickSplit(separator, self);

export const flickIncludes = (part: string, self: string): boolean => self.includes(part);
export const includes = (part: string) => (self: string) => flickIncludes(part, self);
export const flickStartsWith = (prefix: string, self: string): boolean => self.startsWith(prefix);
export const startsWith = (prefix: string) => (self: string) => flickStartsWith(prefix, self);
export const flickEndsWith = (suffix: string, self: string): boolean => self.endsWith(suffix);
export const endsWith = (suffix: string) => (self: string) => flickEndsWith(suffix, self);

const found = (i: number): Option<number> => (i >= 0 ? some(i) : none);
export const flickIndexOf = (part: string, self: string): Option<number> => found(self.indexOf(part));
export const indexOf = (part: string) => (self: string) => flickIndexOf(part, self);
export const flickLastIndexOf = (part: string, self: string): Option<number> => found(self.lastIndexOf(part));
export const lastIndexOf = (part: string) => (self: string) => flickLastIndexOf(part, self);

export const toUpperCase = (self: string): string => self.toUpperCase();
export const toLowerCase = (self: string): string => self.toLowerCase();
export const flickToLocaleUpperCase = (locale: string, self: string): string => self.toLocaleUpperCase(locale);
export const toLocaleUpperCase = (locale: string) => (self: string) => flickToLocaleUpperCase(locale, self);
export const flickToLocaleLowerCase = (locale: string, self: string): string => self.toLocaleLowerCase(locale);
export const toLocaleLowerCase = (locale: string) => (self: string) => flickToLocaleLowerCase(locale, self);

const firstWidth = (s: string): number => {
  const c = s.charCodeAt(0);
  if (c >= 0xd800 && c <= 0xdbff && s.length > 1) {
    const d = s.charCodeAt(1);
    if (d >= 0xdc00 && d <= 0xdfff) return 2;
  }
  return 1;
};

/** The first code point in upper case; a leading lone surrogate stays unchanged. */
export const capitalize = (self: string): string => {
  if (self.length === 0) return self;
  const n = firstWidth(self);
  return self.slice(0, n).toUpperCase() + self.slice(n);
};

/** The first code point in lower case; a leading lone surrogate stays unchanged. */
export const uncapitalize = (self: string): string => {
  if (self.length === 0) return self;
  const n = firstWidth(self);
  return self.slice(0, n).toLowerCase() + self.slice(n);
};

export const flickSlice = (start: number, end: number, self: string): string => self.slice(start, end);
export const slice = (start: number, end: number) => (self: string) => flickSlice(start, end, self);
export const flickSubstring = (start: number, end: number, self: string): string => self.substring(start, end);
export const substring = (start: number, end: number) => (self: string) => flickSubstring(start, end, self);
export const flickTakeLeft = (n: number, self: string): string => self.slice(0, count(n));
export const takeLeft = (n: number) => (self: string) => flickTakeLeft(n, self);
export const flickTakeRight = (n: number, self: string): string =>
  self.slice(self.length - Math.min(count(n), self.length));
export const takeRight = (n: number) => (self: string) => flickTakeRight(n, self);

export const flickAt = (index: number, self: string): Option<string> => fromNullable(self.at(index));
export const at = (index: number) => (self: string) => flickAt(index, self);
export const flickCharAt = (index: number, self: string): Option<string> => {
  const c = self.charAt(index);
  return c.length > 0 ? some(c) : none;
};
export const charAt = (index: number) => (self: string) => flickCharAt(index, self);
export const flickCharCodeAt = (index: number, self: string): Option<number> => {
  const c = self.charCodeAt(index);
  return Number.isNaN(c) ? none : some(c);
};
export const charCodeAt = (index: number) => (self: string) => flickCharCodeAt(index, self);
export const flickCodePointAt = (index: number, self: string): Option<number> => fromNullable(self.codePointAt(index));
export const codePointAt = (index: number) => (self: string) => flickCodePointAt(index, self);

/** `String.locale_compare locale that self`. */
export const flickLocaleCompare = (locale: string, that: string, self: string): Ordering => {
  const n = self.localeCompare(that, [locale]);
  return n < 0 ? LT : n > 0 ? GT : EQ;
};

type Form = "NFC" | "NFD" | "NFKC" | "NFKD";

const isForm = (name: string): name is Form => name === "NFC" || name === "NFD" || name === "NFKC" || name === "NFKD";

/** `String.normalize form self`: the form is a `String.NormalForm`. */
export const flickNormalize = (form: Readonly<{ _tag: string }>, self: string): string => {
  const name = constructorName(form._tag);
  return isForm(name) ? self.normalize(name) : self;
};

export const flickPadStart = (maxLength: number, fill: string, self: string): string => self.padStart(maxLength, fill);
export const padStart = (maxLength: number, fill: string) => (self: string) => flickPadStart(maxLength, fill, self);
export const flickPadEnd = (maxLength: number, fill: string, self: string): string => self.padEnd(maxLength, fill);
export const padEnd = (maxLength: number, fill: string) => (self: string) => flickPadEnd(maxLength, fill, self);
export const flickRepeat = (n: number, self: string): string => self.repeat(count(n));
export const repeat = (n: number) => (self: string) => flickRepeat(n, self);

const CR = 13;
const LF = 10;

/** The lines split at `\n`, `\r` or `\r\n`, with their breaks when `keep`; no empty last line. */
const linesOf = (s: string, keep: boolean): Array<string> => {
  const out: Array<string> = [];
  let i = 0;
  while (i < s.length) {
    const start = i;
    while (i < s.length && s.charCodeAt(i) !== CR && s.charCodeAt(i) !== LF) i++;
    let end = i;
    if (i < s.length) {
      i += s.charCodeAt(i) === CR && s.charCodeAt(i + 1) === LF ? 2 : 1;
      if (keep) end = i;
    }
    out.push(s.substring(start, end));
  }
  return out;
};

export const flickLines = (self: string): Array<string> => linesOf(self, false);
export const flickLinesWithSeparators = (self: string): Array<string> => linesOf(self, true);

const stripLine = (line: string, margin: string): string => {
  let i = 0;
  while (i < line.length && line.charAt(i) <= " ") i++;
  return i < line.length && line.charAt(i) === margin ? line.substring(i + 1) : line;
};

export const flickStripMarginWith = (margin: string, self: string): string =>
  linesOf(self, true)
    .map((line) => stripLine(line, margin))
    .join("");
export const stripMarginWith = (margin: string) => (self: string) => flickStripMarginWith(margin, self);
export const stripMargin = (self: string): string => flickStripMarginWith("|", self);

const isAllUnderscores = (s: string): boolean => s.length % 2 === 0 && s[0] === "_" && /^_+$/.test(s);

const snakeTo = (first: (c: string) => string) => (self: string) => {
  if (self.length === 0 || isAllUnderscores(self)) return "";
  let str = first(self.charAt(0));
  for (let i = 1; i < self.length; i++) {
    str += self[i] === "_" ? self.charAt(++i).toUpperCase() : self.charAt(i);
  }
  return str;
};

export const snakeToCamel = snakeTo((c) => c);
export const snakeToPascal = snakeTo((c) => c.toUpperCase());
export const snakeToKebab = (self: string): string => self.replace(/_/g, "-");
export const camelToSnake = (self: string): string => self.replace(/([A-Z])/g, "_$1").toLowerCase();
export const pascalToSnake = (self: string): string =>
  (self.slice(0, 1) + self.slice(1).replace(/([A-Z])/g, "_$1")).toLowerCase();
export const kebabToSnake = (self: string): string => self.replace(/-/g, "_");

const SPLIT = [/([a-z0-9])([A-Z])/g, /([A-Z])([A-Z][a-z])/g, /([A-Z])([0-9])/gi, /([0-9])([A-Z])/gi];
const CONFIG_SPLIT = [/([a-z0-9])([A-Z])/g, /([A-Z])([A-Z][a-z])/g];
const STRIP = /[^A-Z0-9]+/gi;

/** The words, split and stripped, each transformed, joined by `delimiter`. */
const normalizeCase =
  (splitters: ReadonlyArray<RegExp>, delimiter: string, transform: (word: string, i: number) => string) =>
  (input: string): string => {
    let result = splitters.reduce((s, re) => s.replace(re, "$1\0$2"), input).replace(STRIP, "\0");
    let start = 0;
    let end = result.length;
    while (result.charAt(start) === "\0") start++;
    while (result.charAt(end - 1) === "\0") end--;
    if (start >= end) return "";
    result = result.slice(start, end);
    return result.split("\0").map(transform).join(delimiter);
  };

const lower = (word: string): string => word.toLowerCase();
const upper = (word: string): string => word.toUpperCase();
const pascalWord = (word: string): string => word.charAt(0).toUpperCase() + word.substring(1).toLowerCase();

export const noCase = normalizeCase(SPLIT, " ", lower);
export const pascalCase = normalizeCase(SPLIT, "", pascalWord);
export const camelCase = normalizeCase(SPLIT, "", (word, i) => (i === 0 ? lower(word) : pascalWord(word)));
export const constantCase = normalizeCase(SPLIT, "_", upper);
export const configCase = normalizeCase(CONFIG_SPLIT, "_", upper);
export const kebabCase = normalizeCase(SPLIT, "-", lower);
export const snakeCase = normalizeCase(SPLIT, "_", lower);
