// Effect's `String` for the bindings of the standard library, and the
// adapters where a Flick value differs from what Effect takes.
import { type Option, String as Str } from "effect";

import type { Ordering } from "../data.ts";
import { constructorName } from "@flick-lang/runtime/tags";
import { toOrdering } from "./ordering.ts";

export * from "effect/String";

export const flickSplit = (separator: string, self: string): Array<string> => Str.split(self, separator);
export const flickIncludes = (part: string, self: string): boolean => Str.includes(part)(self);
export const flickStartsWith = (prefix: string, self: string): boolean => Str.startsWith(prefix)(self);
export const flickEndsWith = (suffix: string, self: string): boolean => Str.endsWith(suffix)(self);
export const flickIndexOf = (part: string, self: string): Option.Option<number> => Str.indexOf(part)(self);
export const flickLastIndexOf = (part: string, self: string): Option.Option<number> => Str.lastIndexOf(part)(self);
export const flickToLocaleUpperCase = (locale: string, self: string): string => Str.toLocaleUpperCase(locale)(self);
export const flickToLocaleLowerCase = (locale: string, self: string): string => Str.toLocaleLowerCase(locale)(self);
export const flickSlice = (start: number, end: number, self: string): string => Str.slice(start, end)(self);
export const flickSubstring = (start: number, end: number, self: string): string => Str.substring(start, end)(self);
export const flickTakeLeft = (n: number, self: string): string => Str.takeLeft(n)(self);
export const flickTakeRight = (n: number, self: string): string => Str.takeRight(n)(self);
export const flickAt = (index: number, self: string): Option.Option<string> => Str.at(index)(self);
export const flickCharAt = (index: number, self: string): Option.Option<string> => Str.charAt(index)(self);
export const flickCharCodeAt = (index: number, self: string): Option.Option<number> => Str.charCodeAt(index)(self);
export const flickCodePointAt = (index: number, self: string): Option.Option<number> => Str.codePointAt(index)(self);
export const flickPadStart = (maxLength: number, fill: string, self: string): string =>
  Str.padStart(maxLength, fill)(self);
export const flickPadEnd = (maxLength: number, fill: string, self: string): string => Str.padEnd(maxLength, fill)(self);
export const flickRepeat = (n: number, self: string): string => Str.repeat(n)(self);
export const flickStripMarginWith = (margin: string, self: string): string => Str.stripMarginWith(margin)(self);
export const flickSearch = (expression: RegExp, self: string): Option.Option<number> => Str.search(expression)(self);
export const flickReplace = (expression: RegExp, replacement: string, self: string): string =>
  Str.replace(expression, replacement)(self);

/** `String.locale_compare locale that self`. */
export const flickLocaleCompare = (locale: string, that: string, self: string): Ordering =>
  toOrdering(Str.localeCompare(that, [locale])(self));

type Form = "NFC" | "NFD" | "NFKC" | "NFKD";

const isForm = (name: string): name is Form => name === "NFC" || name === "NFD" || name === "NFKC" || name === "NFKD";

/** `String.normalize form self`: the form is a `String.NormalForm`. */
export const flickNormalize = (form: Readonly<{ _tag: string }>, self: string): string => {
  const name = constructorName(form._tag);
  return isForm(name) ? Str.normalize(name)(self) : self;
};

/** `String.lines`: the lines of `linesIterator` as a list. */
export const flickLines = (self: string): Array<string> => Array.from(Str.linesIterator(self));

/** `String.lines_with_separators`. */
export const flickLinesWithSeparators = (self: string): Array<string> => Array.from(Str.linesWithSeparators(self));
