/** Build/CI-only reading of the tour's index; the order of the lessons lives in `index.json` alone. */
import { readFileSync } from "node:fs";
import path from "node:path";

export interface Chapter {
  readonly id: string;
  readonly en: string;
  readonly ru: string;
}
/** A lesson shows one program: its own file, a file of the gallery, or the starter of an exercise. */
export interface Lesson {
  readonly id: string;
  readonly chapter: Chapter;
  /** `run`, `ui`, `local`, or `fail` and its diagnostic code; empty for an exercise. */
  readonly expect: string;
  /** The program the lesson opens with; absent for an exercise, which brings its own. */
  readonly file?: string;
  /** What a `run` lesson prints, in both profiles. */
  readonly stdout?: string;
  /** The official packages its program selects in the browser; `std` alone when absent. */
  readonly packages?: ReadonlyArray<string>;
  readonly exercise?: string;
  /** Native checks, separate from the browser's single-module main runner. */
  readonly local?: LocalCheck;
  /** Pin to `"main"` when the lesson teaches unreleased features absent from the latest release. */
  readonly compiler?: "main";
}

export interface LocalCheck {
  readonly command: "test" | "prove" | "check" | "run";
  readonly exit: number;
  readonly contains: ReadonlyArray<string>;
  readonly flags?: ReadonlyArray<string>;
  readonly listed?: ReadonlyArray<string>;
  readonly printed?: ReadonlyArray<string>;
  readonly files?: Readonly<Record<string, string>>;
  readonly targets?: ReadonlyArray<"js" | "go">;
  readonly source?: "src" | "test" | "proofs";
  readonly forbidOnly?: boolean;
  readonly adapter?: boolean;
}

interface Entry {
  readonly id: string;
  readonly expect?: string;
  readonly packages?: ReadonlyArray<string>;
  readonly example?: string;
  readonly exercise?: string;
  readonly local?: LocalCheck;
  readonly compiler?: "main";
}
interface Index {
  readonly chapters: ReadonlyArray<Chapter & { readonly lessons: ReadonlyArray<Entry> }>;
}

const read = <T>(file: string): T =>
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- `test/tour.test.ts` checks the index against the files
  JSON.parse(readFileSync(file, "utf8")) as T;

/** Every lesson in the order of the tour. */
export const lessons = (): ReadonlyArray<Lesson> => {
  // From the site's root, as `exercises/load.ts` reads its files: prerendering moves this module.
  const site = process.cwd();
  const gallery = path.join(site, "src/playground/examples");
  const index = read<{
    groups: ReadonlyArray<{ examples: ReadonlyArray<{ id: string; expect: string; packages?: ReadonlyArray<string> }> }>;
  }>(path.join(gallery, "index.json")).groups.flatMap((group) => group.examples);
  const examples = new Map(index.map((entry) => [entry.id, entry.expect]));
  const selections = new Map(index.map((entry) => [entry.id, entry.packages]));
  return read<Index>(path.join(site, "tour/index.json")).chapters.flatMap(({ lessons: entries, ...chapter }) =>
    entries.map((entry): Lesson => {
      if (entry.exercise !== undefined) {
        return {
          id: entry.id,
          chapter,
          expect: "",
          exercise: entry.exercise,
          ...(entry.compiler ? { compiler: entry.compiler } : {}),
        };
      }
      if (entry.example !== undefined && !examples.has(entry.example)) throw new Error(`tour lesson ${entry.id}: no gallery example ${entry.example}`);
      const [file, expect] = entry.example === undefined
        ? [path.join(site, "tour", chapter.id, `${entry.id}.fl`), entry.expect ?? ""]
        : [path.join(gallery, `${entry.example}.fl`), examples.get(entry.example) ?? ""];
      if (expect === "") throw new Error(`tour lesson ${entry.id}: no expectation`);
      const packages = entry.example === undefined ? entry.packages : selections.get(entry.example);
      return {
        id: entry.id,
        chapter,
        expect,
        file,
        ...(packages ? { packages } : {}),
        ...(expect === "run" ? { stdout: file.replace(/\.fl$/, ".stdout") } : {}),
        ...(entry.local ? { local: entry.local } : {}),
        ...(entry.compiler ? { compiler: entry.compiler } : {}),
      };
    }),
  );
};

/** The chapters of `entries`, each once, in their order. */
export const chapters = (entries: ReadonlyArray<Lesson>): ReadonlyArray<Chapter> => [
  ...new Map(entries.map((entry) => [entry.chapter.id, entry.chapter])).values(),
];

/** The lesson of a tour page, by its slug under `tour/`. */
export const lesson = (id: string): Lesson => {
  const found = lessons().find((entry) => entry.id === id);
  if (found === undefined) throw new Error(`No tour lesson ${id}`);
  return found;
};
