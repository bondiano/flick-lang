/** Build/CI-only reading of a project course: a topic whose exercises are steps of one program. */
import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";

/** The text of each file of a project, by its path from the project's root. */
export type Files = Readonly<Record<string, string>>;

/** What a step keeps on disk: only the files it adds or changes. */
export interface StepLayers {
  /** Files the page gives, which the learner reads. */
  readonly starter: Files;
  /** The learner's files as the reference answer writes them. */
  readonly solution: Files;
  /** The learner's files of an answer that compiles and fails the suite. */
  readonly broken: Files;
  /** The files the learner writes. */
  readonly edit: ReadonlyArray<string>;
  /** Files of the step before that this one starts without. */
  readonly remove: ReadonlyArray<string>;
}

/** The whole project at one step. */
export interface StepState {
  /** Where the learner starts from the reference: the answer to the step before with this step's files. */
  readonly start: Files;
  readonly solution: Files;
  readonly broken: Files;
  readonly edit: ReadonlyArray<string>;
  /** The files the learner wrote in the steps before, which their own code replaces. */
  readonly written: ReadonlyArray<string>;
}

/** The states of a project, each built on the reference answer before it. */
export const stepStates = (steps: ReadonlyArray<StepLayers>): ReadonlyArray<StepState> => {
  const written = new Set<string>();
  let before: Files = {};
  return steps.map((step, index) => {
    const fail = (why: string): never => { throw new Error(`step ${index + 1}: ${why}`); };
    for (const file of step.remove) if (!(file in before)) fail(`no ${file} to remove`);
    for (const file of Object.keys(step.starter)) if (written.has(file)) fail(`${file} would replace what the learner wrote`);
    for (const layer of [step.solution, step.broken]) {
      for (const file of Object.keys(layer)) if (!step.edit.includes(file)) fail(`${file} is not one of the learner's files`);
    }
    const start: Files = {
      ...Object.fromEntries(Object.entries(before).filter(([file]) => !step.remove.includes(file))),
      ...step.starter,
    };
    const carried = [...written].filter((file) => file in start);
    for (const file of step.edit) {
      if (!(file in start)) fail(`the learner starts without ${file}`);
      written.add(file);
    }
    const solution = { ...start, ...step.solution };
    before = solution;
    return { start, solution, broken: { ...solution, ...step.broken }, edit: step.edit, written: carried };
  });
};

const filesOf = (dir: string): Files =>
  existsSync(dir)
    ? Object.fromEntries(readdirSync(dir, { recursive: true, withFileTypes: true })
      .filter((entry) => entry.isFile())
      .map((entry) => path.join(entry.parentPath, entry.name))
      .toSorted()
      .map((file) => [path.relative(dir, file).replaceAll("\\", "/"), readFileSync(file, "utf8")]))
    : {};

/** Whether `dir` holds a step: its answer is a directory of files, not `solution.fl`. */
export const isStep = (dir: string): boolean => existsSync(path.join(dir, "solution"));

export const readLayers = (dir: string, edit: ReadonlyArray<string>, remove: ReadonlyArray<string>): StepLayers => ({
  starter: filesOf(path.join(dir, "starter")),
  solution: filesOf(path.join(dir, "solution")),
  broken: filesOf(path.join(dir, "broken")),
  edit,
  remove,
});
