/** Build/CI-only TOML decoding. Only normalized exercise data reaches the browser. */
import { existsSync, readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import { parse } from "smol-toml";
import type { ExerciseCheck } from "../src/playground/exercise.ts";
import { manifest } from "./project-files.ts";
import { isStep, readLayers, stepStates, type Files } from "./steps.ts";

export interface ExerciseMetadata {
  readonly check: ExerciseCheck;
  readonly title: string;
  readonly title_ru: string;
  readonly task: string;
  readonly task_ru: string;
  /** Shown one at a time, in order; none for an exercise to solve alone. */
  readonly hints: ReadonlyArray<string>;
  readonly hints_ru: ReadonlyArray<string>;
  /** A question to answer as well, by the index of its right choice. */
  readonly question?: Question;
  /** Pin to `"main"` when the exercise requires unreleased features. */
  readonly compiler?: "main";
}
/** A step of a project course: the files of the program and what the learner does with them. */
export interface ProjectStep {
  /** The step before, whose passing code this one starts from; empty for the first. */
  readonly previous: string;
  readonly files: Files;
  readonly solution: Files;
  readonly edit: ReadonlyArray<string>;
  /** The files whose text comes from the learner's step before, when it passed. */
  readonly written: ReadonlyArray<string>;
  /** A step the browser cannot check: `flick test` on the learner's machine does, in a project with this manifest. */
  readonly local: boolean;
  readonly manifest: string;
}
export interface Question {
  readonly text: string;
  readonly text_ru: string;
  readonly choices: ReadonlyArray<string>;
  readonly choices_ru: ReadonlyArray<string>;
  readonly answer: number;
}
/** What the check compares of a one-file exercise: its export's type and the output. */
const signature = (config: Record<string, unknown>, id: string, text: (key: string, allowEmpty?: boolean) => string) => {
  const args = config.argument_types;
  if (!Array.isArray(args) || args.length === 0 || !args.every((arg): arg is string => typeof arg === "string" && /^(string|number|boolean)$/.test(arg))) throw new Error(`${id}: invalid argument_types`);
  const exported = text("export");
  const result = text("return_type");
  if (!/^[A-Za-z_]\w*$/.test(exported) || !/^(string|number|boolean|void)$/.test(result)) throw new Error(`${id}: invalid signature`);
  const runs = config.runs ?? false;
  if (typeof runs !== "boolean") throw new Error(`${id}: invalid runs`);
  return { export: exported, argument_types: args, return_type: result, output: text("output", true), ...(runs ? { runs } : {}) };
};
/** A step has no signature or output to compare: its suite is the whole check. */
const noSignature = { export: "", argument_types: [], return_type: "", output: "" };
// Production prerendering relocates this module into a generated server chunk.
const root = path.join(process.cwd(), "exercises");
export const parseExerciseMetadata = (source: string, id: string, step = false): ExerciseMetadata => {
  const config = parse(source);
  const text = (key: string, allowEmpty = false): string => {
    const value = config[key];
    if (typeof value !== "string" || (!allowEmpty && value.length === 0)) throw new Error(`${id}: missing string ${key}`);
    return value;
  };
  const texts = (key: string): ReadonlyArray<string> => {
    const value = config[key];
    if (!Array.isArray(value) || !value.every((item): item is string => typeof item === "string" && item.length > 0)) throw new Error(`${id}: invalid ${key}`);
    return value;
  };
  // one `hint` is a list of one; `hints = []` leaves the exercise without any
  const [hints, hintsRu] = config.hints === undefined ? [[text("hint")], [text("hint_ru")]] : [texts("hints"), texts("hints_ru")];
  if (hints.length !== hintsRu.length) throw new Error(`${id}: hints and hints_ru differ in length`);
  let question: Question | undefined;
  if (config.question !== undefined) {
    const choices = texts("choices");
    const choicesRu = texts("choices_ru");
    const answer = config.answer;
    if (choices.length < 2 || choices.length !== choicesRu.length) throw new Error(`${id}: invalid choices`);
    if (typeof answer !== "number" || !Number.isInteger(answer) || answer < 0 || answer >= choices.length) throw new Error(`${id}: invalid answer`);
    question = { text: text("question"), text_ru: text("question_ru"), choices, choices_ru: choicesRu, answer };
  }
  const starterError = config.starter_error ?? "FLICK-T003";
  if (typeof starterError !== "string" || !/^FLICK-[A-Z]\d{3}$/.test(starterError)) throw new Error(`${id}: invalid starter_error`);
  const compiler = config.compiler;
  if (compiler !== undefined && compiler !== "main") throw new Error(`${id}: invalid compiler`);
  return {
    check: { ...(step ? noSignature : signature(config, id, text)), starter_error: starterError },
    title: text("title"), title_ru: text("title_ru"), task: text("task"), task_ru: text("task_ru"),
    hints, hints_ru: hintsRu,
    ...(question ? { question } : {}),
    ...(compiler ? { compiler } : {}),
  };
};

export interface Exercise extends ExerciseMetadata {
  readonly starter: string;
  readonly solution: string;
  readonly project?: ProjectStep;
}

/** The steps of the project `topic`, in order: their directories are numbered. */
export const stepsOf = (topic: string): ReadonlyArray<string> =>
  readdirSync(path.join(root, topic)).filter((name) => /^\d+$/.test(name)).toSorted().map((name) => `${topic}/${name}`);

const names = (config: Record<string, unknown>, key: string, id: string): ReadonlyArray<string> => {
  const value = config[key] ?? [];
  if (!Array.isArray(value) || !value.every((name): name is string => typeof name === "string" && !name.split("/").includes(".."))) throw new Error(`${id}: invalid ${key}`);
  return value;
};

/** Every state of the project `topic`, built from its first step on. */
export const projectStates = (topic: string) => {
  const steps = stepsOf(topic).map((id) => {
    const dir = path.join(root, id);
    const config = parse(readFileSync(path.join(dir, "check.toml"), "utf8"));
    if (config.local !== undefined && typeof config.local !== "boolean") throw new Error(`${id}: invalid local`);
    if (typeof config.starter !== "string") throw new Error(`${id}: starter says how the check answers where the learner starts`);
    return { id, local: config.local === true, starter: config.starter, layers: readLayers(dir, names(config, "edit", id), names(config, "remove", id)) };
  });
  const states = stepStates(steps.map((step) => step.layers));
  return steps.map(({ id, local, starter }, index) => ({ id, local, starter, state: states[index]! }));
};

const projectStep = (id: string): ProjectStep => {
  const steps = projectStates(id.slice(0, id.indexOf("/")));
  const index = steps.findIndex((step) => step.id === id);
  const { local, state } = steps[index]!;
  return {
    previous: steps[index - 1]?.id ?? "",
    files: state.start, solution: state.solution, edit: state.edit, written: state.written, local, manifest,
  };
};

export const loadExercise = (id: string): Exercise => {
  if (!/^[a-z-]+\/\d+$/.test(id)) throw new Error(`Invalid exercise ID: ${id}`);
  const dir = path.join(root, id);
  const step = isStep(dir);
  const metadata = parseExerciseMetadata(readFileSync(path.join(dir, "check.toml"), "utf8"), id, step);
  const suite = path.join(dir, "suite.fl");
  if (step && !existsSync(suite)) throw new Error(`${id}: a step has a suite`);
  const check = { ...metadata.check, ...(existsSync(suite) ? { suite: readFileSync(suite, "utf8") } : {}) };
  if (step) {
    const project = projectStep(id);
    const first = project.edit[0];
    if (first === undefined) throw new Error(`${id}: the learner edits no file`);
    return { ...metadata, compiler: "main", check, starter: project.files[first] ?? "", solution: "", project };
  }
  return {
    ...metadata,
    check,
    starter: readFileSync(path.join(dir, "starter.fl"), "utf8"),
    solution: readFileSync(path.join(dir, "solution.fl"), "utf8"),
  };
};
