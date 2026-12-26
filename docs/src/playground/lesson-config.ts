/** Pure transport projection shared by server rendering and browser hydration. */
import type { Exercise, ExerciseMetadata } from "../../exercises/load.ts";

/** The files of a step as the editor's tabs show them: the learner's come first. */
export const tabs = (files: Readonly<Record<string, string>>, edit: ReadonlyArray<string>) =>
  Object.entries(files)
    .map(([path, text]) => ({ path, text, edit: edit.includes(path) }))
    .toSorted((a, b) => Number(b.edit) - Number(a.edit));

export const lessonConfiguration = (exercise: (ExerciseMetadata & Partial<Pick<Exercise, "project">>) | undefined) => ({
  lesson_title: exercise?.title ?? "",
  lesson_title_ru: exercise?.title_ru ?? "",
  lesson_task: exercise?.task ?? "",
  lesson_task_ru: exercise?.task_ru ?? "",
  lesson_hints: [...exercise?.hints ?? []],
  lesson_hints_ru: [...exercise?.hints_ru ?? []],
  lesson_question: exercise?.question?.text ?? "",
  lesson_question_ru: exercise?.question?.text_ru ?? "",
  lesson_choices: [...exercise?.question?.choices ?? []],
  lesson_choices_ru: [...exercise?.question?.choices_ru ?? []],
  // the right choice, or -1 without a question
  lesson_answer: exercise?.question?.answer ?? -1,
  // what the check compares, which the goal shows; an empty export shows no goal
  lesson_export: exercise?.check.export ?? "",
  lesson_arguments: [...exercise?.check.argument_types ?? []],
  lesson_returns: exercise?.check.return_type ?? "",
  lesson_runs: exercise?.check.runs ?? false,
  lesson_output: exercise?.check.output ?? "",
  // a step of a project course, or no files
  lesson_files: tabs(exercise?.project?.files ?? {}, exercise?.project?.edit ?? []),
  lesson_local: exercise?.project?.local ?? false,
});
