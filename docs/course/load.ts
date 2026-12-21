/** Build/CI-only reading of the courses' index: their lessons, chapters, and exercises, in order. */
import { readFileSync } from "node:fs";
import path from "node:path";

export interface CourseLesson {
  readonly id: string;
  readonly en: string;
  readonly ru: string;
  /** Optional narrative chapter slug under the course's directory. */
  readonly page?: string;
  /** The lesson of the tour that shows what the exercises ask for. */
  readonly tour?: string;
  readonly exercises: ReadonlyArray<string>;
}

export interface Course {
  readonly id: string;
  /** Optional subdirectory under `course/` (empty for the root Foundations course). */
  readonly base?: string;
  readonly en: string;
  readonly ru: string;
  readonly description_en?: string;
  readonly description_ru?: string;
  readonly lessons: ReadonlyArray<CourseLesson>;
}

/** Every course, from the site's root, as the tour's and the exercises' loaders read theirs. */
export const courses = (): ReadonlyArray<Course> =>
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- `test/course.test.ts` checks the index against the exercises and pages
  (JSON.parse(readFileSync(path.join(process.cwd(), "course/index.json"), "utf8")) as { courses: ReadonlyArray<Course> }).courses;

/** Looks up one course by its `id`. */
export const courseById = (id: string): Course => {
  const found = courses().find((course) => course.id === id);
  if (found === undefined) throw new Error(`No course ${id}`);
  return found;
};

/** Finds the course that owns `exercise`. */
export const courseOfExercise = (exercise: string): Course => {
  const found = courses().find((course) => course.lessons.some((lesson) => lesson.exercises.includes(exercise)));
  if (found === undefined) throw new Error(`No course owns exercise ${exercise}`);
  return found;
};

/** The page basename of an exercise under its course directory: `values/01` is `values-01`. */
export const pageOf = (exercise: string): string => exercise.replace("/", "-");

/** The full docs slug of a page inside `course`: e.g. `course/values-01` or `course/lisp/01-overview`. */
export const slugOf = (course: Course, page: string): string =>
  course.base ? `course/${course.base}/${page}` : `course/${page}`;

/** Every ordered page inside a course (chapters and exercises interleaved in syllabus order). */
export interface CourseItem {
  readonly kind: "chapter" | "exercise";
  readonly lessonId: string;
  readonly slug: string;
  readonly exercise?: string;
  readonly key?: string;
}

export const courseItems = (course: Course): ReadonlyArray<CourseItem> =>
  course.lessons.flatMap((lesson) => {
    const items: CourseItem[] = [];
    if (lesson.page !== undefined) {
      items.push({ kind: "chapter", lessonId: lesson.id, slug: lesson.page });
    }
    for (const exercise of lesson.exercises) {
      items.push({
        kind: "exercise",
        lessonId: lesson.id,
        slug: pageOf(exercise),
        exercise,
        key: exercise.replaceAll("/", "."),
      });
    }
    return items;
  });
