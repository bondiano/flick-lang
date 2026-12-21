// The courses: their index, their chapters, their exercises, and their pages agree.
import assert from "node:assert/strict";
import { existsSync, readdirSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { courses, pageOf } from "../course/load.ts";
import { loadExercise } from "../exercises/load.ts";

const docs = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");

test("every course chapter and exercise exists, once, with a page in each locale and nothing else", () => {
  const allCourses = courses();
  const allExercises = allCourses.flatMap((course) => course.lessons.flatMap((lesson) => lesson.exercises));
  assert.equal(new Set(allExercises).size, allExercises.length, "an exercise is listed twice");
  for (const id of allExercises) assert.ok(loadExercise(id).title !== "", id);

  for (const course of allCourses) {
    const subdir = course.base ? path.join("course", course.base) : "course";
    const expected = course.lessons.flatMap((lesson) => [
      ...(lesson.page !== undefined ? [lesson.page] : []),
      ...lesson.exercises.map(pageOf),
    ]).sort();
    for (const locale of ["", "ru/"]) {
      const dir = path.join(docs, "src/content/docs", locale, subdir);
      const entries = readdirSync(dir, { withFileTypes: true })
        .filter((entry) => entry.isFile())
        .map((entry) => entry.name.replace(/\.mdx?$/, ""));
      assert.deepEqual(entries.filter((name) => name !== "index").sort(), expected, `pages of ${locale || "en/"}${subdir}`);
    }
  }
});

test("a lesson that names a lesson of the tour names one that exists, and Foundations' capstone has no hints", () => {
  for (const course of courses()) {
    for (const lesson of course.lessons) {
      if (lesson.tour !== undefined) assert.ok(existsSync(path.join(docs, "src/content/docs/tour", `${lesson.tour}.mdx`)), lesson.tour);
    }
    if (course.id === "foundations") {
      const last = course.lessons.at(-1);
      for (const id of last?.exercises ?? []) assert.deepEqual(loadExercise(id).hints, [], id);
    }
  }
});
