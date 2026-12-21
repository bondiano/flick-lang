// The course in a browser: hints one at a time, a question, Ctrl+Enter and the progress of the contents.
import { expect, type Page, test } from "@playwright/test";
import { readFileSync } from "node:fs";
import { replaceSource } from "./helpers.ts";
import { courseById, pageOf } from "../course/load.ts";

const foundations = courseById("foundations");
const exercises = foundations.lessons.flatMap((lesson) => lesson.exercises);
const ready = async (page: Page): Promise<void> => {
  await expect(page.locator(".fp-status")).not.toHaveClass(/fp-status-loading/, { timeout: 60_000 });
  await expect(page.locator(".fp-cm .cm-content")).toBeVisible();
};

test("Next leads through every exercise of the course", async ({ page }) => {
  test.setTimeout(exercises.length * 20_000);
  await page.goto("/course/");
  await page.locator(".tour-chapters a").first().click();
  for (const [index, id] of exercises.entries()) {
    await expect(page).toHaveURL(new RegExp(`/course/${pageOf(id)}/$`));
    await expect(page.locator(".fp-lesson")).toBeVisible({ timeout: 60_000 });
    if (index < exercises.length - 1) await page.locator('a[rel="next"]').click();
  }
});

test("hints open one at a time, and the last lesson has none", async ({ page }) => {
  await page.goto("/course/values-01/");
  await ready(page);
  const lesson = page.locator(".fp-lesson");
  await page.getByRole("button", { name: "Hint", exact: true }).click();
  await expect(lesson.locator("li")).toHaveCount(1);
  await page.getByRole("button", { name: "Next hint", exact: true }).click();
  await expect(lesson.locator("li")).toHaveCount(2);
  await expect(page.getByRole("button", { name: "Next hint", exact: true })).toBeDisabled();
  await page.goto("/course/capstone-01/");
  await ready(page);
  await expect(page.getByRole("button", { name: "Hint", exact: true })).toHaveCount(0);
});

test("a question is answered before the code counts, and Ctrl+Enter checks the answer", async ({ page }) => {
  await page.goto("/course/values-03/");
  await ready(page);
  const lesson = page.locator(".fp-lesson");
  await page.getByRole("button", { name: "Show solution" }).click();
  await page.locator(".cm-content").click();
  await page.keyboard.press("ControlOrMeta+Enter");
  await expect(lesson).toContainText("Answer the question first.", { timeout: 30_000 });
  await page.getByRole("button", { name: "Int -> Int -> Int", exact: true }).click();
  await page.locator(".cm-content").click();
  await page.keyboard.press("ControlOrMeta+Enter");
  await expect(lesson).toContainText("That answer is not right.", { timeout: 30_000 });
  await page.getByRole("button", { name: "Int -> Int -> Float", exact: true }).click();
  await page.locator(".cm-content").click();
  await page.keyboard.press("ControlOrMeta+Enter");
  await expect(lesson).toContainText("Correct.", { timeout: 30_000 });
  await page.goto("/course/");
  await expect(page.locator(".course-progress")).toContainText(`Exercises done: 1 of ${exercises.length}.`, { timeout: 30_000 });
  await expect(page.locator(".course-progress a")).toHaveAttribute("href", `./${pageOf(exercises[0] ?? "")}/`);
});

test("the Russian contents count the same exercises", async ({ page }) => {
  await page.goto("/ru/course/");
  await expect(page.locator(".course-progress")).toContainText(`Пройдено упражнений: 0 из ${exercises.length}.`, { timeout: 30_000 });
});

test("the course uses the top lesson rail and syllabus drawer without a fixed sidebar", async ({ page }) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/course/options-02/");
  await expect(page.locator(".site-docs-sidebar")).toHaveCount(0);
  await expect(page.locator(".learning-rail[data-kind='course']")).toContainText("Exercise 2 of 3");
  await expect(page.locator(".learning-step.is-current")).toHaveText("2");
  await page.locator(".learning-menu-btn").click();
  await expect(page.locator("#learning-syllabus")).toBeVisible();
  await page.keyboard.press("Escape");
});

test("an exercise that handles its own failure rejects its starter and wrong output, then accepts its solution", async ({ page }) => {
  await page.goto("/tour/failures/");
  await ready(page);
  const lesson = page.locator(".fp-lesson");
  for (const [name, message] of [
    ["starter", "Fix the compiler errors first."],
    ["broken", "The output does not match the task."],
    ["solution", "Correct. The signature and output match."],
  ] as const) {
    const source = readFileSync(new URL(`../exercises/effects/01/${name}.fl`, import.meta.url), "utf8");
    await replaceSource(page, source);
    await page.keyboard.press("ControlOrMeta+Enter");
    await expect(lesson).toContainText(message, { timeout: 30_000 });
  }
});

test("the Lisp interpreter course renders its syllabus, exercises, and live browser REPL", async ({ page }) => {
  await page.goto("/course/");
  await expect(page.locator(".course-catalog")).toContainText("Build a Lisp interpreter");
  await page.goto("/course/lisp/");
  await expect(page.locator(".course-progress")).toContainText("Exercises done: 0 of 9.", { timeout: 30_000 });
  await expect(page.locator(".lishp-repl")).toBeVisible({ timeout: 30_000 });
  const log = page.locator(".lishp-repl-log");
  const input = page.locator(".lishp-repl-textarea");

  // Incomplete expression reports an error, preserves the draft for editing, and never blocks presets.
  await input.fill("(map (fn (x) (+ x x)) (range 1 10)");
  await input.press("Enter");
  await expect(log).toContainText("Error: incomplete expression", { timeout: 30_000 });
  await expect(input).toHaveValue("(map (fn (x) (+ x x)) (range 1 10)");

  // Presets still run cleanly right after a syntax error.
  await page.locator(".lishp-repl-chip", { hasText: "(load \"demo.lsp\")" }).click();
  await expect(log).toContainText("25! = 15511210043330985984000000", { timeout: 30_000 });

  // Fixing the missing closing paren and pressing Enter evaluates and clears the textarea.
  await input.fill("(map (fn (x) (+ x x)) (range 1 10))");
  await input.press("Enter");
  await expect(log).toContainText("=> (2 4 6 8 10 12 14 16 18)", { timeout: 30_000 });
  await expect(input).toHaveValue("");

  // Clear empties the log and leaves the REPL ready for subsequent input.
  await page.locator(".lishp-repl-btn", { hasText: "Clear" }).click();
  await expect(log).toHaveText("");
  await page.locator(".lishp-repl-chip", { hasText: "Lists" }).click();
  await expect(log).toContainText("=> (9 16 25 36)", { timeout: 30_000 });

  await page.goto("/course/lisp/11-targets/");
  await expect(page.locator(".lishp-repl-files")).toContainText("demo.lsp", { timeout: 30_000 });
});
