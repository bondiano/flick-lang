import { readFileSync } from "node:fs";
import { expect, test, type Page } from "@playwright/test";
import { replaceSource } from "./helpers.ts";

/** A task starts with an error, so its status never names the version `ready` waits for. */
const loaded = async (page: Page): Promise<void> => {
  await expect(page.locator(".fp-status")).not.toHaveClass(/fp-status-loading/, { timeout: 60_000 });
  await expect(page.locator(".fp-cm .cm-content")).toBeVisible();
};
const lesson = (page: Page) => page.locator(".fp-lesson");
const button = (page: Page, name: string) => page.getByRole("button", { name, exact: true });
const done = (page: Page): Promise<string | null> => page.evaluate(() => localStorage.getItem("flick.lesson.signatures.01.done"));
const answer = (main: string): string =>
  `module Main exposing (main, length_of)\n\nimport Host\nimport Platform\n\nlength_of : String -> Int\nlet length_of text = String.length text\n\nmain : Unit ->{Host.Console} Unit\nlet main () =\n${main}`;
const right = "  Platform.stdout_line \"\\{show (length_of \"Flick\")}\"\n";
const endless = `  let mut i = 0\n  while i >= 0 do i = 0\n${right}`;

test("an error the starter does not have is named as another one", async ({ page }) => {
  await page.goto("/tour/signatures/");
  await loaded(page);
  await replaceSource(page, answer("  missing ()\n"));
  await button(page, "Check answer").click();
  await expect(lesson(page)).toContainText("This is not the error the task starts with.", { timeout: 30_000 });
  expect(await done(page)).toBeNull();
});

test("a second press, an edit and the deadline each end an endless check, and the next one passes", async ({ page }) => {
  await page.goto("/tour/signatures/");
  await loaded(page);
  await replaceSource(page, answer(endless));
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });

  await button(page, "Check answer").click();
  await button(page, "Stop checking").click();
  await expect(button(page, "Check answer")).toBeVisible();
  await expect(page.locator(".fp-feedback-msg")).toHaveCount(0);

  await button(page, "Check answer").click();
  await expect(button(page, "Stop checking")).toBeVisible();
  await page.locator(".cm-content").click();
  await page.keyboard.press("ControlOrMeta+End");
  await page.keyboard.type("// edited\n");
  await expect(button(page, "Check answer")).toBeVisible();
  await expect(page.locator(".fp-feedback-msg")).toHaveCount(0);

  await button(page, "Check answer").click();
  await expect(lesson(page)).toContainText("The check ran out of time.", { timeout: 40_000 });
  expect(await done(page)).toBeNull();

  await replaceSource(page, answer(right));
  await button(page, "Check answer").click();
  await expect(lesson(page)).toContainText("Correct. The signature and output match.", { timeout: 30_000 });
  expect(await done(page)).toBe("1");
});

test("an answer made for the shown inputs prints the output and fails the hidden tests", async ({ page }) => {
  await page.goto("/ru/tour/green/");
  await loaded(page);
  await replaceSource(page, readFileSync(new URL("../exercises/testing/01/overfit.fl", import.meta.url), "utf8"));
  await button(page, "Проверить").click();
  await expect(lesson(page)).toContainText("Вывод совпадает, но тесты не проходят.", { timeout: 40_000 });
  await expect(lesson(page)).not.toContainText("Урок пройден");
});
