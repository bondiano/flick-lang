// The steps of a project course in a browser, on the fixture `exercises/till`: no page of the site has it, so its
// data takes the place of an exercise's on that exercise's page.
import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { expect, test, type Page } from "@playwright/test";
import { JSDOM } from "jsdom";
import { loadExercise, projectStates } from "../exercises/load.ts";
import type { Files } from "../exercises/steps.ts";
import { replaceSource } from "./helpers.ts";

const steps = projectStates("till");
const outcomes: Readonly<Record<string, string>> = {
  todo: "Replace the todo with your answer.",
  "fix-errors": "Fix the compiler errors first.",
  missing: "the tests do not find what the task asks for.",
};

const open = async (page: Page, id: string): Promise<void> => {
  const { starter, ...lesson } = loadExercise(id);
  await page.unrouteAll();
  await page.route("**/course/values-01/", async (route) => {
    const response = await route.fetch();
    const dom = new JSDOM(await response.text());
    const { document } = dom.window;
    const root = document.getElementById("flick-playground")!;
    root.dataset.lesson = id;
    delete root.dataset.flickSsr;
    root.replaceChildren();
    document.getElementById("flick-playground-examples")!.textContent = JSON.stringify([{ id: "lesson", name: "", name_ru: "", group: "", group_ru: "", source: starter, packages: ["std"] }]);
    document.getElementById("flick-lesson")!.textContent = JSON.stringify(lesson).replaceAll("<", "\\u003c");
    await route.fulfill({ response, body: dom.serialize() });
  });
  await page.goto("/course/values-01/");
  await expect(page.locator(".fp-status")).not.toHaveClass(/fp-status-loading/, { timeout: 60_000 });
  await expect(page.locator(".fp-cm .cm-content")).toBeVisible();
};
const lesson = (page: Page) => page.locator(".fp-lesson");
const button = (page: Page, name: string) => page.getByRole("button", { name, exact: true });
const done = (page: Page, id: string): Promise<string | null> => page.evaluate((key) => localStorage.getItem(key), `flick.lesson.${id.replace("/", ".")}.done`);
const write = async (page: Page, files: Files, edit: ReadonlyArray<string>): Promise<void> => {
  for (const file of edit) {
    await button(page, file).click();
    await expect(button(page, file)).toHaveAttribute("aria-pressed", "true");
    await replaceSource(page, files[file] ?? "");
  }
};
const check = async (page: Page, says: string): Promise<void> => {
  await button(page, "Check answer").click();
  await expect(lesson(page)).toContainText(says, { timeout: 30_000 });
};

for (const { id, local, starter, state } of steps.filter((step) => !step.local)) {
  test(`${id}: the browser answers as CI does`, async ({ page }) => {
    expect(local).toBe(false);
    await open(page, id);
    await check(page, outcomes[starter] ?? starter);
    await write(page, state.broken, state.edit);
    await check(page, "The code compiles, but not every test passes.");
    await expect(page.locator(".fp-case-message").first()).toContainText("expected");
    expect(await done(page, id)).toBeNull();
    await write(page, state.solution, state.edit);
    await expect(page.locator(".fp-lesson-cases")).toHaveCount(0);
    await check(page, "Correct. Every test passes.");
    await expect(page.locator(".fp-lesson-cases .fp-test-fail")).toHaveCount(0);
    expect(await done(page, id)).toBe("1");
  });
}

test("the learner's passing code starts the next step, and the reference replaces it on request", async ({ page }) => {
  const [first, second] = steps;
  await open(page, first!.id);
  await write(page, { "src/Price.fl": `${first!.state.solution["src/Price.fl"]}// mine\n` }, ["src/Price.fl"]);
  await check(page, "Correct. Every test passes.");

  await open(page, second!.id);
  await expect(page.locator(".cm-content")).toContainText("// mine");
  // a file the step gives is only read
  await button(page, "src/Receipt.fl").click();
  await expect(page.locator(".fp-source .fp-pane-note")).toHaveText("Read only");
  const receipt = await page.locator(".cm-content").innerText();
  await page.locator(".cm-content").click();
  await page.keyboard.type("lost");
  expect(await page.locator(".cm-content").innerText()).toBe(receipt);

  await button(page, "src/Price.fl").click();
  await button(page, "Start from the reference").click();
  await expect(page.locator(".cm-content")).toContainText("total prices");
  await expect(page.locator(".cm-content")).not.toContainText("// mine");
  await button(page, "Show solution").click();
  await expect(page.locator(".cm-content")).toContainText("discounted");
  await page.reload();
  await expect(page.locator(".cm-content")).toContainText("discounted", { timeout: 60_000 });
  expect(await done(page, second!.id)).toBeNull();

  // a run starts at Main.fl, whichever file is open
  await button(page, "src/Receipt.fl").click();
  await page.locator("#fp-run").click();
  await expect(page.locator(".fp-result")).toContainText("Total: 370", { timeout: 30_000 });
});

test("a local step gives the project, and says that the browser did not check it", async ({ page }) => {
  const step = steps.find((one) => one.local)!;
  await open(page, step.id);
  await expect(lesson(page)).toContainText("The browser does not check this step.");
  await expect(button(page, "Check answer")).toHaveCount(0);
  const [download] = await Promise.all([page.waitForEvent("download"), button(page, "Download the project").click()]);
  expect(download.suggestedFilename()).toBe("till-04.tar.gz");
  const archive = gunzipSync(readFileSync(await download.path())).toString("utf8");
  for (const file of ["flick.toml", "prices.txt", "src/Main.fl", "test/Suite.fl"]) expect(archive).toContain(`till-04/${file}\0`);
  expect(await done(page, step.id)).toBeNull();
  await button(page, "Mark as done").click();
  await expect(page.locator(".fp-done-badge")).toBeVisible();
  expect(await done(page, step.id)).toBe("1");
});
