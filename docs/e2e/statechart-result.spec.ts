// What a failed check of `flick spec` looks like in the panel of VS Code. The
// answers are those of the real language server, as
// `editors/vscode/scripts/result-integration.test.mjs` has written them down.
import { readFileSync } from "node:fs";
import path from "node:path";

import { expect, test, type Page } from "@playwright/test";

import { scanAccessibility } from "./a11y.ts";
import { button, panel, result, steps } from "./statechart-lead.ts";
import { openPanel, sent } from "./statechart-panel.ts";

interface Kept {
  readonly text: unknown;
  readonly answer: unknown;
  readonly opened: { readonly text: string };
  readonly replies: ReadonlyArray<{ readonly at?: number; readonly system?: string; readonly reply: string }>;
}

const kept = JSON.parse(readFileSync(path.join(import.meta.dirname, "fixtures/machine-result.json"), "utf8")) as Kept;
const said = (page: Page) => panel(page).getByRole("region", { name: "File", exact: true });
const which = (page: Page, name: string) => said(page).getByRole("combobox", { name });
const tell = (page: Page, message: unknown): Promise<void> => page.evaluate((message) => postMessage(message), message);

/** Answers the next question of the page, and returns how many there were. */
const reply = async (page: Page, count: number): Promise<number> => {
  const asked = async () => (await sent(page)).filter((one) => one.about === "simulate");
  await expect.poll(async () => (await asked()).length).toBeGreaterThan(count);
  const last = (await asked()).at(-1)!;
  const { file, system } = JSON.parse(last.run!) as { file: { text: string; at?: number }; system?: { name: string } };
  expect(file.text).toBe(kept.opened.text);
  const found = kept.replies.find((one) => one.at === file.at && one.system === system?.name);
  expect(found, `an answer for ${file.at} on ${system?.name}`).toBeDefined();
  await tell(page, { about: "ran", number: last.number, reply: found!.reply });
  return last.number!;
};

test("a failed check is led through on the chart, beside the client that is right", async ({ page }) => {
  const outside: Array<string> = [];
  page.on("request", (request) => outside.push(request.url()));
  await openPanel(page);
  for (const message of [kept.text, kept.answer, kept.opened]) await tell(page, message);

  // the file opens the simulator itself, at the first condition that is broken
  let count = await reply(page, 0);
  await expect(which(page, "Result").locator("option:checked")).toHaveText("SilentStore: resolution");
  await expect(said(page)).toContainText("The condition: src/Shop/Rules.fl, line 40.");
  await expect(said(page)).toContainText("After the last step nothing more happens. This wait is no step.");
  await expect(said(page)).toContainText("Deliver cannot happen after step 2.");

  await which(page, "Result").selectOption({ label: "FaultyClient: one outstanding commit" });
  count = await reply(page, count);
  await expect(said(page)).toContainText("It does not hold after these steps.");
  await expect(steps(page)).toHaveCount(6);
  await expect(result(page)).toContainText("Accepted: Publishing.");

  // the same inputs for the client that looks at the attempt
  await which(page, "Runs on").selectOption("volatile");
  count = await reply(page, count);
  await expect(said(page)).toContainText("This is said of faulty. Below is what volatile does with the same inputs.");
  await expect(said(page)).toContainText("The machine first does something else at step 4.");
  await button(page, "To the first difference").focus();
  await page.keyboard.press("Enter");
  await expect(result(page)).toContainText("Accepted: Publishing.");
  await expect(panel(page).locator(".fc-recorded")).toContainText("Stale 1");
  // the page around the panel is that of VS Code
  const wrong = (await scanAccessibility(page)).filter(({ target }) => target !== "document" && target !== "main");
  expect(wrong).toEqual([]);

  // two ways to wait for ever: nobody brings the answer, and a letter that could go never does
  await which(page, "Result").selectOption({ label: "StarvedClient: resolution" });
  count = await reply(page, count);
  await expect(said(page)).toContainText("After the last step nothing more happens. This wait is no step.");
  await which(page, "Result").selectOption({ label: "Gate: the letter goes" });
  await reply(page, count);
  await expect(said(page)).toContainText("Steps 1 to 2 are repeated for ever.");
  await expect(steps(page)).toHaveCount(3);

  // only the chart, the result and questions about it: no program is controlled, and nothing is loaded
  expect(new Set((await sent(page)).map((one) => one.about))).toEqual(new Set(["ready", "simulate"]));
  expect(outside).toEqual([]);
});

test("an edit lets go of a result while its answer is on the way", async ({ page }) => {
  await openPanel(page);
  for (const message of [kept.text, kept.answer, kept.opened]) await tell(page, message);
  await reply(page, 0);
  // an edit while the next answer is on its way: that answer is of the older text
  await which(page, "Result").selectOption({ label: "FaultyClient: one outstanding commit" });
  await expect.poll(async () => (await sent(page)).filter((one) => one.about === "simulate").length).toBe(2);
  await tell(page, { ...(kept.text as object), text: "module Shop.Upload exposing (..)\n" });
  await tell(page, { about: "answer", text: "module Shop.Upload exposing (..)\n", reply: JSON.stringify({ errors: false, elsewhere: false, machines: [] }) });
  await expect(which(page, "Result")).toHaveCount(0);
});
