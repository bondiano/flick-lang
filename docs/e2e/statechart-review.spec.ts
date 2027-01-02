// A file opened in the simulator: what a search found or a program recorded is
// gone through on the chart, and the program that did it is not needed.
import { readFileSync } from "node:fs";
import path from "node:path";

import { expect, test, type Page } from "@playwright/test";

import { scanAccessibility } from "./a11y.ts";
import { replaceSource } from "./helpers.ts";
import { active, button, lead, next, panel, result, steps } from "./statechart-lead.ts";
import { program } from "./statechart-panel.ts";

const made = (name: string): string => readFileSync(path.join(import.meta.dirname, "fixtures/machine-review", name), "utf8");
const said = (page: Page) => panel(page).getByRole("region", { name: "File", exact: true });
const recorded = (page: Page) => panel(page).locator(".fc-recorded");
const row = (page: Page, label: string) => recorded(page).getByRole("row").filter({ has: page.getByRole("rowheader", { name: label, exact: true }) });

const open = async (page: Page, name: string, text: string): Promise<void> => {
  const chooser = page.waitForEvent("filechooser");
  await button(page, "Open a result or a trace…").click();
  await (await chooser).setFiles({ name, mimeType: "application/json", buffer: Buffer.from(text) });
};

test("a recorded run opens at the step where the program did something else", async ({ page }) => {
  await lead(page, program("upload"), "Writing");
  const outside: Array<string> = [];
  page.on("request", (request) => outside.push(request.url()));
  await open(page, "upload.trace", made("upload.trace"));

  await expect(said(page)).toContainText("The program did something else than the machine.");
  await expect(said(page)).toContainText("About Upload of Main.");
  await expect(said(page)).toContainText("The file was held against this machine again, up to the first difference.");
  await expect(said(page)).toContainText("Line 10, an outcome. In the file: CommitRejected taken as the outcome of attempt commit-1. The machine: it is late");
  await expect(said(page)).toContainText("No recorded outcome settles commit-2.");
  await expect(said(page)).toContainText("The adapter wrote what the program did, in that order, and marked what it left out.");

  // the seventh turn: the program goes back, and the machine never gets it
  await expect(result(page)).toContainText("7. CommitRejected");
  await expect(result(page)).toContainText("It never reached the machine");
  expect(await active(page)).toBe("Publishing");
  await expect(recorded(page)).toContainText("Recorded by the program, line 10");
  await expect(row(page, "state")).toHaveText("stateSealedPublishing");
  await expect(row(page, "answer")).toHaveText("answeracceptedlate");
  await expect(row(page, "attempt")).toHaveText("attemptcommit-1—");
  await expect(steps(page).nth(7)).toContainText("≠");
  await expect(steps(page).nth(6)).not.toContainText("≠");

  // back to a step where both do the same, with the names of the tries
  await button(page, "Back").click();
  await expect(row(page, "command 2")).toHaveText("command 2Commit 2 (sent as commit-2)Commit 2");
  await expect(recorded(page).locator(".is-changed")).toHaveCount(0);
  await button(page, "To the first difference").click();
  await expect(result(page)).toContainText("7. CommitRejected");
  await expect(button(page, "To the first difference"), "the keyboard goes on from here").toBeFocused();
  await button(page, "To the end").click();
  await expect(button(page, "To the end")).toBeDisabled();
  await expect(button(page, "To the end")).toBeFocused();
  await button(page, "To the first difference").click();
  expect(await scanAccessibility(page)).toEqual([]);

  // a run by hand goes on from here and leaves the file as it was
  await next(page).getByRole("combobox").first().selectOption("Cancel");
  await next(page).getByRole("button", { name: "Send in a new run" }).click();
  await expect(said(page)).toHaveCount(0);
  await expect(result(page)).toContainText("8. Cancel");
  await button(page, "Run 2: Publishing").click();
  await expect(said(page)).toContainText("The program did something else than the machine.");
  expect(outside, "a file is read on this page alone").toEqual([]);
});

test("a file is not taken for one about another machine", async ({ page }) => {
  await lead(page, program("upload"), "Writing");
  // the end of the file is lost, with the turn that differs
  await open(page, "cut.trace", made("upload.trace").split("\n").slice(0, 7).join("\n"));
  await expect(said(page)).toContainText("Until line 7, where the check ends, the record agrees with the machine, but that is not all of the run: the file has no end, so the run may have gone on");
  await expect(button(page, "To the first difference")).toHaveCount(0);
  await open(page, "upload.trace", made("upload.trace"));
  await expect(said(page)).toContainText("The program did something else than the machine.");
  // the same inputs beside what an edit has made of the machine
  await replaceSource(page, program("upload").replace("<= 4 - bytes", "<= 99 - bytes"));
  await expect(said(page)).toContainText("the machine is another one now", { timeout: 30_000 });
  await expect(said(page)).toContainText("The recorded run of a program.");
  await expect(said(page)).not.toContainText("The whole file was held");
  await button(page, "To the first difference").click();
  await expect(result(page)).toContainText("2. Append { count = 9 }");
  await expect(row(page, "answer")).toHaveText("answerrefused: GuardFailedaccepted");

  const before = await steps(page).count();
  const wrong: ReadonlyArray<readonly [string, string]> = [
    ["{}", "neither what flick spec found nor the start of a recorded run"],
    [made("upload.trace").replace('"version":1', '"version":2'), "version"],
    [made("found.json").slice(0, 900), "EOF"],
  ];
  for (const [text, why] of wrong) {
    await open(page, "damaged", text);
    await expect(panel(page).getByRole("status").filter({ hasText: "There is no run" })).toContainText(why);
    await expect(steps(page), "what was open stays").toHaveCount(before);
  }
});

test("what a search found is led through, with its bounds and assumptions", async ({ page }) => {
  await lead(page, program("upload"), "Writing");
  await open(page, "found.json", made("found.json"));
  const which = said(page).getByRole("combobox", { name: "Result" });
  // the file opens at the condition that is broken
  await expect(which).toHaveValue("1");
  await which.selectOption("0");
  await expect(said(page)).toContainText("Nothing against it was found in a part of the runs: 26 states");
  await expect(said(page)).toContainText("Only these values: Append.count: 1, 2.");
  // the page has the machine without the spec
  await expect(said(page)).toContainText("It cannot be checked with this program: no spec Bounds in Rules");
  await which.focus();
  await which.selectOption("1");
  await expect(said(page)).toContainText("It does not hold after these steps.");
  await expect(said(page)).toContainText("Any outcome of any command may come in any state, once or more often.");
  await expect(result(page)).toContainText("Accepted: Uncertain.");
  await expect(recorded(page)).toContainText("Found by the search");
  expect(await active(page)).toBe("Uncertain");
  await button(page, "To the start").click();
  await expect(row(page, "bytes")).toHaveText("bytes00");
  await panel(page).getByText("Scenario for a spec").click();
  await expect(panel(page).locator("pre")).toContainText("send Publish");
});

test("a long record is listed in parts", async ({ page }) => {
  await lead(page, program("upload"), "Writing");
  const [start = "", first = ""] = made("upload.trace").split("\n");
  const report = JSON.parse(first.replace("Append { count = 2 }", "Report")) as { _0: { turn: number; decided: { _0: { view: { _0: string }; commands: Array<unknown> } } } };
  report._0.decided._0.view._0 = "{ bytes = 0, phase = Writing }";
  report._0.decided._0.commands = [{ _tag: "Shown", _0: "Progress 0" }];
  const turns = Array.from({ length: 5_000 }, (_, i) => JSON.stringify({ ...report, _0: { ...report._0, turn: i + 1 } }));
  const end = JSON.stringify({ _tag: "End", _0: { turns: turns.length, lines: turns.length } });
  const began = Date.now();
  await open(page, "long.trace", [start, ...turns, end, ""].join("\n"));
  await expect(said(page)).toContainText("In this run the program did what the machine does.", { timeout: 60_000 });
  const read = Date.now() - began;
  await expect(recorded(page)).toContainText("line 5001");
  await expect(steps(page)).toHaveCount(1);
  const back = Date.now();
  await panel(page).getByRole("button", { name: "5000 inputs before" }).click();
  await expect(steps(page)).toHaveCount(100);
  await expect(steps(page).last().getByRole("button"), "the button is there no more").toBeFocused();
  const moved = Date.now() - back;
  console.log(`5000 turns are read in ${read} ms, and a step in them takes ${moved} ms`);
  expect(read).toBeLessThan(15_000);
  expect(moved).toBeLessThan(2_000);
});
