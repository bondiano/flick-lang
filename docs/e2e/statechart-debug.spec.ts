// The debugger of the Machine tab: the program of the editor runs on the VM of
// the page and stops at the steps of its machine.
import { readFileSync } from "node:fs";
import path from "node:path";

import { expect, test, type Page } from "@playwright/test";

import { scanAccessibility } from "./a11y.ts";
import { ready, replaceSource } from "./helpers.ts";
import { active } from "./statechart-lead.ts";
import { openPanel, sent } from "./statechart-panel.ts";

const source = readFileSync(path.join(import.meta.dirname, "fixtures/uploader.fl"), "utf8");
const printed = "sent Logged 2\nsent Close\nsent Open\nsent Close\nsent Commit 3\nrefused: pending\n3 bytes\n";

const panel = (page: Page) => page.getByRole("region", { name: "Debugger" });
const step = (page: Page) => panel(page).locator(".fc-result");
const status = (page: Page) => panel(page).getByRole("status");
const taken = (page: Page) => panel(page).locator(".fc-history li");
const output = (page: Page) => panel(page).locator("pre");
const press = (page: Page, name: string) => panel(page).getByRole("button", { name, exact: true }).click();
const rule = (page: Page, id: string) => page.locator(`#fp-machines [id="fc-r-${id}"]`);

/** Opens the debugger on `text` as the program of the editor. */
const open = async (page: Page, text: string): Promise<void> => {
  await page.goto("/play/");
  await ready(page);
  // the example brings the package of the machines with it
  await page.getByRole("button", { name: "Examples" }).click();
  await page.getByRole("button", { name: "An order state machine", exact: true }).click();
  await page.getByRole("button", { name: "Machine", exact: true }).click();
  await replaceSource(page, text);
  await expect(page.locator('#fp-machines [id="fc-s-Active.Writing"]')).toBeVisible({ timeout: 60_000 });
  // the playground has a build profile of the same name
  await page.locator("#fp-machines").getByRole("button", { name: "Debug", exact: true }).click();
};

test("a program stops at each kind of step, and does what it does without a stop", async ({ page }) => {
  await open(page, source);
  await press(page, "Start the program");
  await expect(step(page)).toContainText("Before a step", { timeout: 60_000 });
  await expect(step(page)).toContainText("Append { count = 2 }");
  await expect(step(page)).toContainText("It is not decided yet.");
  expect(await active(page)).toBe("Active Active.Writing");
  await expect(taken(page)).toHaveCount(0);

  // the state around answers, and the event that it raises is a step of its own
  await rule(page, "Active+Report").click();
  await press(page, "picked rule");
  await expect(step(page)).toContainText("After a step");
  await expect(step(page)).toContainText("raised: Log");
  await expect(rule(page, "Active+Report")).toHaveAttribute("aria-current", "true");
  await panel(page).getByRole("button", { name: "Next stop" }).press("Enter");
  await expect(step(page)).toContainText("Before a step");
  await expect(step(page)).toContainText("internal event Log");
  await expect(panel(page).getByRole("button", { name: "Next stop" })).toBeFocused();
  await press(page, "Next stop");
  await expect(step(page)).toContainText("commands: Logged 2");
  await expect(rule(page, "Active+Log")).toHaveAttribute("aria-current", "true");
  await expect(output(page), "a command is sent after its decision").toHaveCount(0);

  await press(page, "Next input");
  await expect(step(page)).toContainText("Restart");
  await expect(output(page)).toHaveText("sent Logged 2\n");
  await press(page, "Next stop");
  await expect(step(page)).toContainText("commands: Close, Open");
  await expect(rule(page, "Active.Writing+Restart")).toHaveAttribute("aria-current", "true");
  expect(await scanAccessibility(page)).toEqual([]);

  await press(page, "refusal");
  await expect(step(page)).toContainText("refused: Denied Pending");
  await expect(rule(page, "Active.Publishing+Cancel")).toHaveAttribute("aria-current", "true");
  expect(await active(page)).toBe("Active Active.Publishing");
  await expect(taken(page)).toHaveCount(7);
  await press(page, "Next stop");
  await press(page, "Next stop");
  await expect(step(page)).toContainText("accepted: Published");
  await press(page, "Next stop");
  await expect(status(page)).toHaveText("The program has ended.");
  const decided = await taken(page).allTextContents();
  expect(decided.map((one) => /^(\d+)\. (.*?):/.exec(one)?.slice(1).join(" "))).toEqual([
    "8 CommitConfirmed", "7 Cancel", "6 Publish", "5 Append { count = 3 }", "4 Restart", "3 Log", "2 Report", "1 Append { count = 2 }",
  ]);
  await expect(output(page)).toHaveText(printed);

  // the same program without a stop after the first
  await press(page, "Start again");
  await expect(step(page)).toContainText("Before a step", { timeout: 60_000 });
  await press(page, "end");
  await expect(status(page)).toHaveText("The program has ended.");
  await expect(output(page)).toHaveText(printed);
});

test("an edit leaves the program that runs as it is, and a program may be ended at a stop", async ({ page }) => {
  await open(page, source);
  await press(page, "Start the program");
  await expect(step(page)).toContainText("Before a step", { timeout: 60_000 });
  await rule(page, "Active+Report").click();
  await expect(panel(page).getByRole("button", { name: "picked rule" })).toBeEnabled();
  await replaceSource(page, source.replace("count = 2 }", "count = 7 }").replace("reject Pending", "stay"));
  await expect(panel(page)).toContainText("built from another text of this file");
  await expect(panel(page).getByRole("button", { name: "picked rule" })).toBeDisabled();
  await press(page, "refusal");
  await expect(step(page)).toContainText("refused: Denied Pending");
  await expect(page.locator('#fp-machines [id^="fc-r-"][aria-current="true"]')).toHaveCount(0);
  await press(page, "End the program");
  await expect(status(page)).toHaveText("The program has ended.");
  await expect(output(page)).toHaveText(printed.split("\n").slice(0, 5).join("\n") + "\n");

  // another run is of the text as it is now
  await press(page, "Start again");
  await expect(step(page)).toContainText("Append { count = 7 }", { timeout: 60_000 });
  await press(page, "refusal");
  await expect(status(page)).toHaveText("The program has ended.");
  await expect(output(page)).toHaveText(printed.replace("Logged 2", "Logged 7").replace("refused: pending\n", ""));
});

test("a program that fails says why, and one that does not check cannot be started", async ({ page }) => {
  await open(page, source.replace("let state = take state Cancel", 'let state = if (observe state).bytes == 3 then todo "no room" else state'));
  await press(page, "Start the program");
  await expect(step(page)).toContainText("Before a step", { timeout: 60_000 });
  await press(page, "end");
  await expect(status(page)).toHaveText("The program has ended: Main:76: no room");
  await replaceSource(page, source.replace("(Append { count = 3 })", '(Append { count = "3" })'));
  await expect(panel(page).getByRole("button", { name: "Start again" })).toBeDisabled({ timeout: 60_000 });
});

test("a program of another name shows both of its streams", async ({ page }) => {
  const named = source.replace("module Main", "module Desk").replace("let main () =\n", 'let main () =\n  Platform.stderr_line "opening"\n');
  await open(page, named);
  await press(page, "Start the program");
  await expect(step(page)).toContainText("Before a step", { timeout: 60_000 });
  await expect(output(page)).toHaveText("opening\n");
  await press(page, "end");
  await expect(status(page)).toHaveText("The program has ended.");
  await expect(output(page)).toHaveText(`opening\n${printed}`);
});

test("the panel of VS Code controls a program through the extension", async ({ page }) => {
  await openPanel(page);
  const graph = {
    version: 1, name: "Lamp", states: [{ name: "Dark", initial: true }, { name: "Light" }], events: [{ name: "Press" }],
    rules: [{ id: "Dark+Press", state: "Dark", channel: "event", input: "Press", target: { enter: "Light" } }],
  };
  const tell = (message: unknown): Promise<void> => page.evaluate((message) => postMessage(message), message);
  await tell({ about: "text", file: "Lamp.fl", text: "lamp" });
  await tell({ about: "answer", text: "lamp", reply: JSON.stringify({ errors: false, elsewhere: false, machines: [{ module: "Lamp", name: "State$machine", graph }] }) });
  await page.getByRole("button", { name: "Debug", exact: true }).click();
  const asked = async (count: number) => {
    const all = async () => (await sent(page)).filter((one) => one.about === "drive");
    await expect.poll(async () => (await all()).length).toBe(count);
    return (await all()).at(-1);
  };
  await panel(page).getByLabel("Address").fill("unix:///run/lamp.sock");
  await press(page, "Connect");
  const about = { module: "Lamp", source: "lamp", address: "unix:///run/lamp.sock", key: "" };
  expect(await asked(1)).toEqual({ about: "drive", number: 1, asked: { what: "start", ...about } });
  await expect(status(page)).toHaveText("The program runs…");
  await press(page, "Pause");
  expect(await asked(2)).toEqual({ about: "drive", number: 1, asked: { what: "pause", ...about } });
  await tell({ about: "halted", number: 1, reply: JSON.stringify({ at: "stopped", why: "paused at Main.main:3", same: true }) });
  await expect(status(page)).toHaveText("The program is paused: paused at Main.main:3");

  const state = { phase: "Dark", path: "Dark" };
  await press(page, "Next stop");
  expect(await asked(3)).toMatchObject({ number: 2, asked: { what: "go" } });
  // an answer to the question before is nothing to the view
  await tell({ about: "lost", number: 1, why: "late" });
  await tell({ about: "halted", number: 2, reply: JSON.stringify({ at: "stopped", step: { kind: "event", input: "Press", state }, same: false }) });
  await expect(step(page)).toContainText("Before a step");
  await expect(panel(page)).toContainText("built from another text of this file");
  await expect(page.locator('[id="fc-s-Dark"]')).toHaveAttribute("aria-current", "true");
  await press(page, "Let it run on");
  expect(await asked(4)).toMatchObject({ asked: { what: "leave" } });
  await expect(status(page)).toHaveText("Nothing controls the program.");
  await press(page, "Connect");
  const again = await asked(5);
  await tell({ about: "lost", number: again?.number, why: "attach session already active" });
  await expect(status(page)).toHaveText("Nothing controls the program: attach session already active");
  // VS Code owns the page around the panel
  const ofThePage = ["document-title", "landmark-one-main", "page-has-heading-one"];
  expect((await scanAccessibility(page)).filter((one) => !ofThePage.includes(one.rule))).toEqual([]);
});
