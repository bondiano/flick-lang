// The Machine tab: the chart of the module in the editor, and the way between
// a rule of the source and the same rule of the picture.
import { readFileSync } from "node:fs";
import path from "node:path";

import { expect, test, type Page } from "@playwright/test";

import { scanAccessibility } from "./a11y.ts";
import { ready, replaceSource } from "./helpers.ts";

const chart = (page: Page) => page.locator("#fp-machines");
const rule = (page: Page, id: string) => chart(page).locator(`[id="fc-r-${id}"]`);
const state = (page: Page, name: string) => chart(page).locator(`[id="fc-s-${name}"]`);

const picked = (page: Page): Promise<string | undefined> =>
  chart(page).locator("svg .is-picked[id]").evaluateAll((all) => all.map((one) => one.id).join(" "));

/** What the editor marks as the place of the picked item. */
const pointed = (page: Page) => page.locator(".fp-cm .fp-pointed").evaluateAll((all) => all.map((one) => one.textContent).join(""));

const open = async (page: Page): Promise<void> => {
  await page.goto("/play/");
  await ready(page);
  await page.getByRole("button", { name: "Examples" }).click();
  await page.getByRole("button", { name: "An order state machine", exact: true }).click();
  await page.getByRole("button", { name: "Machine", exact: true }).click();
  await expect(state(page, "AwaitingPayment")).toBeVisible({ timeout: 60_000 });
};

const MACHINES = `module Main exposing (..)

import Machine exposing (plugin machine)

machine Lamp {
  initial Dark
  state Dark | Light
  event Press
  on Dark + Press -> Light
  on Light + Press -> Dark
  otherwise reject
}
`;

test("the chart and the source pick the same rule", async ({ page }) => {
  const readers: Array<string> = [];
  page.on("request", (request) => {
    if (request.url().includes("flick_machines")) readers.push(request.url());
  });
  await page.goto("/play/");
  await ready(page);
  expect(readers, "a page without a chart loads no reader").toEqual([]);
  await open(page);

  await rule(page, "Paid+Ship").click();
  await expect.poll(() => picked(page)).toBe("fc-r-Paid+Ship");
  await expect.poll(() => pointed(page)).toBe("on Paid + Ship tracking -> Shipped tracking emit SendParcel tracking");
  await expect(chart(page).locator(".fc-details")).toContainText("goes to Shipped, asks for SendParcel");

  await page.locator(".cm-line", { hasText: "on AwaitingPayment + Cancel" }).click();
  await expect.poll(() => picked(page)).toBe("fc-r-AwaitingPayment+Cancel");
});

test("the keyboard walks the chart, and the list says what the picture shows", async ({ page }) => {
  await open(page);
  await state(page, "AwaitingPayment").focus();
  await page.keyboard.press("ArrowDown");
  await expect.poll(() => picked(page)).not.toBe("fc-s-AwaitingPayment");
  const id = await picked(page);
  expect(await page.evaluate(() => document.activeElement?.id)).toBe(id);
  await page.keyboard.press("Escape");
  await expect.poll(() => picked(page)).toBe("");

  const list = chart(page).locator(".fc-outline");
  await expect(list).toContainText("event Pay: goes to Paid, asks for SendReceipt");
  await expect(list).toContainText("Shipped (terminal)");
  await list.getByRole("button", { name: "event Pay: goes to Paid, asks for SendReceipt" }).click();
  await expect.poll(() => picked(page)).toBe("fc-r-AwaitingPayment+Pay");

  const wrong = await scanAccessibility(page);
  expect(wrong).toEqual([]);
});

test("an edit redraws the chart, and an error keeps the last one", async ({ page }) => {
  await open(page);
  await replaceSource(page, MACHINES);
  await expect(state(page, "Light")).toBeVisible({ timeout: 30_000 });
  await expect(chart(page).locator(".fc-only")).toHaveText("Lamp");

  // letters of another language, and a sign of two units
  const guarded = 'on Bright + Press when "💡 свет" != "" -> Dark';
  await replaceSource(page, MACHINES.replaceAll("Light", "Bright").replace("on Bright + Press -> Dark", guarded));
  await expect(state(page, "Bright")).toBeVisible({ timeout: 30_000 });
  await expect(state(page, "Light")).toHaveCount(0);
  await rule(page, "Bright+Press").click();
  await expect.poll(() => pointed(page)).toBe(guarded);
  await expect(chart(page).locator(".fc-details")).toContainText('when "💡 свет" != ""');

  await replaceSource(page, MACHINES.replace("-> Light", "-> Nowhere"));
  await expect(chart(page).locator(".fc")).toHaveClass(/is-stale/, { timeout: 30_000 });
  await expect(chart(page).getByRole("status")).toContainText("The source has errors");
  await expect(state(page, "Bright")).toBeVisible();

  await replaceSource(page, "module Main exposing (main)\n\nmain : Int\nlet main = 1\n");
  await expect(chart(page).getByRole("status")).toContainText("no state machine", { timeout: 30_000 });
  await expect(chart(page).locator("svg")).toHaveCount(0);
});

test("a new line keeps the picked rule, and another program starts anew", async ({ page }) => {
  await open(page);
  await page.locator(".cm-line", { hasText: "on AwaitingPayment + Pay" }).click();
  await page.keyboard.press("End");
  await expect.poll(() => picked(page)).toBe("fc-r-AwaitingPayment+Pay");
  await page.keyboard.press("Enter");
  await expect(chart(page).locator(".fc")).toHaveClass(/is-stale/);
  await expect(chart(page).locator(".fc")).not.toHaveClass(/is-stale/, { timeout: 30_000 });
  expect(await picked(page)).toBe("fc-r-AwaitingPayment+Pay");

  await page.getByRole("button", { name: "Examples" }).click();
  await page.getByRole("button", { name: "Hello", exact: true }).click();
  await expect(page.getByRole("button", { name: "Machine", exact: true })).toHaveCount(0);
  await page.getByRole("button", { name: "Examples" }).click();
  await page.getByRole("button", { name: "An order state machine", exact: true }).click();
  await page.getByRole("button", { name: "Machine", exact: true }).click();
  await expect(state(page, "AwaitingPayment")).toBeVisible({ timeout: 30_000 });
  expect(await picked(page)).toBe("");
});

test("a drag by a finger or out of the view leaves no trace", async ({ page }) => {
  await open(page);
  const moved = await page.evaluate(() => {
    const root = document.getElementById("fp-machines")!;
    const stage = root.querySelector(".fc-chart")!;
    const box = stage.getBoundingClientRect();
    const tell = (target: Element, name: string, x: number, type: string, buttons: number) =>
      target.dispatchEvent(new PointerEvent(name, {
        bubbles: true, isPrimary: true, pointerId: 1, pointerType: type, button: 0, buttons,
        clientX: box.left + x, clientY: box.top + 40,
      }));
    const at = () => root.style.getPropertyValue("--fc-x");
    const start = at();
    // the button is let go where the page does not see it
    tell(stage, "pointerdown", 40, "mouse", 1);
    tell(stage, "pointermove", 90, "mouse", 0);
    const after = at();
    const near = [...root.querySelectorAll("button")].find((one) => one.textContent === "Neighbours")!;
    tell(stage, "pointerdown", 40, "touch", 1);
    tell(stage, "pointermove", 90, "touch", 1);
    tell(stage, "pointerup", 90, "touch", 0);
    tell(near, "pointerdown", 0, "touch", 1);
    near.click();
    return { stays: start === after };
  });
  expect(moved.stays).toBe(true);
  await expect(chart(page).getByRole("button", { name: "Neighbours" })).toHaveAttribute("aria-pressed", "true");
});

test("only the answer about the last text is drawn", async ({ page }) => {
  await open(page);
  for (const name of ["One", "Two", "Three", "Four", "Last"]) {
    await replaceSource(page, MACHINES.replaceAll("Light", name));
  }
  await expect(state(page, "Last")).toBeVisible({ timeout: 30_000 });
  await expect(chart(page).locator(".fc")).not.toHaveClass(/is-stale/);
  for (const name of ["One", "Two", "Three", "Four"]) await expect(state(page, name)).toHaveCount(0);
});

test("the chart keeps its place under another tab and fits a phone", async ({ page }) => {
  await open(page);
  await rule(page, "Paid+Cancel").click();
  await page.getByRole("button", { name: ".d.ts", exact: true }).click();
  await expect(chart(page)).toBeHidden();
  await page.getByRole("button", { name: "Machine", exact: true }).click();
  await expect.poll(() => picked(page)).toBe("fc-r-Paid+Cancel");

  await page.setViewportSize({ width: 390, height: 800 });
  await expect(state(page, "Paid")).toBeVisible();
  const wide = await page.evaluate(() => document.documentElement.scrollWidth - document.documentElement.clientWidth);
  expect(wide).toBeLessThanOrEqual(0);
  const button = await chart(page).getByRole("button", { name: "Fit the chart" }).boundingBox();
  expect(button?.height).toBeGreaterThanOrEqual(24);
});

test("the Russian page names the view in Russian", async ({ page }) => {
  await page.goto("/ru/play/?tab=machine");
  await expect(page.getByRole("button", { name: "Автомат", exact: true })).toBeVisible();
  await expect(chart(page).getByRole("status")).toContainText("нет автомата", { timeout: 60_000 });
});

/** The page of the VS Code panel, with the extension's side played by the test. */
const openPanel = async (page: Page): Promise<void> => {
  const built = (name: string): string => readFileSync(path.join(import.meta.dirname, "../../editors/vscode/dist", name), "utf8");
  await page.goto("about:blank");
  await page.setContent('<!doctype html><html lang="en"><div id="flick-statechart"></div></html>');
  await page.addStyleTag({ content: built("statechart.css") });
  await page.evaluate(() => {
    const scope = window as unknown as { sent: Array<unknown>; acquireVsCodeApi: unknown };
    scope.sent = [];
    scope.acquireVsCodeApi = () => ({ postMessage: (message: unknown) => scope.sent.push(message) });
  });
  await page.addScriptTag({ content: built("statechart.js") });
};

const sent = (page: Page): Promise<ReadonlyArray<{ about: string; source?: string; start?: { line: number; character: number }; end?: { line: number; character: number } }>> =>
  page.evaluate(() => (window as unknown as { sent: Array<never> }).sent);

test("the panel of VS Code shows the same rule at the same place", async ({ page, context }) => {
  // what the playground's reader answers, which the language server answers too
  await page.addInitScript(() => {
    const scope = window as unknown as { answers: Array<string> };
    scope.answers = [];
    const Base = window.Worker;
    window.Worker = class extends Base {
      constructor(...args: ConstructorParameters<typeof Base>) {
        super(...args);
        this.addEventListener("message", ({ data }: MessageEvent<{ result?: unknown }>) => {
          if (typeof data.result === "string" && data.result.startsWith("{")) scope.answers.push(data.result);
        });
      }
    };
  });
  await open(page);
  await rule(page, "Paid+Ship").click();
  await expect.poll(() => pointed(page)).not.toBe("");
  const text = await pointed(page);
  const reply = await page.evaluate(() => (window as unknown as { answers: Array<string> }).answers.at(-1));
  const source = readFileSync(path.join(import.meta.dirname, "../src/playground/examples/state-machine.fl"), "utf8");

  const panel = await context.newPage();
  await openPanel(panel);
  await expect.poll(async () => (await sent(panel)).map((one) => one.about)).toEqual(["ready"]);
  await panel.evaluate(([source, reply]) => {
    postMessage({ about: "text", file: "Order.fl", text: source });
    postMessage({ about: "answer", text: source, reply });
  }, [source, reply]);
  await panel.locator('[id="fc-r-Paid+Ship"]').click();
  await expect.poll(async () => (await sent(panel)).length).toBe(2);
  const { about, source: named, start, end } = (await sent(panel))[1]!;
  expect(about).toBe("reveal");
  expect(named).toBe(source);
  expect(start!.line).toBe(end!.line);
  expect(source.split("\n")[start!.line]!.slice(start!.character, end!.character)).toBe(text);

  await panel.evaluate((line) => postMessage({ about: "cursor", at: { line, character: 5 } }), source.split("\n").findIndex((one) => one.includes("on Paid + Cancel")));
  await expect(panel.locator('[id="fc-r-Paid+Cancel"]')).toHaveClass(/is-picked/);
  // an edit marks the picture as old until the next answer
  await panel.evaluate(() => postMessage({ about: "text", file: "Order.fl", text: "another" }));
  await expect(panel.locator(".fc")).toHaveClass(/is-stale/);
  await panel.close();
});

/** An answer about a machine of `groups` states with `each` inside, and two rules for every inner one. */
const large = (groups: number, each: number): { reply: string; states: number; rules: number } => {
  const inner = Array.from({ length: groups * each }, (_, i) => `G${Math.floor(i / each)}.S${i}`);
  const states = [
    ...Array.from({ length: groups }, (_, i) => ({ name: `G${i}`, initial: i === 0 })),
    ...inner.map((name, i) => ({ name, parent: name.split(".")[0], initial: i % each === 0 })),
  ];
  const rules = inner.flatMap((name, i) => [1, 7].map((far) => ({
    id: `${name}+E${far}`, state: name, channel: "event", input: `E${far}`, target: { enter: inner[(i + far) % inner.length] },
  })));
  const graph = { version: 1, name: "Large", states, events: [{ name: "E1" }, { name: "E7" }], rules };
  return { reply: JSON.stringify({ errors: false, elsewhere: false, machines: [{ module: "Main", name: "Large$machine", graph }] }), states: states.length, rules: rules.length };
};

test("a large chart is drawn and answers the reader", async ({ page }, info) => {
  await openPanel(page);
  const { reply, states, rules } = large(20, 10);
  const took = await page.evaluate(async (reply) => {
    const frame = () => new Promise((resolve) => requestAnimationFrame(resolve));
    const until = async (done: () => boolean): Promise<number> => {
      const start = performance.now();
      while (!done()) await frame();
      return Math.round(performance.now() - start);
    };
    const all = (selector: string) => document.querySelectorAll(selector);
    postMessage({ about: "text", file: "Large.fl", text: "" });
    postMessage({ about: "answer", text: "", reply });
    const drawn = await until(() => all("svg .fc-card").length > 0);
    all("svg .fc-label").item(300).dispatchEvent(new MouseEvent("click", { bubbles: true }));
    const picked = await until(() => all("svg .fc-label.is-picked").length === 1);
    const world = document.querySelector<HTMLElement>("#flick-statechart")!;
    const before = world.style.getPropertyValue("--fc-x");
    document.querySelector(".fc-chart")!.dispatchEvent(new WheelEvent("wheel", { deltaX: 40, bubbles: true, cancelable: true }));
    const moved = await until(() => world.style.getPropertyValue("--fc-x") !== before);
    return { drawn, picked, moved, cards: all("svg .fc-card").length };
  }, reply);
  info.annotations.push({ type: "large chart", description: `${states} states, ${rules} rules: drawn in ${took.drawn} ms, picked in ${took.picked} ms, moved in ${took.moved} ms` });
  console.log(info.annotations.at(-1)?.description);
  expect(took.cards).toBe(states);
  // far above what a computer of a developer needs: a layout that no longer ends is what this finds
  expect(took.drawn).toBeLessThan(10_000);
  expect(took.picked).toBeLessThan(5_000);
});
