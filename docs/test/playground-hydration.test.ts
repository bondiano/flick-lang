import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { rmSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { setImmediate } from "node:timers/promises";
import { fileURLToPath, pathToFileURL } from "node:url";

import { hotDispose, run } from "@flick-lang/runtime/rt/runner/browser";
import { JSDOM } from "jsdom";

import { loadExercise, parseExerciseMetadata } from "../exercises/load.ts";
import { lessonConfiguration } from "../src/playground/lesson-config.ts";

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.join(here, "../..");
const flick = process.env.FLICK_BIN ?? path.join(process.env.CARGO_TARGET_DIR ?? path.join(repo, "target"), "debug/flick");

const examples = [
  { id: "hello", group: "Basics", group_ru: "Основы", name: "Hello", name_ru: "Привет", source: "module Main exposing (main)\n", packages: ["std"] },
  { id: "other", group: "Types", group_ru: "Типы", name: "Other", name_ru: "Другое", source: "module Other exposing (x)\n", packages: ["std"] },
];
interface Playground {
  initial_view: (config: { locale: string; examples: typeof examples }) => string;
  main: (unit: undefined) => unknown;
}
let compiled: Promise<Playground> | undefined;
const compile = (): Promise<Playground> => compiled ??= (async () => {
  const out = path.join(repo, "target/tmp/playground-hydration");
  rmSync(out, { recursive: true, force: true });
  execFileSync(flick, ["build", path.join(here, "../src/playground/Playground.fl"), "--project", path.join(here, "../src/playground"), "--out-dir", out, "--runtime", "rt", "--color", "never"]);
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- the compiled module exports what `Playground.fl` exposes
  return (await import(pathToFileURL(path.join(out, "Playground.js")).href)) as Playground;
})();

test("the playground hydrates the markup its page renders on the server", async () => {
  const playground = await compile();
  // as `Playground.astro` renders it
  const markup = playground.initial_view({ locale: "en", examples, ...lessonConfiguration(undefined) });
  const dom = new JSDOM(
    `<!doctype html><html><body><div id="flick-playground" data-locale="en" data-flick-ssr>${markup}</div>` +
      `<script type="application/json" id="flick-playground-examples">${JSON.stringify(examples)}</script></body></html>`,
  );
  Object.assign(globalThis, { window: dom.window, document: dom.window.document });
  const serverEditor = dom.window.document.querySelector("#flick-playground textarea");
  assert.ok(serverEditor);
  const complaints: Array<string> = [];
  const error = console.error;
  console.error = (...args: Array<unknown>) => complaints.push(args.map(String).join(" "));
  const running = run(playground.main);
  try {
    await new Promise((resolve) => setTimeout(resolve, 100));
    assert.deepEqual(
      complaints.filter((c) => /hydrat|did not match|didn't match|markup mismatch/i.test(c)),
      [],
    );
    assert.equal(dom.window.document.querySelector("#flick-playground textarea"), serverEditor, "adopts the server editor");
  } finally {
    // stops the program, which unmounts its roots
    hotDispose();
    await running;
    console.error = error;
  }
});

test("an exercise's goal renders from its check, and a page without an exercise has none", async () => {
  const playground = await compile();
  const goal = (config: Record<string, unknown>): Element | null => {
    const markup = playground.initial_view({ locale: "en", examples, ...config });
    return new JSDOM(markup).window.document.querySelector(".fp-goal");
  };
  const lesson = { lesson: true, solution: "", done: false, autorun: false };
  const exercise = lessonConfiguration(parseExerciseMetadata([
    'export = "total"', 'argument_types = ["string", "number"]', 'return_type = "number"', "runs = true", 'output = ""',
    'title = "Total"', 'title_ru = "Сумма"', 'task = "Sum."', 'task_ru = "Сложите."', 'hint = "Add."', 'hint_ru = "Сложите."',
  ].join("\n"), "test/01"));
  const rows = (element: Element | null): Array<string | null> => [...element?.querySelectorAll(".fp-goal-row") ?? []].map((row) => row.textContent);
  assert.deepEqual(rows(goal({ ...lesson, ...exercise })), ["Export (.d.ts)total: (string) => (number) => Effect<number, never, never>", "Expected outputnothing"]);
  assert.deepEqual(rows(goal({ ...lesson, ...exercise, locale: "ru" })), ["Экспорт (.d.ts)total: (string) => (number) => Effect<number, never, never>", "Ожидаемый выводничего"]);
  // a page whose playground holds no exercise has empty metadata
  assert.equal(goal({ ...lesson, ...lessonConfiguration(undefined) }), null);
});

test("a step of a project shows its files, and a local one says that the browser does not check it", async () => {
  const playground = await compile();
  const render = (id: string, locale: string): Document => {
    const config = { locale, examples, lesson: true, solution: "", done: false, autorun: false, ...lessonConfiguration(loadExercise(id)) };
    return new JSDOM(playground.initial_view(config)).window.document;
  };
  const step = render("till/02", "en");
  assert.deepEqual([...step.querySelectorAll(".fp-source .fp-choice")].map((tab) => [tab.textContent, tab.getAttribute("aria-pressed")]), [
    ["src/Price.fl", "true"], ["src/Main.fl", "false"], ["src/Receipt.fl", "false"],
  ]);
  assert.match(step.querySelector(".fp-lesson-actions")?.textContent ?? "", /Check answer.*Start from the reference/);
  const local = render("till/04", "ru");
  assert.match(local.querySelector(".fp-lesson")?.textContent ?? "", /Браузер не проверяет этот шаг/);
  assert.match(local.querySelector(".fp-lesson-actions")?.textContent ?? "", /Отметить пройденным/);
  assert.equal(local.querySelector("#fp-check"), null);
});

test("site controls adopt SSR nodes, update the theme and detach on close", async () => {
  const out = path.join(repo, "target/tmp/controls-hydration");
  rmSync(out, { recursive: true, force: true });
  const widgets = path.join(here, "../src/widgets");
  execFileSync(flick, ["build", path.join(widgets, "Controls.fl"), "--project", widgets, "--out-dir", out, "--runtime", "rt", "--color", "never"]);
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- compiled exports of Controls.fl
  const controls = (await import(pathToFileURL(path.join(out, "Controls.js")).href)) as {
    shell: (ru: boolean) => string;
    main: (unit: undefined) => unknown;
  };
  const dom = new JSDOM(`<div id="flick-site-controls" data-flick-ssr>${controls.shell(false)}</div>`);
  const { document } = dom.window;
  Object.assign(globalThis, { window: dom.window, document });
  const button = document.querySelector<HTMLButtonElement>('button[aria-label="Toggle color theme"]');
  assert.ok(button);
  const running = run(controls.main);
  try {
    await setImmediate();
    for (const theme of ["dark", "light"]) {
      button.click();
      await setImmediate();
      assert.equal(document.documentElement.dataset.theme, theme);
      assert.equal(document.querySelector(".theme-control button"), button);
    }
  } finally {
    hotDispose();
    await running;
  }
  assert.equal(button.isConnected, false);
  button.click();
  await setImmediate();
  assert.equal(document.documentElement.dataset.theme, "light");
  dom.window.close();
});
