// The playground in a browser, with the real WebAssembly compiler.
import { expect, test } from "@playwright/test";
import { readFileSync } from "node:fs";

import { hoverWord, ready, replaceSource } from "./helpers.ts";

test("interpolated strings keep code colours through themes, sizes and edits", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  const source = String.raw`module Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  let pokemon = { name = "Pikachu"; id = 25 }
  Platform.stdout_line "Pokémon \{pokemon.name} (#\{pokemon.id}): \{String.join ", " ["electric"]} done"
`;
  await replaceSource(page, source);
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  const line = page.locator(".cm-line", { hasText: 'Platform.stdout_line "Pokémon' });
  await expect(line.locator(".fp-token-string").first()).toBeVisible();
  for (const width of [390, 1440]) {
    await page.setViewportSize({ width, height: 900 });
    for (const theme of ["light", "dark"]) {
      await page.locator("html").evaluate((element, theme) => { element.dataset.theme = theme; }, theme);
      const colours = await line.evaluate((element) => {
        const colour = (word: string): string => {
          const at = element.textContent?.indexOf(word) ?? -1;
          if (at < 0) throw new Error(`no ${word} in the line`);
          const walker = document.createTreeWalker(element, NodeFilter.SHOW_TEXT);
          let offset = 0;
          for (let node = walker.nextNode(); node !== null; node = walker.nextNode()) {
            offset += node.textContent?.length ?? 0;
            if (offset > at && node.parentElement !== null) return getComputedStyle(node.parentElement).color;
          }
          throw new Error(`no ${word} in the line`);
        };
        return {
          code: getComputedStyle(element).color,
          variable: colour("pokemon.name"),
          member: colour("pokemon.id"),
          string: colour("Pokémon"),
          nested: colour("electric"),
          tail: colour("done"),
          delimiter: colour("\\{"),
        };
      });
      expect(colours.variable).toBe(colours.code);
      expect(colours.member).toBe(colours.code);
      expect(colours.string).not.toBe(colours.code);
      expect(colours.nested).toBe(colours.string);
      expect(colours.tail).toBe(colours.string);
      expect(colours.delimiter).not.toBe(colours.string);
      await page.screenshot({ path: test.info().outputPath(`interpolation-${width}-${theme}.png`), fullPage: true });
    }
  }
  await replaceSource(page, source.replace("pokemon.name", "String.to_upper pokemon.name"));
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  await page.getByRole("button", { name: "Run", exact: true }).click();
  await expect(page.locator(".fp-output")).toContainText("Pokémon PIKACHU (#25): electric done", { timeout: 60_000 });
});

test("Run prints what the program writes", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await page.getByRole("button", { name: "Run", exact: true }).click();
  await expect(page.locator(".fp-output")).toContainText("Hello from Flick", { timeout: 60_000 });
});

for (const profile of ["Debug", "Release"]) {
  test(`the bracket-balancing exercise emits a plain loop in ${profile}`, async ({ page }) => {
    await page.goto("/play/?tab=js");
    await ready(page);
    await page.getByRole("button", { name: profile, exact: true }).click();
    const source = readFileSync(new URL("../exercises/capstone/03/solution.fl", import.meta.url), "utf8");
    await replaceSource(page, source);
    const generated = page.locator(".fp-generated-code");
    await expect(generated).toContainText("export const balanced", { timeout: 30_000 });
    await expect(generated).toContainText("for (const char of ");
    await expect(generated).toContainText('if (char === "(")');
    await expect(generated).toContainText('if (char === ")")');
    await expect(generated).toContainText("if (depth < 0)");
    await expect(generated).not.toContainText("$loop");
    await expect(generated).not.toContainText("= undefined");
    await expect(generated).not.toContainText("break;");
    await page.getByRole("button", { name: "Run", exact: true }).click();
    await expect(page.locator(".fp-output")).toHaveText("true false false", { timeout: 60_000 });
  });
}

test("an inline module compiles and runs in the browser", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await page.locator(".cm-content").click();
  await page.keyboard.press("ControlOrMeta+A");
  await page.keyboard.insertText("module Main exposing (main)\n\nimport Host\nimport Platform\n\nmodule Child exposing (answer) =\n  let answer = 42\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show Child.answer)\n");
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  await page.getByRole("button", { name: "Run", exact: true }).click();
  await expect(page.locator(".fp-output")).toContainText("42", { timeout: 60_000 });
});

test("higher-order signatures retain dependent type names in browser hover", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await page.locator(".cm-content").click();
  await page.keyboard.press("ControlOrMeta+A");
  await page.keyboard.insertText("module Main exposing (main, Factory)\n\nimport Host\nimport Platform\n\ntype module Input =\n  type Key\n\ntype module Output =\n  type Value\n\ntype module Factory = (K : Input) -> Output with type Value = K.Key\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line \"42\"\n");
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  await hoverWord(page, "type module Factory", "Factory");
  await expect(page.locator(".cm-tooltip-hover")).toContainText("K.Key");
  await page.mouse.move(0, 0);
  await page.getByRole("button", { name: "Run", exact: true }).click();
  await expect(page.locator(".fp-output")).toContainText("42", { timeout: 60_000 });
});

test("a higher-order module captures one prefix and updates after an edit", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  const source = "module Main exposing (main)\n\nimport Host\nimport Platform\nimport Std.Base\n\ntype module Input =\n  identity : forall a. a -> a\n\ntype module Output =\n  answer : Int\n\noffset : Int\nlet offset = 1\n\nmodule Make(K : Input) : Output =\n  answer : Int\n  let answer = K.identity (41 + offset)\n\nmodule Chosen = Make(Std.Base)\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show Chosen.answer)\n";
  for (const [text, expected] of [[source, "42"], [source.replace("offset = 1", "offset = 2"), "43"]] as const) {
    await page.locator(".cm-content").click();
    await page.keyboard.press("ControlOrMeta+A");
    await page.keyboard.insertText(text);
    await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
    await page.getByRole("button", { name: "Run", exact: true }).click();
    await expect(page.locator(".fp-output")).toContainText(expected, { timeout: 60_000 });
  }
});

test("a shared program opens without running and a draft survives reload", async ({ page, context }) => {
  await page.goto("/play/");
  await ready(page);
  await page.locator(".cm-content").click();
  await page.keyboard.press("ControlOrMeta+End");
  await page.keyboard.type("\n// shared draft\n");
  await page.getByRole("button", { name: "Share" }).click();
  await expect(page).toHaveURL(/#code=/);
  const linked = await context.newPage();
  await linked.goto(page.url());
  await ready(linked);
  await expect(linked.locator(".cm-content")).toContainText("shared draft");
  await expect(linked.getByRole("button", { name: "Run", exact: true })).toBeVisible();
  await expect(linked.locator(".fp-output, .fp-frame-open")).toHaveCount(0);
  await page.reload();
  await ready(page);
  await expect(page.locator(".cm-content")).toContainText("shared draft");
  await page.getByRole("button", { name: "Clear draft" }).click();
  await page.goto("/play/");
  await ready(page);
  await expect(page.locator(".cm-content")).not.toContainText("shared draft");
});

test("source downloads as a Flick file", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  const download = page.waitForEvent("download");
  await page.getByRole("button", { name: "Download .fl" }).click();
  expect((await download).suggestedFilename()).toBe("Main.fl");
});

test("editing works when browser storage is blocked", async ({ page, context }) => {
  await context.addInitScript(() => {
    Object.defineProperty(window, "localStorage", { configurable: true, get: () => { throw new Error("blocked"); } });
  });
  await page.goto("/play/");
  await ready(page);
  await page.locator(".cm-content").click();
  await page.keyboard.press("ControlOrMeta+End");
  await page.keyboard.type("\n// storage blocked\n");
  await expect(page.locator(".cm-content")).toContainText("storage blocked");
});

test("a signature lesson checks a correction and remembers completion", async ({ page }) => {
  await page.goto("/tour/signatures/");
  await expect(page.locator(".fp-cm .cm-content")).toBeVisible({ timeout: 60_000 });
  await page.getByRole("button", { name: "Check answer" }).click();
  // the first check starts the compiler, which a busy runner takes seconds over
  await expect(page.locator(".fp-lesson")).toContainText("Fix the compiler errors first", { timeout: 30_000 });
  await page.getByRole("button", { name: "Hint" }).click();
  await expect(page.locator(".fp-lesson")).toContainText("String.length returns Int");
  await page.getByRole("button", { name: "Show solution" }).click();
  await page.getByRole("button", { name: "Check answer" }).click();
  await expect(page.locator(".fp-lesson")).toContainText("Correct. The signature and output match", { timeout: 30_000 });
  await page.reload();
  await expect(page.locator(".fp-cm .cm-content")).toBeVisible({ timeout: 60_000 });
  await expect(page.locator(".fp-lesson")).toContainText("Lesson completed");
});

test("an interface runs in a sandbox and Run starts it again", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await page.locator(".fp-gallery-button").click();
  await page.locator(".fp-gallery").getByRole("button", { name: "A counter" }).click();
  await page.getByRole("button", { name: "Run", exact: true }).click();
  const frame = page.frameLocator(".fp-frame iframe");
  await expect(frame.getByText("clicked 0 times")).toBeVisible({ timeout: 60_000 });
  await frame.getByRole("button", { name: "+1" }).click();
  await expect(frame.getByText("clicked 1 times")).toBeVisible();
  await frame.locator("body").evaluate(() => parent.postMessage({ stream: "stdout", text: "later output" }, "*"));
  await expect(page.locator(".fp-output")).toContainText("later output");
  const homepage = new URL("/", page.url()).href;
  const isolated = await frame.locator("body").evaluate(async (_, homepage) => {
    let parentBlocked = false;
    try { void parent.document.title; } catch { parentBlocked = true; }
    let networkBlocked = false;
    try { await fetch(homepage); } catch { networkBlocked = true; }
    return parentBlocked && networkBlocked;
  }, homepage);
  expect(isolated).toBe(true);
  await expect(page.getByRole("button", { name: "Run", exact: true })).toBeVisible();
  await page.getByRole("button", { name: "Run", exact: true }).click();
  await expect(frame.getByText("clicked 0 times")).toBeVisible({ timeout: 60_000 });
  await expect(page.locator(".fp-frame iframe")).toHaveCount(1);
  await frame.locator("body").evaluate(() => parent.postMessage({ stream: "crash", text: "late failure" }, "*"));
  await expect(page.locator(".fp-failure-detail")).toContainText("late failure");
  await expect(page.locator(".fp-frame iframe")).toHaveCount(0);
  await page.locator(".fp-gallery-button").click();
  await page.locator(".fp-gallery").getByRole("button", { name: "Hello" }).click();
  await expect(page.locator(".fp-frame iframe")).toHaveCount(0);
  await page.getByRole("button", { name: "Run", exact: true }).click();
  await expect(page.locator(".fp-output")).toContainText("Hello from Flick");
});

test("the Russian playground previews the counter", async ({ page }) => {
  await page.goto("/ru/play/");
  await ready(page);
  await page.locator(".fp-gallery-button").click();
  await page.locator(".fp-gallery").getByRole("button", { name: "Счётчик" }).click();
  await page.getByRole("button", { name: "Запустить", exact: true }).click();
  await expect(page.frameLocator(".fp-frame iframe").getByText("clicked 0 times")).toBeVisible({ timeout: 60_000 });
  await expect(page.getByRole("status").filter({ hasText: "Работает в изолированном фрейме" })).toBeVisible();
});

test("the old Transpile page opens the JavaScript tab", async ({ page }) => {
  await page.goto("/transpile/");
  await expect(page).toHaveURL(/\/play\/\?tab=js$/);
  await ready(page);
  await expect(page.locator(".fp-tabs .fp-on")).toHaveText("JavaScript");
  await expect(page.locator(".fp-generated-code")).toContainText("export const main");
});

test("the .d.ts tab highlights TypeScript declarations", async ({ page }) => {
  await page.goto("/play/?tab=dts");
  await ready(page);
  await expect(page.locator(".fp-tabs .fp-on")).toHaveText(".d.ts");
  const code = page.locator(".fp-generated-code");
  await expect(code).toContainText("export declare const main", { timeout: 30_000 });
  await expect(code.locator(".fp-token-keyword").first()).toBeVisible({ timeout: 30_000 });
  await expect(code.locator(".fp-token-string").first()).toBeVisible();
  const colours = await code.evaluate((el) => ({
    base: getComputedStyle(el).color,
    keyword: getComputedStyle(el.querySelector(".fp-token-keyword")!).color,
    string: getComputedStyle(el.querySelector(".fp-token-string")!).color,
  }));
  expect(colours.keyword).not.toBe(colours.base);
  expect(colours.string).not.toBe(colours.base);
});

test("a callback note selects its returned expression and disappears after repair", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await replaceSource(page, `module Main exposing (..)

run : (Unit -> a) -> a
let run f = f ()

// 🌙
answer : Unit -> Int
let answer () =
  use <- run
  use <- run
  "ошибка"
`);
  const panel = page.locator(".fp-problems-panel");
  await expect(panel).toContainText("FLICK-T003", { timeout: 30_000 });
  const note = panel.locator(".fp-related");
  await expect(note).toContainText(/callback.*String/);
  await expect(note).toContainText('"ошибка"');
  await note.getByRole("button", { name: /11:3/ }).click();
  await expect(page.locator(".cm-content")).toBeFocused();
  await page.keyboard.insertText("42");
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  await expect(note).toHaveCount(0);
  await expect(page.locator(".cm-content")).not.toContainText('"ошибка"');
});

test("a pipeline explains the mapped value, but leaves an unrelated error alone", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await replaceSource(page, `module Main exposing (..)

labels : List Int -> List Int
let labels xs = xs |> List.map (fun _ -> "oops")
`);
  const panel = page.locator(".fp-problems-panel");
  await expect(panel.locator(".fp-related")).toContainText('"oops"', { timeout: 30_000 });
  await page.locator(".cm-lintRange-error").first().hover();
  await expect(page.locator(".cm-diagnostic")).toContainText(/callback.*String/);

  await replaceSource(page, `module Main exposing (..)

bad : Result String Int -> Result Bool Int
let bad xs = xs |> Result.bind (fun x -> Ok (x + 1))
`);
  await expect(panel).toContainText("Result Bool Int", { timeout: 30_000 });
  await expect(panel.locator(".fp-related")).toHaveCount(0);
});

test("an example from the gallery fails with its code", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await page.locator(".fp-gallery-button").click();
  await page.locator(".fp-gallery").getByRole("button", { name: "A type error" }).click();
  await expect(page.locator(".fp-gallery")).toBeHidden();
  await expect(page.locator(".fp-status")).toContainText("Errors", { timeout: 60_000 });
  await expect(page.locator(".fp-problems-panel")).toContainText("FLICK-T003");
  await page.getByRole("link", { name: "Full explanation" }).first().click();
  await expect(page).toHaveURL(/\/reference\/errors\/flick-t003\/$/);
});

test("the splitter moves with the keys and stays where it was put", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  const split = page.getByRole("separator");
  await split.focus();
  await page.keyboard.press("ArrowLeft");
  await expect(split).toHaveAttribute("aria-valuenow", "50");
  await page.reload();
  await expect(page.getByRole("separator")).toHaveAttribute("aria-valuenow", "50");
});

test("hovering a name shows its type", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await hoverWord(page, "let main", "main");
  await expect(page.locator(".fp-hover")).toContainText("Unit", { timeout: 30_000 });
});

test("an edit is checked, underlined and explained", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await page.locator(".cm-content").click();
  await page.keyboard.press("ControlOrMeta+End");
  await page.keyboard.type('\n\nwrong : Int\nlet wrong = "text"\n');
  await expect(page.locator(".fp-status")).toContainText("Errors", { timeout: 30_000 });
  await expect(page.locator(".cm-lintRange-error").first()).toBeVisible();
  await page.locator(".fp-explain").first().click();
  await expect(page.locator(".fp-explanation")).not.toBeEmpty();
});

test("completion offers what a module exposes", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await page.locator(".cm-content").click();
  await page.keyboard.press("ControlOrMeta+End");
  await page.keyboard.type("\n\nlet xs = List.");
  await expect(page.locator(".cm-tooltip-autocomplete")).toContainText("map", { timeout: 30_000 });
});

test("Format rewrites the source as flick fmt does", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await page.locator(".cm-content").click();
  await page.keyboard.press("ControlOrMeta+End");
  await page.keyboard.type("\n\nlet   spaced   =   1\n");
  await page.getByRole("button", { name: "Format", exact: true }).click();
  await expect(page.locator(".cm-content")).toContainText("let spaced = 1");
});

test("a quick fix adds the forgotten case", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await page.locator(".fp-gallery-button").click();
  await page.locator(".fp-gallery").getByRole("button", { name: "A forgotten case" }).click();
  await expect(page.locator(".fp-status")).toContainText("Errors", { timeout: 30_000 });
  await page.locator(".cm-lintRange-error").first().hover();
  await page.locator(".cm-diagnosticAction").click();
  await expect(page.locator(".cm-content")).toContainText("| Paused ->");
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
});

for (const locale of ["en", "ru"]) {
  test(`second signature lesson isolates progress and rejects a wrong answer (${locale})`, async ({ page }) => {
    const ru = locale === "ru";
    await page.goto(`/${ru ? "ru/" : ""}tour/arguments/`);
    await expect(page.locator(".fp-cm .cm-content")).toBeVisible({ timeout: 60_000 });
    const lesson = page.locator(".fp-lesson");
    const check = page.getByRole("button", { name: ru ? "Проверить" : "Check answer", exact: true });
    await check.click();
    await expect(lesson).toContainText(ru ? "Сначала исправьте ошибки" : "Fix the compiler errors", { timeout: 30_000 });
    await page.getByRole("button", { name: ru ? "Показать решение" : "Show solution" }).click();
    await expect(lesson).not.toContainText(ru ? "Урок пройден" : "Lesson completed");
    await replaceSource(page, 'module Main exposing (main, size_of)\n\nimport Host\nimport Platform\n\nsize_of : String -> Int\nlet size_of text = String.length text\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line "5"\n');
    await check.click();
    await expect(lesson).toContainText(ru ? "Вывод не совпадает" : "The output does not match", { timeout: 30_000 });
    await page.getByRole("button", { name: ru ? "Показать решение" : "Show solution" }).click();
    await check.click();
    await expect(lesson).toContainText(ru ? "Верно." : "Correct.", { timeout: 30_000 });
    expect(await page.evaluate(() => localStorage.getItem("flick.lesson.signatures.02.done"))).toBe("1");
    expect(await page.evaluate(() => localStorage.getItem("flick.lesson.signatures.01.done"))).toBeNull();
    await page.reload();
    await expect(lesson).toContainText(ru ? "Урок пройден" : "Lesson completed");
    await page.getByRole("button", { name: ru ? "Сбросить" : "Reset", exact: true }).click();
    await expect(page.locator(".cm-content")).toContainText("size_of : Int -> Int");
  });
}

test("exercise checks resolve a re-export through the worker declaration graph", async ({ page }) => {
  await page.goto("/tour/signatures/");
  await expect(page.locator(".fp-cm .cm-content")).toBeVisible({ timeout: 60_000 });
  await page.evaluate(() => {
    const element = document.getElementById("flick-lesson");
    if (!element) throw new Error("missing exercise contract");
    const exercise = JSON.parse(element.textContent ?? "{}");
    exercise.check.export = "length";
    element.textContent = JSON.stringify(exercise);
  });
  await replaceSource(page, 'module Main exposing (main, length)\nimport String exposing (length)\nimport Host\nimport Platform\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (length "Flick"))\n');
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  await page.getByRole("button", { name: "Check answer" }).click();
  await expect(page.locator(".fp-lesson")).toContainText("Correct. The signature and output match.", { timeout: 30_000 });
});

test("local mutation, loops and typed errors run in the browser", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await replaceSource(page, `module Main exposing (main)

import Host
import Platform

type error Missing = Missing

main : Unit ->{Host.Console} Unit
let main () =
  let mut i = 0
  while i < 3 do i = i + 1
  let answer = loop {
    if i == 3 then break 7
    break 0
  }
  let mut visited = 0
  for {
    x <- [1, 2]
    y <- (if x == 1 then continue else [x])
  } do visited = visited + y
  let after =
    try
      i = i + 1
      i = from_result (Err Missing)
      i
    with
    | Missing -> i
  Platform.stdout_line (show (answer, after, visited))
`);
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  await page.getByRole("button", { name: "Run", exact: true }).click();
  await expect(page.locator(".fp-output")).toContainText("(7, 4, 2)", { timeout: 60_000 });
});

test("gallery programs that reach the Effect adapter run on Flick's own runtime", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  const examples = [
    { name: "Concurrency", output: "slow fast\nearly" },
    { name: "Retry", output: "attempt 1\nattempt 2\nattempt 3\ndone after 3" },
    { name: "Resources", output: "open file\nopen socket\nclose socket\nclose file\nused file and socket" },
  ];
  for (const example of examples) {
    await page.locator(".fp-gallery-button").click();
    await page.locator(".fp-gallery").getByRole("button", { name: example.name, exact: true }).click();
    await page.getByRole("button", { name: "Run", exact: true }).click();
    await expect(page.locator(".fp-output")).toContainText(example.output, { timeout: 60_000 });
  }
});

for (const lang of ["en", "ru"]) {
  test(`loop challenges run from the gallery (${lang})`, async ({ page }) => {
    await page.goto(lang === "ru" ? "/ru/play/" : "/play/");
    await ready(page);
    const examples = [
      { name: lang === "ru" ? "Бинарный поиск" : "Binary search", output: "Some 4\nNone\nNone" },
      { name: lang === "ru" ? "Лучшая сделка с акцией" : "Best stock trade", output: "5\n0\n0" },
      { name: lang === "ru" ? "Число-палиндром" : "Palindrome number", output: "true\ntrue\nfalse\nfalse\ntrue" },
    ];
    for (const example of examples) {
      await page.locator(".fp-gallery-button").click();
      await page.locator(".fp-gallery").getByRole("button", { name: example.name, exact: true }).click();
      await page.getByRole("button", { name: lang === "ru" ? "Запустить" : "Run", exact: true }).click();
      await expect(page.locator(".fp-output")).toContainText(example.output, { timeout: 60_000 });
    }
  });
}

for (const prefix of ["", "ru/"]) {
  test(`the standalone playground fills the viewport without bottom prose or pagination (${prefix || "en"})`, async ({ page }) => {
    await page.setViewportSize({ width: 1440, height: 900 });
    await page.goto(`/${prefix}play/`);
    await ready(page);
    await expect(page.locator(".site-docs-sidebar")).toHaveCount(0);
    await expect(page.locator(".sl-markdown-content > p")).toHaveCount(0);
    await expect(page.locator("main footer")).toBeHidden();
    expect(await page.evaluate(() => document.documentElement.scrollHeight <= innerHeight)).toBe(true);
  });
}
