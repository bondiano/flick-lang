import { readFileSync } from "node:fs";
import { expect, type Page, test } from "@playwright/test";
import { hoverWord, ready, replaceSource, wordAt } from "./helpers.ts";

const hoverVisibleWord = async (page: Page, line: string, word: string): Promise<void> => {
  const target = page.locator(".cm-line", { hasText: line }).first();
  if ((await target.count()) === 0) {
    await page.locator(".cm-scroller").evaluate((el) => {
      el.scrollTop = el.scrollHeight;
    });
  }
  await target.scrollIntoViewIfNeeded();
  await hoverWord(page, line, word);
};

test("hovers render Markdown and highlight signatures and documented code", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await replaceSource(page, 'module Main exposing (main, greet)\n\nimport Host\nimport Platform\n\n/// A **friendly** greeting using `name`.\n///\n/// - Keeps the name.\n/// - Returns a greeting.\n///\n/// [Reference][reference]\n///\n/// > [reference]: https://example.com/reference\n///\n/// ```flick\n/// let example = greet "Flick"\n/// ```\ngreet : String -> String\nlet greet name = name\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (greet "Flick")\n');
  await hoverWord(page, "let greet", "greet");
  const hover = page.locator(".fp-hover");
  await expect(hover.locator("pre code").first()).toHaveText("greet : String -> String");
  await expect(hover.locator("pre .fp-token-keyword").filter({ hasText: /^String$/ }).first()).toBeVisible();
  await expect(hover.locator("strong")).toHaveText(["friendly", "exposed"]);
  await expect(hover.locator("p code").first()).toHaveText("name");
  await expect(hover.locator("li")).toHaveCount(2);
  await expect(hover.locator("pre .fp-token-string")).toHaveText('"Flick"');
  await expect(hover.locator("p code").last()).toHaveText("Main");
  await expect(hover.getByRole("link", { name: "Reference" })).toHaveAttribute("href", "https://example.com/reference");
  await expect(hover).not.toContainText("```");
});

test("value hovers follow edits to the module exposing list", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  const source = 'module Main exposing (main)\n\nimport Host\nimport Platform\n\nmessage : String\nlet message = "hello"\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line ("👋 " ++ message)\n';
  for (const [text, status] of [[source, "private"], [source.replace("(main)", "(..)"), "exposed"]] as const) {
    await replaceSource(page, text);
    await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
    await hoverWord(page, "Platform.stdout_line", "message");
    await expect(page.locator(".cm-tooltip-hover .fp-hover")).toContainText(`from Main · ${status}`);
    await page.mouse.move(0, 0);
    await expect(page.locator(".cm-tooltip-hover")).toHaveCount(0);
  }
});

test("mutable local hovers update after an edit", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  const mutable = "module Main exposing (main)\n\nimport Host\nimport Platform\n// 🦔\nmain : Unit ->{Host.Console} Unit\nlet main () =\n  let mut total : Int = 1\n  total = total + 1\n  Platform.stdout_line (show total)\n";
  const immutable = mutable.replace("let mut total", "let total").replace("  total = total + 1\n", "");
  for (const [source, expected, lines] of [
    [mutable, "mut total : Int", ["let mut total", "total = total + 1", "Platform.stdout_line"]],
    [immutable, "total : Int", ["let total", "Platform.stdout_line"]],
  ] as const) {
    await replaceSource(page, source);
    await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
    for (const line of lines) {
      await hoverWord(page, line, "total");
      await expect(page.locator(".cm-tooltip-hover .fp-hover")).toHaveText(expected);
      await page.mouse.move(0, 0);
      await expect(page.locator(".cm-tooltip-hover")).toHaveCount(0);
    }
  }
});

test("diagnostic hovers format inline code too", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await replaceSource(page, "module Main exposing (main)\n\nimport Host\nimport Platform\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line missing\n");
  await page.locator(".cm-lintRange-error").first().hover();
  await expect(page.locator(".cm-diagnostic code")).toHaveText("missing");
  await expect(page.locator(".cm-diagnostic")).not.toContainText("`missing`");
});

test("the options exercise offers a checked match, with a fallback for the reader to fill in", async ({ page }) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/course/options-02/");
  await expect(page.locator(".fp-diagnostics")).toContainText("FLICK-T003", { timeout: 60_000 });
  const editor = page.locator(".cm-content");
  await expect(editor).toBeVisible();
  const starter = await editor.innerText();
  await page.locator(".cm-lintRange-error").first().hover();
  const diagnostic = page.locator(".cm-diagnostic");
  await expect(diagnostic.locator("code")).toContainText(["Some value", "None"]);
  await expect(diagnostic.getByRole("button")).toHaveText(["handle with `match`"]);
  await diagnostic.getByRole("button").click();
  await expect(editor).toContainText("match (Int.parse text) with | Some value -> value | None -> todo");
  await expect(page.locator(".fp-diagnostics")).toContainText("FLICK-T022");
  await page.keyboard.press("ControlOrMeta+z");
  await expect(editor).toHaveText(starter, { useInnerText: true });
  await expect(page.locator(".fp-diagnostics")).toContainText("match on Some value");
  await page.keyboard.press("ControlOrMeta+Shift+z");
  await expect(editor).toContainText("None -> todo");
  // Wait for the diagnostics pane to finish resizing after redo before double-clicking.
  await expect(page.locator(".fp-diagnostics")).toContainText("FLICK-T022");
  await page.locator(".cm-line").filter({ hasText: "None -> todo" }).getByText("todo", { exact: true }).dblclick();
  await expect.poll(() => page.evaluate(() => window.getSelection()?.toString())).toBe("todo");
  await page.keyboard.insertText("0");
  await expect(editor).toContainText("None -> 0");
  await page.getByRole("button", { name: "Check answer" }).click();
  await expect(page.locator(".fp-lesson")).toContainText("Correct.", { timeout: 30_000 });
});

test("a Result mismatch offers propagation only where it checks", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await replaceSource(page, "module Main exposing (..)\n\n// 🌙\ntwice : Int -> Int\nlet twice x = x + x\n\nf : Result String Int -> Result String Int\nlet f n = Ok (twice n)\n");
  await page.locator(".cm-lintRange-error").first().hover();
  const diagnostic = page.locator(".cm-diagnostic");
  await expect(diagnostic).toContainText("match on Ok value");
  await diagnostic.getByRole("button", { name: /propagate/ }).click();
  await expect(page.locator(".cm-content")).toContainText("let f n = Ok (twice n?)");
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
});

test("a failed request for quick fixes can be retried in the same tooltip", async ({ page }) => {
  await page.goto("/course/options-02/");
  await expect(page.locator(".fp-diagnostics")).toContainText("FLICK-T003", { timeout: 60_000 });
  await page.evaluate(() => {
    const post = Worker.prototype.postMessage;
    Worker.prototype.postMessage = function (this: Worker, message: unknown, ...rest: unknown[]) {
      if ((message as { action?: string }).action === "actions") {
        Worker.prototype.postMessage = post;
        throw new Error("test worker unavailable");
      }
      return Reflect.apply(post, this, [message, ...rest]);
    };
  });
  await page.locator(".cm-lintRange-error").first().hover();
  const diagnostic = page.locator(".cm-diagnostic");
  await diagnostic.getByRole("button", { name: /Try again/ }).click();
  await diagnostic.getByRole("button", { name: /handle with/ }).click();
  await expect(page.locator(".cm-content")).toContainText("None -> todo");
});

test("advice without an edit is readable but never a dead button", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await replaceSource(page, "module Main exposing (..)\n\nf : Int -> Bool -> String\nlet f n b = if b then show n else \"\"\n\ns : String\nlet s = f 1\n");
  await page.locator(".cm-lintRange-error").first().hover();
  const diagnostic = page.locator(".cm-diagnostic");
  await expect(diagnostic).toContainText("passing one more argument of type Bool would give String");
  await expect(diagnostic.getByRole("button")).toHaveCount(0);
});

test("type-level hover reductions, helper edits, emoji F12 go-to-definition, and cancellation work end to end", async ({ page }) => {
  const fixture = readFileSync(new URL("../../tests/check/pass/types/ide_type_queries.fl", import.meta.url), "utf8");
  await page.goto("/play/");
  await ready(page);
  await replaceSource(page, fixture);
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });

  // 1. Hover on `WithoutMissing {; Missing, Timeout}` shows signature, body, and `{; Timeout}`.
  await hoverVisibleWord(page, "recovered : Unit", "WithoutMissing");
  const tooltip = page.locator(".cm-tooltip-hover .fp-hover");
  await expect(tooltip).toContainText("type WithoutMissing : ErrorRow -> ErrorRow", { timeout: 15_000 });
  await expect(tooltip).toContainText("WithoutMissing {; Missing, Timeout} = {; Timeout}");
  await page.mouse.move(0, 0);
  await expect(page.locator(".cm-tooltip-hover")).toHaveCount(0);

  // 2. Hover on `ElemOrSelf t` shows signature and identifies blocked scrutinee `t`.
  await hoverVisibleWord(page, "generic : ElemOrSelf t", "ElemOrSelf");
  await expect(tooltip).toContainText("ElemOrSelf t  -- blocked on `t`", { timeout: 15_000 });
  await page.mouse.move(0, 0);
  await expect(page.locator(".cm-tooltip-hover")).toHaveCount(0);

  // 3. Emoji UTF-16 hover & `F12` go-to-definition select the target declaration cleanly.
  await page.locator(".cm-line", { hasText: "recovered : Unit" }).first().scrollIntoViewIfNeeded();
  const box = await wordAt(page, "recovered : Unit", "WithoutMissing");
  await page.mouse.click(box.x, box.y);
  await page.keyboard.press("F12");
  await expect
    .poll(() =>
      page.evaluate(() => {
        const sel = window.getSelection();
        const line = sel?.anchorNode?.parentElement?.closest(".cm-line")?.textContent ?? "";
        return `${sel?.toString() ?? ""}|${line}`;
      }),
    )
    .toBe("WithoutMissing|type let WithoutMissing e = {; -Missing | e}");

  // 4. Private helper body edit with unchanged public kind updates hover on `Public 5`.
  await hoverVisibleWord(page, "public_five :", "Public");
  await expect(tooltip).toContainText("Public 5 = 6", { timeout: 15_000 });
  await page.mouse.move(0, 0);
  await expect(page.locator(".cm-tooltip-hover")).toHaveCount(0);

  const editedHelper = fixture.replace("type let Helper n = n + 1", "type let Helper n = n + 20");
  await replaceSource(page, editedHelper);
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  await hoverVisibleWord(page, "public_five :", "Public");
  await expect(tooltip).toContainText("Public 5 = 25", { timeout: 15_000 });
  await page.mouse.move(0, 0);
  await expect(page.locator(".cm-tooltip-hover")).toHaveCount(0);

  // 5. Expensive checked-in fixture reduction bounds/cancels cleanly and subsequent query succeeds.
  await hoverVisibleWord(page, "heavy : Counted", "Spin");
  await expect(tooltip).toContainText("exceeded interactive budget", { timeout: 15_000 });
  await page.mouse.move(0, 0);
  await expect(page.locator(".cm-tooltip-hover")).toHaveCount(0);

  // Start another hover on the expensive reduction and cancel immediately by editing to `Spin 12`.
  await hoverVisibleWord(page, "heavy : Counted", "Spin");
  const fastSpin = editedHelper.replace("Spin 20000", "Spin 12");
  await replaceSource(page, fastSpin);
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  await hoverVisibleWord(page, "heavy : Counted", "Spin");
  await expect(tooltip).toContainText("Spin 12 = 0", { timeout: 15_000 });
});
