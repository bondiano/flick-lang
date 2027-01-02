import { expect, test, type Page } from "@playwright/test";
import { scanAccessibility } from "./a11y.ts";
import { hoverWord, saveSource } from "./helpers.ts";

const submitRepl = async (page: Page, source: string): Promise<void> => {
  const content = page.locator("#fr-cm .cm-content");
  await content.click();
  await page.keyboard.insertText(source);
  await page.keyboard.press("Enter");
};

/**
 * Runs for seconds unless Stop ends it. Fuel counts steps, and an empty loop spends all of its fuel
 * before a test can see the Stop button; comparing long strings takes time and almost no fuel.
 */
const SLOW_LOOP = "while true do ignore (long == other)";
const SLOW_LOOP_SETUP = `import String
let long = String.repeat 100000 "x"
let other = String.repeat 100000 "x"`;

for (const [prefix, readyWord] of [
  ["", "Ready"],
  ["ru/", "Готов"],
] as const) {
  test(`the web REPL fills the viewport without sidebar, section chrome, bottom prose, or pagination (${prefix || "en"})`, async ({
    page,
  }) => {
    await page.setViewportSize({ width: 1440, height: 900 });
    await page.goto(`/${prefix}repl/`);
    await expect(page.locator(".fr-status")).toContainText(readyWord, { timeout: 60_000 });
    await expect(page.locator("#fr-cm .cm-content")).toBeVisible();

    await expect(page.locator(".site-docs-sidebar")).toHaveCount(0);
    await expect(page.locator("main .doc-section")).toBeHidden();
    await expect(page.locator(".pagination-links")).toBeHidden();
    await expect(page.locator(".pagination-links a")).toHaveCount(0);
    await expect(page.locator(".sl-markdown-content > p")).toHaveCount(0);

    const header = await page.locator(".site-frame-header").boundingBox();
    const repl = await page.locator(".fr").boundingBox();
    if (header === null || repl === null) throw new Error("missing REPL shell");
    expect(Math.abs(repl.x)).toBeLessThanOrEqual(1);
    expect(Math.abs(repl.width - 1440)).toBeLessThanOrEqual(1);
    expect(Math.abs(repl.y - (header.y + header.height))).toBeLessThanOrEqual(1);
    expect(Math.abs(repl.y + repl.height - 900)).toBeLessThanOrEqual(1);
    expect(await page.evaluate(() => document.documentElement.scrollHeight <= innerHeight)).toBe(true);
    expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);
  });
}

test("the REPL editor shows a visible caret, readable completions in dark and light themes, and evaluates phrases", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.addInitScript(() => localStorage.setItem("starlight-theme", "dark"));
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  const content = page.locator("#fr-cm .cm-content");
  await expect(content).toBeFocused();

  const caretStyle = await page.evaluate(() => {
    const cm = document.querySelector("#fr-cm .cm-content");
    const box = document.querySelector("#flick-repl .fr-editor");
    if (!(cm instanceof HTMLElement) || !(box instanceof HTMLElement)) return null;
    return {
      caretColor: getComputedStyle(cm).caretColor,
      bgColor: getComputedStyle(box).backgroundColor,
    };
  });
  expect(caretStyle).not.toBeNull();
  expect(caretStyle?.caretColor).not.toBe("rgb(0, 0, 0)");
  expect(caretStyle?.caretColor).not.toBe(caretStyle?.bgColor);

  // Unselected completion rows remain legible against the dark tooltip surface.
  await page.keyboard.insertText("Str");
  await page.keyboard.press("Tab");
  const tooltip = page.locator("#fr-cm .cm-tooltip-autocomplete");
  await expect(tooltip).toBeVisible({ timeout: 15_000 });
  const completionColors = await page.evaluate(() => {
    const tip = document.querySelector("#fr-cm .cm-tooltip-autocomplete");
    const unselected = document.querySelector("#fr-cm .cm-tooltip-autocomplete > ul > li:not([aria-selected])");
    if (!(tip instanceof HTMLElement) || !(unselected instanceof HTMLElement)) return null;
    return {
      tipBg: getComputedStyle(tip).backgroundColor,
      itemColor: getComputedStyle(unselected).color,
    };
  });
  if (completionColors !== null) {
    expect(completionColors.tipBg).not.toBe("rgb(245, 245, 245)");
    expect(completionColors.tipBg).not.toBe(completionColors.itemColor);
  }
  await page.keyboard.press("Escape");

  // Clear and evaluate real phrases across VM and JS backends.
  await page.keyboard.press("ControlOrMeta+a");
  await page.keyboard.insertText("1 + 2");
  await page.keyboard.press("Enter");
  // The worker prepares the standard library before Ready, so the first phrase
  // gets the bound of the later ones.
  await expect(page.locator(".fr-cell").first()).toContainText("3 : Int", { timeout: 15_000 });

  await page.keyboard.insertText("let! x = 10 + 10");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("bound x", { timeout: 15_000 });

  await page.keyboard.insertText("x * 2");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(2)).toContainText("40 : Int", { timeout: 15_000 });

  // Switch to light theme and confirm caret contrast stays distinct from light background.
  await page.evaluate(() => {
    localStorage.setItem("starlight-theme", "light");
    document.documentElement.dataset.theme = "light";
  });
  await content.click();
  const lightCaret = await page.evaluate(() => {
    const cm = document.querySelector("#fr-cm .cm-content");
    const box = document.querySelector("#flick-repl .fr-editor");
    if (!(cm instanceof HTMLElement) || !(box instanceof HTMLElement)) return null;
    return {
      caretColor: getComputedStyle(cm).caretColor,
      bgColor: getComputedStyle(box).backgroundColor,
    };
  });
  expect(lightCaret).not.toBeNull();
  expect(lightCaret?.caretColor).not.toBe(lightCaret?.bgColor);
});
test("the REPL :bc inspector and :doc Markdown view render rich interactive output without raw fences", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  const content = page.locator("#fr-cm .cm-content");
  await content.click();

  // Submit a documented function declaration.
  await page.keyboard.insertText(
    "/// Doubles an integer.\n///\n/// ```flick\n/// double 21\n/// ```\ndouble : Int -> Int\nlet double x = x + x",
  );
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").first()).toContainText("Added to the session", { timeout: 20_000 });
  await expect(page.locator(".fr-cell").first().locator("code.fr-inline-code")).toContainText(":t <name>");

  // `:doc double` renders signature header + formatted Markdown without literal triple backticks.
  await page.keyboard.insertText(":doc double");
  await page.keyboard.press("Enter");
  const docCell = page.locator(".fr-cell").nth(1);
  await expect(docCell.locator(".fr-doc-header")).toContainText("double : Int -> Int", { timeout: 20_000 });
  await expect(docCell.locator(".fr-doc-body")).toContainText("Doubles an integer.");
  await expect(docCell.locator(".fr-doc-body pre code")).toContainText("double 21");
  expect(await docCell.locator(".fr-doc-body").textContent()).not.toContain("```");

  // `:bc double 21` opens the interactive Engine register VM inspector.
  await page.keyboard.insertText(":bc double 21");
  await page.keyboard.press("Enter");
  const bcCell = page.locator(".fr-cell").nth(2);
  await expect(bcCell.locator(".fr-bc-station")).toContainText("ENGINE VM", { timeout: 20_000 });
  await expect(bcCell.locator(".fr-bc-profile")).toHaveText("DEBUG");
  await expect(bcCell.locator(".fr-bc-fn").first()).toBeVisible();
  await expect(bcCell.locator(".fr-bc-ins").first()).toBeVisible();

  // Toggle Debug -> Release in place on the same cell.
  await bcCell.getByRole("button", { name: "Release", exact: true }).click();
  await expect(bcCell.locator(".fr-bc-profile")).toHaveText("RELEASE", { timeout: 20_000 });

  // Open the collapsible VM Image Pools drawer and switch to Raw CLI disassembly and back.
  await bcCell.locator(".fr-bc-pools-toggle").click();
  await expect(bcCell.locator(".fr-bc-pools-grid")).toBeVisible();
  await bcCell.getByRole("button", { name: "Raw", exact: true }).click();
  await expect(bcCell.locator(".fr-bc-raw")).toContainText("fn f");
  await bcCell.getByRole("button", { name: "Inspector", exact: true }).click();
  await expect(bcCell.locator(".fr-bc-fn").first()).toBeVisible();
});

test("the source pane keeps watches on the latest accepted revision through edits, rejections and save bursts", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  const source = page.locator("#fr-source-cm .cm-content");
  const revision = page.locator("#fr-source-revision");
  const watches = page.locator("#fr-watch-list .fr-watch");
  const save = async (body: string, how: "button" | "key" = "button"): Promise<void> => {
    await source.click();
    await page.keyboard.press("ControlOrMeta+a");
    await page.keyboard.insertText(`module Scratch exposing (..)\n\nprice : Int -> Int\n${body}\n`);
    if (how === "key") await page.keyboard.press("ControlOrMeta+s");
    else await page.locator("#fr-source-save-btn").click();
  };

  await page.locator("#fr-source-toggle").click();
  await expect(source).toBeVisible({ timeout: 15_000 });
  await save("let price n = n * 2");
  await expect(revision).toContainText("rev 1", { timeout: 20_000 });

  await submitRepl(page, "import Scratch");
  await expect(page.locator(".fr-cell").nth(0)).not.toHaveClass(/fr-cell-err/, { timeout: 20_000 });
  await submitRepl(page, "Scratch.price 1");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("2 : Int", { timeout: 20_000 });
  await submitRepl(page, ":watch Scratch.price 21");
  await expect(watches.nth(0)).toHaveText("#1 Scratch.price 21 = 42 : Int (rev 1)", { timeout: 20_000 });
  await submitRepl(page, ":watch Scratch.price 2");
  await expect(watches.nth(1)).toHaveText("#2 Scratch.price 2 = 4 : Int (rev 1)", { timeout: 20_000 });

  // a valid edit moves both watches and later phrases to revision 2
  await save("let price n = n * 3", "key");
  await expect(watches.nth(0)).toHaveText("#1 Scratch.price 21 = 63 : Int (rev 2)", { timeout: 20_000 });
  await expect(watches.nth(1)).toHaveText("#2 Scratch.price 2 = 6 : Int (rev 2)");
  await submitRepl(page, "Scratch.price 1");
  await expect(page.locator(".fr-cell").nth(4)).toContainText("3 : Int", { timeout: 20_000 });

  // a rejected edit keeps the values of revision 2 and says so
  await save('let price n = n ++ ""');
  await expect(page.locator("#fr-source-diagnostics")).toBeVisible({ timeout: 20_000 });
  await expect(revision).toContainText("rev 2");
  await expect(watches.nth(0)).toHaveText("#1 Scratch.price 21 = 63 : Int (rev 2; kept: save rejected)");

  // in a burst only the last save's values stay, at the revision the pane shows
  for (const factor of [4, 5, 6]) await save(`let price n = n * ${factor}`, "key");
  await expect(watches.nth(0)).toHaveText(/^#1 Scratch\.price 21 = 126 : Int \(rev \d+\)$/, { timeout: 30_000 });
  await expect(watches.nth(1)).toHaveText(/^#2 Scratch\.price 2 = 12 : Int \(rev \d+\)$/);
  const shown = (await revision.textContent())?.match(/rev (\d+)/)?.[1];
  await expect(watches.nth(0)).toContainText(`(rev ${shown})`);
  await page.waitForTimeout(1_000);
  await expect(watches.nth(0)).toContainText("= 126 : Int");

  // a watch that fails at a new revision keeps its last value and that value's revision
  await saveSource(page, "import Int\n\nprice : Int -> Int\nlet price n = Int.unsafe_div 38 (n - 2)");
  const next = Number(shown) + 1;
  await expect(watches.nth(0)).toHaveText(`#1 Scratch.price 21 = 2 : Int (rev ${next})`, { timeout: 20_000 });
  await expect(watches.nth(1)).toContainText(`#2 Scratch.price 2 = 12 : Int (rev ${shown}; rev ${next} failed)`);

  // a watch sees only the accepted source, never a session name
  await submitRepl(page, "let local = 1");
  await expect(page.locator(".fr-cell").last()).toContainText("Added to the session", { timeout: 20_000 });
  await submitRepl(page, ":watch local + 1");
  await expect(page.locator(".fr-cell").last()).toContainText("a watch sees only project code", { timeout: 20_000 });
});

test("a watch result that arrives after a later one does not replace it", async ({ page }) => {
  // holds back the answer to one watch calculation while `holdNext` is set
  await page.addInitScript(() => {
    const scope = window as unknown as { holdNext: boolean; releaseHeld?: () => void };
    const held = new Set<unknown>();
    const post = Worker.prototype.postMessage;
    Worker.prototype.postMessage = function (this: Worker, message: unknown, ...rest: unknown[]) {
      const { action, id } = (message ?? {}) as { action?: unknown; id?: unknown };
      if (action === "run_watches" && scope.holdNext) {
        scope.holdNext = false;
        held.add(id);
      }
      return Reflect.apply(post, this, [message, ...rest]);
    } as typeof post;
    const native = Object.getOwnPropertyDescriptor(Worker.prototype, "onmessage")!;
    Object.defineProperty(Worker.prototype, "onmessage", {
      ...native,
      set(this: Worker, handler: (event: MessageEvent) => void) {
        native.set!.call(this, (event: MessageEvent) => {
          if (held.delete((event.data as { id?: unknown } | null)?.id)) scope.releaseHeld = () => handler(event);
          else handler(event);
        });
      },
    });
  });
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
  const watch = page.locator("#fr-watch-list .fr-watch");
  const price = (factor: number) => saveSource(page, `price : Int -> Int\nlet price n = n * ${factor}`);

  await page.locator("#fr-source-toggle").click();
  await price(2);
  await expect(page.locator("#fr-source-revision")).toContainText("rev 1", { timeout: 20_000 });
  await submitRepl(page, ":watch Scratch.price 21");
  await expect(watch).toHaveText("#1 Scratch.price 21 = 42 : Int (rev 1)", { timeout: 20_000 });

  await page.evaluate(() => { (window as unknown as { holdNext: boolean }).holdNext = true; });
  await price(3);
  await page.waitForFunction(() => "releaseHeld" in window, undefined, { timeout: 20_000 });
  await expect(watch).toHaveText("#1 Scratch.price 21 = 42 : Int (rev 1)");
  await price(4);
  await expect(watch).toHaveText("#1 Scratch.price 21 = 84 : Int (rev 3)", { timeout: 20_000 });
  await page.evaluate(() => (window as unknown as { releaseHeld: () => void }).releaseHeld());
  await page.waitForTimeout(500);
  await expect(watch).toHaveText("#1 Scratch.price 21 = 84 : Int (rev 3)");
});

test("a source save that breaks a phrase waits with its watches kept until Save anyway reloads the session", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  const source = page.locator("#fr-source-cm .cm-content");
  const revision = page.locator("#fr-source-revision");
  const watch = page.locator("#fr-watch-list .fr-watch");
  const save = async (text: string): Promise<void> => {
    await source.click();
    await page.keyboard.press("ControlOrMeta+a");
    await page.keyboard.insertText(text);
    await page.locator("#fr-source-save-btn").click();
  };

  await page.locator("#fr-source-toggle").click();
  await expect(source).toBeVisible({ timeout: 15_000 });
  await save("module Scratch exposing (..)\n\nprice : Int -> Int\nlet price n = n * 2\n");
  await expect(revision).toContainText("rev 1", { timeout: 20_000 });
  const phrases = ["import Scratch", "import Ref", "let! counter = Ref.make 0", "let quoted = Scratch.price 21 + 1"];
  for (const [index, phrase] of phrases.entries()) {
    await submitRepl(page, phrase);
    await expect(page.locator(".fr-cell")).toHaveCount(index + 1, { timeout: 20_000 });
    await expect(page.locator(".fr-cell").nth(index)).not.toHaveClass(/fr-cell-err/);
  }
  await submitRepl(page, ":watch Scratch.price 2");
  await expect(watch).toHaveText("#1 Scratch.price 2 = 4 : Int (rev 1)", { timeout: 20_000 });

  // a new type for `price`, which a phrase uses, cannot be swapped in place
  const retyped = "module Scratch exposing (..)\n\nprice : Int -> String\nlet price n = Int.to_string n\n";
  await save(retyped);
  const report = page.locator("#fr-source-report");
  await expect(report).toContainText("cannot hot-swap", { timeout: 20_000 });
  await expect(report).toContainText("let quoted = Scratch.price 21 + 1");
  await expect(revision).toContainText("rev 1");
  await expect(watch).toHaveText(
    "#1 Scratch.price 2 = 4 : Int (rev 1; kept: an incompatible change waits for Save anyway)",
  );

  await page.locator("#fr-source-reload-btn").click();
  await expect(revision).toContainText("rev 2", { timeout: 30_000 });
  await expect(report).toHaveCount(0);
  await expect(watch).toHaveText('#1 Scratch.price 2 = "2" : String (rev 2)', { timeout: 20_000 });
  const note = page.locator(".fr-cell").last();
  await expect(note).toContainText("full reload to rev 2");
  await expect(note).toContainText("lost let! bindings: counter");
  await expect(note).toContainText("phrases that did not replay:");
  await expect(note).toContainText("let quoted = Scratch.price 21 + 1");

  // the import replayed; the lost binding says why it is gone
  await submitRepl(page, "Scratch.price 5");
  await expect(page.locator(".fr-cell").last()).toContainText('"5" : String', { timeout: 20_000 });
  await submitRepl(page, "counter");
  const lost = page.locator(".fr-cell").last();
  await expect(lost).toContainText("binding counter was lost", { timeout: 20_000 });
  await expect(lost).toContainText("a full reload of the source");
});

test("the WASM VM REPL evaluates List.map after a polymorphic result", async ({ page }) => {
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  const editor = page.locator("#fr-cm .cm-content");
  await editor.click();
  await page.keyboard.insertText("map");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").first().locator(".fr-value-code")).toContainText("Functor", {
    timeout: 20_000,
  });

  await page.keyboard.insertText("List.map (* 10) [1,2,3,4,5,6]");
  await page.keyboard.press("Enter");
  const result = page.locator(".fr-cell").nth(1);
  await expect(result.locator(".fr-cell-engine")).toHaveText("vm");
  await result.locator(".fr-fold-btn").click({ timeout: 20_000 });
  await expect(result.locator(".fr-value-code")).toHaveText("[10, 20, 30, 40, 50, 60] : List Int");
});

test("the WASM VM REPL merges dynamic record spreads without changing the base", async ({ page }) => {
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
  const vm = page.getByRole("button", { name: "VM", exact: true });
  if (await vm.getAttribute("aria-pressed") !== "true") await vm.click();
  await expect(vm).toHaveAttribute("aria-pressed", "true");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  const content = page.locator("#fr-cm .cm-content");
  let index = 0;
  const submit = async (source: string) => {
    await content.click();
    await page.keyboard.insertText(source);
    await page.keyboard.press("Enter");
    const cell = page.locator(".fr-cell").nth(index++);
    await expect(cell.locator(".fr-cell-engine")).toHaveText("vm", { timeout: 20_000 });
    return cell;
  };

  for (const source of [
    "let merge left right = { ...left; ...right }",
    "let base = { value = 1; kept = true }",
    'let changed = merge base { value = "right"; extra = 4 }',
  ]) {
    const cell = await submit(source);
    await expect(cell).toContainText("Added to the session", { timeout: 20_000 });
  }

  for (const [source, expected] of [
    ["changed.value", '"right" : String'],
    ["changed.kept", "true : Bool"],
    ["changed.extra", "4 : Int"],
    ["base.value", "1 : Int"],
  ] as const) {
    const cell = await submit(source);
    await expect(cell.locator(".fr-value-code")).toHaveText(expected, { timeout: 20_000 });
  }
});

test("phrases bind it across declarations, and :t and :k inspect types and kinds without evaluating effects", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await submitRepl(page, "6 * 7");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("42 : Int", { timeout: 20_000 });

  await submitRepl(page, "it + 8");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("50 : Int", { timeout: 20_000 });

  await submitRepl(page, "let add_ten n = n + 10");
  await expect(page.locator(".fr-cell").nth(2)).toContainText("Added to the session", { timeout: 20_000 });

  await submitRepl(page, "add_ten it");
  await expect(page.locator(".fr-cell").nth(3)).toContainText("60 : Int", { timeout: 20_000 });

  await submitRepl(page, ":t List.map");
  await expect(page.locator(".fr-cell").nth(4).locator(".fr-inspect")).toContainText("List a ->{b; c} List d", {
    timeout: 20_000,
  });

  await submitRepl(page, "import Host");
  await expect(page.locator(".fr-cell").nth(5)).not.toHaveClass(/fr-cell-err/, { timeout: 20_000 });

  await submitRepl(page, ':t Host.Console.stdout_line "NEVER_RUNS"');
  const typeEffectCell = page.locator(".fr-cell").nth(6);
  await expect(typeEffectCell.locator(".fr-inspect")).toContainText("Unit", { timeout: 20_000 });
  await expect(typeEffectCell.locator(".fr-cell-output")).not.toContainText("NEVER_RUNS");
  await expect(typeEffectCell.locator(".fr-stdout")).toHaveCount(0);

  await submitRepl(page, ":k Option");
  await expect(page.locator(".fr-cell").nth(7).locator(".fr-inspect")).toHaveText("Type -> Type", {
    timeout: 20_000,
  });

  await submitRepl(page, ":k Result");
  await expect(page.locator(".fr-cell").nth(8).locator(".fr-inspect")).toHaveText(
    "Type -> Type -> Type",
    { timeout: 20_000 },
  );
});

test("completion and hover resolve live session declarations and colon commands", async ({ page }) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await submitRepl(page, "/// Triples an integer.\ntriple : Int -> Int\nlet triple n = n * 3");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("Added to the session", { timeout: 20_000 });

  const content = page.locator("#fr-cm .cm-content");
  await content.click();
  await page.keyboard.insertText("tri");
  await page.keyboard.press("Tab");
  const popup = page.locator("#fr-cm .cm-tooltip-autocomplete");
  await expect(popup).toBeVisible({ timeout: 15_000 });
  await expect(popup).toContainText("triple");
  await expect(popup).toContainText("Int -> Int");
  await page.keyboard.press("Tab");
  await expect(content).toHaveText("triple");

  await page.keyboard.insertText(" 14");
  await hoverWord(page, "triple 14", "triple", "#fr-cm .cm-line");
  const hover = page.locator(".cm-tooltip-hover .fp-hover");
  await expect(hover).toContainText("triple : Int -> Int", { timeout: 15_000 });
  await expect(hover).toContainText("Triples an integer.");
  await page.mouse.move(0, 0);

  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("42 : Int", { timeout: 20_000 });

  // Colon command completion offers `:backend`.
  await page.keyboard.insertText(":ba");
  await page.keyboard.press("Tab");
  await expect(popup).toContainText(":backend", { timeout: 15_000 });
  await page.keyboard.press("Escape");
  await expect(popup).toBeHidden();
});

test("Enter submits an exact REPL command even when its completion has opened", async ({ page }) => {
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
  await page.locator("#fr-cm .cm-content").click();
  await page.keyboard.insertText(":stack");
  await expect(page.locator("#fr-cm .cm-tooltip-autocomplete [aria-selected=true]")).toContainText(":stack", { timeout: 15_000 });
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell")).toContainText(":stack", { timeout: 20_000 });
});

test("an error with a safe fix shows its diff and evaluates when applied, while unsafe fixes stay hints", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  const ambigRecord =
    "if true then { let mut a = 0; ignore a; if true then { a = 1 } else ({ a = 2 }) } else ({ a = 3 })";
  const fixedRecord =
    "if true then { let mut a = 0; ignore a; if true then ({ a = 1 }) else ({ a = 2 }) } else ({ a = 3 })";
  await submitRepl(page, ambigRecord);
  const errCell = page.locator(".fr-cell").nth(0);
  await expect(errCell).toContainText("FLICK-T074", { timeout: 20_000 });
  await expect(errCell.locator(".fr-fix-diff")).toContainText(`- ${ambigRecord}`);
  await expect(errCell.locator(".fr-fix-diff")).toContainText(`+ ${fixedRecord}`);

  await errCell.getByRole("button", { name: "Apply safe :fix & run", exact: true }).click();
  await expect(page.locator(".fr-cell").nth(1)).toContainText("{ a = 1 } : { a : Int }", {
    timeout: 20_000,
  });
  await expect(page.locator("#fr-cm .cm-content")).toBeFocused();

  // Unsafe typo suggestion renders as a hint without an auto-apply button.
  await submitRepl(page, "let total = 10");
  await expect(page.locator(".fr-cell").nth(2)).toContainText("Added to the session", { timeout: 20_000 });
  await submitRepl(page, "totl + 1");
  const typoCell = page.locator(".fr-cell").nth(3);
  await expect(typoCell).toContainText("FLICK-T001", { timeout: 20_000 });
  await expect(typoCell.locator(".fr-fix-hint")).toContainText("total");
  await expect(typoCell.getByRole("button", { name: "Apply safe :fix & run", exact: true })).toHaveCount(0);
});

test("Stop interrupts an endless phrase and preserves earlier session bindings", async ({ page }) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await submitRepl(page, `${SLOW_LOOP_SETUP}\nlet survivor = 41`);
  await expect(page.locator(".fr-cell").nth(0)).toContainText("Added to the session", { timeout: 20_000 });

  await submitRepl(page, SLOW_LOOP);
  const stopBtn = page.locator("#fr-stop-btn");
  await expect(stopBtn).toBeEnabled({ timeout: 15_000 });
  await expect(page.locator(".fr-pending")).toBeVisible();

  await stopBtn.click();
  await expect(stopBtn).toBeDisabled({ timeout: 20_000 });
  await expect(page.locator(".fr-cell").nth(1)).toContainText(/Interrupted\.|fault/i, { timeout: 20_000 });
  await expect(page.locator("#fr-cm .cm-content")).toBeFocused();

  await submitRepl(page, "survivor + 1");
  await expect(page.locator(".fr-cell").nth(2)).toContainText("42 : Int", { timeout: 20_000 });
});

test("a phrase past a sandbox limit stops by itself and leaves the session as it was", async ({ page }) => {
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
  const cell = page.locator(".fr-cell");

  await submitRepl(page, "let survivor = 41");
  await expect(cell.nth(0)).toContainText("Added to the session", { timeout: 20_000 });
  await submitRepl(page, "let grow xs = if List.is_empty xs then 0 else grow (xs ++ xs)");
  await expect(cell.nth(1)).toContainText("Added to the session", { timeout: 20_000 });

  // Endless, and one that doubles a list until the heap is full: nobody presses Stop.
  for (const [index, phrase, limit] of [
    [2, "while true do ()", /sandbox limit: .*(fuel|wall|time)/i],
    [3, "grow [1, 2, 3, 4]", /sandbox limit: .*heap/i],
  ] as const) {
    await submitRepl(page, phrase);
    await expect(cell.nth(index)).toContainText(limit, { timeout: 30_000 });
    await expect(page.locator("#fr-stop-btn")).toBeDisabled();
  }

  await submitRepl(page, "survivor + 1");
  await expect(cell.nth(4)).toContainText("42 : Int", { timeout: 20_000 });
});

test(":backend js and :backend vm transfer declarations and plain-data let! bindings seamlessly", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await submitRepl(page, "let sq x = x * x");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("Added to the session", { timeout: 20_000 });

  await submitRepl(page, "let! base = 3 + 4");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("bound base", { timeout: 20_000 });

  await submitRepl(page, "sq base");
  await expect(page.locator(".fr-cell").nth(2).locator(".fr-cell-engine")).toHaveText("vm", {
    timeout: 20_000,
  });
  await expect(page.locator(".fr-cell").nth(2)).toContainText("49 : Int");

  await submitRepl(page, ":backend js");
  await expect(page.locator(".fr-cell").nth(3)).toContainText("Switched backend to js", {
    timeout: 30_000,
  });
  await expect(page.locator(".fr-cell").nth(3)).toContainText("restored: base");
  await expect(page.getByRole("button", { name: "JS", exact: true })).toHaveAttribute(
    "aria-pressed",
    "true",
  );

  await submitRepl(page, "sq base");
  await expect(page.locator(".fr-cell").nth(4).locator(".fr-cell-engine")).toHaveText("js", {
    timeout: 30_000,
  });
  await expect(page.locator(".fr-cell").nth(4)).toContainText("49 : Int");

  await submitRepl(page, ":backend vm");
  await expect(page.locator(".fr-cell").nth(5)).toContainText("Switched backend to vm", {
    timeout: 30_000,
  });
  await expect(page.getByRole("button", { name: "VM", exact: true })).toHaveAttribute(
    "aria-pressed",
    "true",
  );

  await submitRepl(page, "sq base");
  await expect(page.locator(".fr-cell").nth(6).locator(".fr-cell-engine")).toHaveText("vm", {
    timeout: 20_000,
  });
  await expect(page.locator(".fr-cell").nth(6)).toContainText("49 : Int");
});

test(":image save and :image load survive a page reload, and opening a share link gates let! effects", async ({
  browser,
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  // `Ref` is a module of `std` that its prelude does not bring
  await submitRepl(page, "import Ref");
  await expect(page.locator(".fr-cell").nth(0)).not.toHaveClass(/fr-cell-err/, { timeout: 20_000 });

  await submitRepl(page, "let inc x = x + 1");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("Added to the session", { timeout: 20_000 });

  await submitRepl(page, "let! box = Ref.make 15");
  await expect(page.locator(".fr-cell").nth(2)).toContainText("bound box", { timeout: 20_000 });

  await submitRepl(page, ":image save snap");
  await expect(page.locator(".fr-cell").nth(3)).toContainText('Saved image "snap"', { timeout: 20_000 });

  await submitRepl(page, "Ref.update box (+ 100)");
  await expect(page.locator(".fr-cell").nth(4)).toContainText("() : Unit", { timeout: 20_000 });

  await page.reload();
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
  const countAfterReload = await page.locator(".fr-cell").count();

  await submitRepl(page, ":image load snap");
  await expect(page.locator(".fr-cell").nth(countAfterReload)).toContainText('Loaded image "snap"', {
    timeout: 20_000,
  });

  await submitRepl(page, "inc (Ref.get box)");
  await expect(page.locator(".fr-cell").nth(countAfterReload + 1)).toContainText("16 : Int", {
    timeout: 20_000,
  });

  // Share link replays pure declarations/expressions in a fresh browser context while keeping `let!` gated.
  await page.locator("#fr-share-btn").click();
  await expect.poll(() => new URL(page.url()).hash.startsWith("#session="), { timeout: 10_000 }).toBe(true);
  const sharedUrl = page.url();

  const recipientContext = await browser.newContext();
  try {
    const recipient = await recipientContext.newPage();
    await recipient.setViewportSize({ width: 1440, height: 900 });
    await recipient.goto(sharedUrl);
    await expect(recipient.locator(".fr-status")).toContainText("Shared session loaded", {
      timeout: 60_000,
    });
    await expect(recipient.locator(".fr-cell").nth(1)).toContainText("Added to the session");
    const pending = recipient.locator(".fr-cell").nth(2);
    await expect(pending.getByRole("button", { name: "Run", exact: true })).toBeVisible();
    await submitRepl(recipient, "inc 41");
    await expect(recipient.locator(".fr-cell").last()).toContainText("42 : Int", { timeout: 20_000 });
  } finally {
    await recipientContext.close();
  }
});

test("Stop belongs to a phrase sent right after a stop", async ({ page }) => {
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
  await submitRepl(page, SLOW_LOOP_SETUP);
  await expect(page.locator(".fr-cell").nth(0)).toContainText("Added to the session", { timeout: 20_000 });
  await submitRepl(page, SLOW_LOOP);
  const stopBtn = page.locator("#fr-stop-btn");
  await expect(stopBtn).toBeEnabled({ timeout: 15_000 });

  // Send the next phrase in the moment the button goes off, faster than a person can.
  await page.keyboard.insertText(SLOW_LOOP);
  await page.evaluate(() => {
    const button = document.querySelector<HTMLButtonElement>("#fr-stop-btn");
    const editor = document.querySelector<HTMLElement>("#fr-cm .cm-content");
    if (button === null || editor === null) throw new Error("no REPL");
    const observer = new MutationObserver(() => {
      if (!button.disabled) return;
      observer.disconnect();
      editor.focus();
      editor.dispatchEvent(new KeyboardEvent("keydown", { key: "Enter", keyCode: 13, bubbles: true, cancelable: true }));
    });
    observer.observe(button, { attributes: true, attributeFilter: ["disabled"] });
  });
  await page.keyboard.press("Control+c");
  await expect(page.locator(".fr-cell")).toHaveCount(2, { timeout: 20_000 });

  // The interrupt gives up on a phrase after half a second.
  await page.waitForTimeout(1_000);
  await expect(stopBtn).toBeEnabled();
  await expect(page.locator(".fr-pending")).toBeVisible();
  await stopBtn.click();
  await expect(stopBtn).toBeDisabled({ timeout: 20_000 });
});

test("the REPL exposes a polite log region, returns focus, supports keyboard history/completion/Stop/Reset, and reports zero axe violations", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  // 1. Transcript is a labelled polite ARIA log region that announces live cell additions.
  const log = page.getByRole("log", { name: "REPL session log" });
  await expect(log).toBeVisible();
  await expect(log).toHaveAttribute("aria-live", "polite");
  await page.evaluate(() => {
    const target = document.getElementById("fr-transcript");
    const announced: Array<string> = [];
    if (target !== null) {
      new MutationObserver((records) => {
        for (const r of records) {
          for (const added of r.addedNodes) {
            if (added instanceof HTMLElement) announced.push(added.textContent ?? "");
          }
        }
      }).observe(target, { childList: true, subtree: true });
    }
    Reflect.set(window, "__replLogAnnouncements", announced);
  });

  // 2. Pure keyboard path: focus starts in editor, submit keeps focus, Up/Down walks history, Tab completes.
  const editor = page.locator("#fr-cm .cm-content");
  await expect(editor).toBeFocused();

  await page.keyboard.insertText("let k = 20");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("Added to the session", { timeout: 20_000 });
  await expect(editor).toBeFocused();

  await page.keyboard.insertText("k + 1");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("21 : Int", { timeout: 20_000 });
  await expect(editor).toBeFocused();

  expect(
    await page.evaluate(() => {
      const items = Reflect.get(window, "__replLogAnnouncements") as Array<string>;
      return items.some((t) => t.includes("21 : Int"));
    }),
  ).toBe(true);

  // History navigation preserves draft.
  await page.keyboard.insertText("99");
  await page.keyboard.press("ArrowUp");
  await expect(editor).toHaveText("k + 1");
  await page.keyboard.press("ArrowUp");
  await expect(editor).toHaveText("let k = 20");
  await page.keyboard.press("ArrowDown");
  await expect(editor).toHaveText("k + 1");
  await page.keyboard.press("ArrowDown");
  await expect(editor).toHaveText("99");

  // Keyboard completion via Tab.
  await page.keyboard.press("ControlOrMeta+a");
  await page.keyboard.press("Backspace");
  await page.keyboard.insertText("List.fil");
  await page.keyboard.press("Tab");
  await expect(page.locator("#fr-cm .cm-tooltip-autocomplete")).toContainText("filter", { timeout: 15_000 });
  await page.keyboard.press("Tab");
  await expect(editor).toHaveText("List.filter");
  await page.keyboard.insertText(" (> 1) [1, 2, 3, 4, 5, 6]");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(2).locator(".fr-fold-btn")).toBeVisible({ timeout: 20_000 });
  await expect(editor).toBeFocused();

  // Keyboard Stop via Ctrl-C and Escape on endless loops, preserving `k`.
  await page.keyboard.insertText(SLOW_LOOP_SETUP);
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(3)).toContainText("Added to the session", { timeout: 20_000 });
  await page.keyboard.insertText(SLOW_LOOP);
  await page.keyboard.press("Enter");
  await expect(page.locator("#fr-stop-btn")).toBeEnabled({ timeout: 15_000 });
  await page.keyboard.press("Control+c");
  await expect(page.locator("#fr-stop-btn")).toBeDisabled({ timeout: 20_000 });
  await expect(editor).toBeFocused();

  await page.keyboard.insertText(SLOW_LOOP);
  await page.keyboard.press("Enter");
  await expect(page.locator("#fr-stop-btn")).toBeEnabled({ timeout: 15_000 });
  await page.keyboard.press("Escape");
  await expect(page.locator("#fr-stop-btn")).toBeDisabled({ timeout: 20_000 });
  await expect(editor).toBeFocused();

  await page.keyboard.insertText("k * 2");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(6)).toContainText("40 : Int", { timeout: 20_000 });

  // Accessibility scan across populated cells (foldable value, diagnostic with fix, :bc, Connect REPLs) in dark and light themes.
  await page.keyboard.insertText(
    "if true then { let mut a = 0; ignore a; if true then { a = 1 } else ({ a = 2 }) } else ({ a = 3 })",
  );
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(7)).toContainText("FLICK-T074", { timeout: 20_000 });

  await page.keyboard.insertText(":bc k + 1");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(8).locator(".fr-bc-station")).toBeVisible({ timeout: 20_000 });

  await page.locator("#fr-peer-toggle").click();
  await expect(page.locator("#fr-peer-panel")).toBeVisible();

  for (const theme of ["light", "dark"] as const) {
    await page.evaluate((t) => {
      localStorage.setItem("starlight-theme", t);
      document.documentElement.dataset.theme = t;
    }, theme);
    expect(await scanAccessibility(page), `en ${theme} a11y violations`).toEqual([]);
  }

  await page.locator("#fr-peer-toggle").click();
  await editor.click();

  // Keyboard navigation from empty editor via Shift+Tab reaches Reset and returns focus to input.
  for (let i = 0; i < 60; i++) {
    if (await page.locator("#fr-reset-btn").evaluate((el) => document.activeElement === el)) break;
    await page.keyboard.press("Shift+Tab");
  }
  await expect(page.locator("#fr-reset-btn")).toBeFocused();
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-welcome")).toBeVisible({ timeout: 20_000 });
  await expect(editor).toBeFocused();

  // Russian locale also passes the accessibility scan with zero violations.
  await page.goto("/ru/repl/");
  await expect(page.locator(".fr-status")).toContainText("Готов", { timeout: 60_000 });
  expect(await scanAccessibility(page), "ru a11y violations").toEqual([]);
});

test(":alloc, :time, :search, :ls, :ir, and unknown colon commands never fall through to the parser", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  // Exact scenario from bug report: let test = 10 - 10, then :alloc and :alloc test.
  await submitRepl(page, "let test = 10 - 10");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("Added to the session", { timeout: 20_000 });

  await submitRepl(page, ":alloc");
  const allocUsage = page.locator(".fr-cell").nth(1);
  await expect(allocUsage).toContainText("usage: :alloc [--check-leaks] <expr>", { timeout: 20_000 });
  await expect(allocUsage).not.toContainText("FLICK-S007");

  await submitRepl(page, ":alloc test");
  const allocTest = page.locator(".fr-cell").nth(2);
  await expect(allocTest.locator(".fr-inspect")).toContainText("0 : Int", { timeout: 20_000 });
  await expect(allocTest.locator(".fr-inspect")).toContainText("allocations: 0");
  await expect(allocTest).not.toContainText("FLICK-S007");

  await submitRepl(page, ":alloc --check-leaks [1, 2, 3]");
  const allocList = page.locator(".fr-cell").nth(3);
  await expect(allocList.locator(".fr-inspect")).toContainText("[1, 2, 3] : List Int", { timeout: 20_000 });
  await expect(allocList.locator(".fr-inspect")).toContainText("leaks: 0 (ok)");

  await submitRepl(page, ":time --runs 2 test");
  const timeCell = page.locator(".fr-cell").nth(4);
  await expect(timeCell.locator(".fr-inspect")).toContainText("0 : Int", { timeout: 20_000 });
  await expect(timeCell.locator(".fr-inspect")).toContainText("runs: 2 | median:");

  await submitRepl(page, ":ls test");
  await expect(page.locator(".fr-cell").nth(5).locator(".fr-inspect")).toContainText("test", {
    timeout: 20_000,
  });

  await submitRepl(page, ":search Int -> Int");
  await expect(page.locator(".fr-cell").nth(6).locator(".fr-inspect")).toContainText("Int", {
    timeout: 20_000,
  });

  await submitRepl(page, ":ir test + 1");
  await expect(page.locator(".fr-cell").nth(7).locator(".fr-inspect")).toContainText("session code", {
    timeout: 20_000,
  });

  await submitRepl(page, ":backend");
  await expect(page.locator(".fr-cell").nth(8)).toContainText("Active backend: vm", { timeout: 20_000 });

  await submitRepl(page, ":load foo.fl");
  const cliOnlyCell = page.locator(".fr-cell").nth(9);
  await expect(cliOnlyCell).toContainText("only available in the terminal REPL", { timeout: 20_000 });
  await expect(cliOnlyCell).not.toContainText("FLICK-S007");

  await submitRepl(page, ":bogus");
  const unknownCell = page.locator(".fr-cell").nth(10);
  await expect(unknownCell).toContainText("unknown command :bogus", { timeout: 20_000 });
  await expect(unknownCell).not.toContainText("FLICK-S007");

  // Switching to JS backend reports that :alloc requires VM while :time still runs on JS.
  await submitRepl(page, ":backend js");
  await expect(page.locator(".fr-cell").nth(11)).toContainText("Switched backend to js", {
    timeout: 20_000,
  });

  await submitRepl(page, ":alloc test");
  await expect(page.locator(".fr-cell").nth(12)).toContainText(":backend vm", { timeout: 20_000 });

  await submitRepl(page, ":time test");
  const jsTimeCell = page.locator(".fr-cell").nth(13);
  await expect(jsTimeCell.locator(".fr-inspect")).toContainText("0 : Int", { timeout: 20_000 });
  await expect(jsTimeCell.locator(".fr-inspect")).toContainText("(backend: js)");
});

test("all browser REPL commands and aliases work end-to-end, while typos like :dc and bad args never leak FLICK-S007", async ({
  page,
}) => {
  test.setTimeout(180_000);
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  let cellIndex = 0;
  const run = async (phrase: string) => {
    await submitRepl(page, phrase);
    const cell = page.locator(".fr-cell").nth(cellIndex++);
    await expect(cell).toBeVisible({ timeout: 25_000 });
    return cell;
  };

  // Seed declarations matching the Birds example (record + function + doc comment).
  await expect(await run("type alias Bird = { name : String; seen : Int }")).toContainText(
    "Added to the session",
    { timeout: 25_000 },
  );
  await expect(
    await run('/// Describes a bird sighting.\nlet describe b = b.name ++ ": " ++ show b.seen'),
  ).toContainText("Added to the session", { timeout: 25_000 });
  await expect(await run('describe { name = "test"; seen = 2 }')).toContainText('"test: 2" : String', {
    timeout: 25_000,
  });

  // :help, :h, :?
  for (const helpCmd of [":help", ":h", ":?"]) {
    const cell = await run(helpCmd);
    await expect(cell.locator(".fr-help")).toContainText("Flick web REPL commands:", { timeout: 15_000 });
  }

  // :t and :type
  await expect((await run(':t describe { name = "test"; seen = 2 }')).locator(".fr-inspect")).toHaveText(
    "String",
    { timeout: 20_000 },
  );
  await expect((await run(":type 1 + 2")).locator(".fr-inspect")).toHaveText("Int", { timeout: 20_000 });

  // :k and :kind
  await expect((await run(":k Option")).locator(".fr-inspect")).toHaveText("Type -> Type", {
    timeout: 20_000,
  });
  await expect((await run(":kind Result")).locator(".fr-inspect")).toHaveText("Type -> Type -> Type", {
    timeout: 20_000,
  });

  // :i and :info
  await expect((await run(":i describe")).locator(".fr-inspect")).toContainText("describe :", {
    timeout: 20_000,
  });
  await expect((await run(":info Bird")).locator(".fr-inspect")).toContainText("Bird", { timeout: 20_000 });

  // :browse and :b (session and module)
  await expect((await run(":browse")).locator(".fr-inspect")).toContainText("describe", { timeout: 20_000 });
  await expect((await run(":b")).locator(".fr-inspect")).toContainText("describe", { timeout: 20_000 });
  await expect((await run(":browse List")).locator(".fr-inspect")).toContainText("map :", {
    timeout: 20_000,
  });
  await expect((await run(":b List")).locator(".fr-inspect")).toContainText("map :", { timeout: 20_000 });

  // :doc
  const docCell = await run(":doc describe");
  await expect(docCell.locator(".fr-doc-body")).toContainText("Describes a bird sighting.", {
    timeout: 20_000,
  });

  // :bc and :bytecode (including --all --release --debug flags on record call)
  const bcCell = await run(':bc describe { name="test"; seen=2 }');
  await expect(bcCell.locator(".fr-bc-station")).toContainText("ENGINE VM", { timeout: 25_000 });
  const bytecodeCell = await run(':bytecode --release --all describe { name = "test"; seen = 2 }');
  await expect(bytecodeCell.locator(".fr-bc-profile")).toHaveText("RELEASE", { timeout: 25_000 });

  // :fix (unsafe-only fix must display readable report, not empty output)
  await expect(await run("describ")).toContainText("FLICK-T001", { timeout: 20_000 });
  const unsafeFixCell = await run(":fix");
  await expect(unsafeFixCell.locator(".fr-inspect")).toContainText("no safe fixes", { timeout: 20_000 });

  // :fix (preview) and :fix! (apply immediately) on a safe-fixable error
  await expect(
    await run(
      "if true then { let mut a = 0; ignore a; if true then { a = 1 } else ({ a = 2 }) } else ({ a = 3 })",
    ),
  ).toContainText("FLICK-T074", {
    timeout: 20_000,
  });
  const fixPreviewCell = await run(":fix");
  await expect(fixPreviewCell.locator(".fr-fix-diff")).toContainText(
    "+ if true then { let mut a = 0; ignore a; if true then ({ a = 1 }) else ({ a = 2 }) } else ({ a = 3 })",
    { timeout: 20_000 },
  );
  const fixBangCell = await run(":fix!");
  await expect(fixBangCell).toContainText("{ a = 1 } : { a : Int }", { timeout: 25_000 });

  // :handle (single-line and multi-line)
  await expect(await run("effect Ask =\n  ask : Unit ->{} Int")).toContainText("Added to the session", {
    timeout: 25_000,
  });
  await expect(await run(":handle (try _ () with | Ask.ask () -> 42)")).toContainText("handling Ask", {
    timeout: 25_000,
  });
  await expect(await run("Ask.ask ()")).toContainText("42 : Int", { timeout: 25_000 });

  // :provide
  await expect(await run("service Cfg =\n  port : Unit ->{} Int")).toContainText("Added to the session", {
    timeout: 25_000,
  });
  await expect(await run(":provide Layer.succeed Cfg { port = fun () -> 8080 }")).toContainText(
    "provided Cfg",
    { timeout: 25_000 },
  );
  await expect(await run("Cfg.port ()")).toContainText("8080 : Int", { timeout: 25_000 });

  // :rerun
  await expect(await run(":rerun 3")).toContainText('"test: 2" : String', { timeout: 25_000 });

  // :image save / list / load
  await expect(await run(":image save cmd_snap")).toContainText('Saved image "cmd_snap"', {
    timeout: 25_000,
  });
  await expect((await run(":image list")).locator(".fr-inspect")).toContainText("cmd_snap", {
    timeout: 20_000,
  });
  await expect(await run(":image load cmd_snap")).toContainText('Loaded image "cmd_snap"', {
    timeout: 25_000,
  });

  // :backend (query, switch to js, query, switch back to vm)
  await expect(await run(":backend")).toContainText("Active backend: vm", { timeout: 15_000 });
  await expect(await run(":backend js")).toContainText("Switched backend to js", { timeout: 30_000 });
  await expect(await run(":backend")).toContainText("Active backend: js", { timeout: 15_000 });
  await expect(await run(":backend vm")).toContainText("Switched backend to vm", { timeout: 30_000 });

  // Typo `:dc` must NOT highlight as a valid command and must suggest `:bc` / `:doc` instead of FLICK-S007.
  const editor = page.locator("#fr-cm .cm-content");
  await editor.click();
  await page.keyboard.insertText(':dc describe { name="test"; seen=2 }');
  await expect(page.locator("#fr-cm .fr-token-cmd")).toHaveCount(0);
  await page.keyboard.press("Enter");
  const dcCell = page.locator(".fr-cell").nth(cellIndex++);
  await expect(dcCell).toContainText("unknown command", { timeout: 15_000 });
  await expect(dcCell).toContainText(":bc");
  await expect(dcCell).toContainText(":doc");
  await expect(dcCell).not.toContainText("FLICK-S007");
  await expect(dcCell.locator(".fr-cell-code .fr-token-cmd")).toHaveCount(0);

  // CLI-only commands give a clear terminal-only notice instead of FLICK-S007.
  const loadCell = await run(":load demo.fl");
  await expect(loadCell).toContainText("only available in the terminal REPL", { timeout: 15_000 });
  await expect(loadCell).not.toContainText("FLICK-S007");

  // Missing/invalid args for commands give usage/error messages, never FLICK-S007.
  for (const [badCmd, expectedText] of [
    [":t", "usage: :t <expr>"],
    [":type", "usage: :t <expr>"],
    [":k", "usage: :k <type>"],
    [":kind", "usage: :k <type>"],
    [":i", "usage: :i <name>"],
    [":info", "usage: :i <name>"],
    [":doc", "usage: :doc <name>"],
    [":search", "usage: :search"],
    [":ir", "usage: :ir"],
    [":bc", "usage: :bc"],
    [":bytecode", "usage: :bc"],
    [":alloc", "usage: :alloc"],
    [":time", "usage: :time"],
    [":handle", "usage: :handle <expr>"],
    [":provide", "usage: :provide <expr>"],
    [":image", "usage: :image"],
    [":rerun", "usage: :rerun"],
    [":backend go", "only available in the terminal REPL"],
    [":backend foo", "unknown backend foo"],
  ] as const) {
    const cell = await run(badCmd);
    await expect(cell).toContainText(expectedText, { timeout: 15_000 });
    await expect(cell).not.toContainText("FLICK-S007");
  }

  // Tab completion on `:` only offers browser-supported commands (never CLI-only `:load` / `:quit`).
  await editor.click();
  await page.keyboard.insertText(":");
  await page.keyboard.press("Tab");
  const popup = page.locator("#fr-cm .cm-tooltip-autocomplete");
  await expect(popup).toBeVisible({ timeout: 15_000 });
  const popupText = await popup.textContent();
  expect(popupText).toContain(":bc");
  expect(popupText).toContain(":bytecode");
  expect(popupText).toContain(":alloc");
  expect(popupText).toContain(":time");
  expect(popupText).toContain(":search");
  expect(popupText).toContain(":ls");
  expect(popupText).toContain(":ir");
  expect(popupText).toContain(":fix!");
  expect(popupText).not.toContain(":load");
  expect(popupText).not.toContain(":quit");
  await page.keyboard.press("Escape");
  await page.keyboard.press("Backspace");

  // :clear and :reset both clear the transcript cleanly.
  await submitRepl(page, ":clear");
  await expect(page.locator(".fr-welcome")).toBeVisible({ timeout: 20_000 });
  await submitRepl(page, "1 + 1");
  await expect(page.locator(".fr-cell").first()).toContainText("2 : Int", { timeout: 20_000 });
  await submitRepl(page, ":reset");
  await expect(page.locator(".fr-welcome")).toBeVisible({ timeout: 20_000 });
});

test("editing an earlier cell embeds CodeMirror with syntax highlighting, keyboard shortcuts, and a lower Run button", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await submitRepl(page, "1 + 2");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("3 : Int", { timeout: 20_000 });

  await submitRepl(page, 'let! () =\n  let birds = [{ name = "sparrow"; seen = 3 }]\n  ()');
  await expect(page.locator(".fr-cell").nth(1)).toBeVisible({ timeout: 20_000 });

  // Open inline CodeMirror editor on the multiline cell.
  await page.locator(".fr-cell").nth(1).locator(".fr-cell-input-btn").click();
  const cellEditor = page.locator("#fr-cell-edit-cm .cm-content");
  await expect(cellEditor).toBeVisible({ timeout: 15_000 });
  await expect(cellEditor).toBeFocused();
  await expect(page.locator("#fr-cell-edit-fallback")).toBeHidden();
  // Syntax highlighting tokens are active inside the inline CodeMirror editor.
  expect(await page.locator("#fr-cell-edit-cm [class*='fp-token-'], #fr-cell-edit-cm [class*='fp-ide-']").count()).toBeGreaterThan(0);

  // The Run as new phrase button sits clearly below the inline editor.
  const editorBox = await page.locator(".fr-cell-editor").boundingBox();
  const runBtnBox = await page.locator(".fr-cell-run-btn").boundingBox();
  if (editorBox === null || runBtnBox === null) throw new Error("missing inline cell editor or Run button");
  expect(runBtnBox.y - (editorBox.y + editorBox.height)).toBeGreaterThanOrEqual(16);

  // Pressing Enter in a multiline inline cell inserts a newline instead of prematurely submitting.
  const linesBefore = await page.locator("#fr-cell-edit-cm .cm-line").count();
  await page.keyboard.press("Enter");
  await expect(page.locator("#fr-cell-edit-cm .cm-line")).toHaveCount(linesBefore + 1);

  // Zero axe accessibility violations while the inline editor is open (light & dark).
  for (const theme of ["light", "dark"] as const) {
    await page.evaluate((t) => {
      localStorage.setItem("starlight-theme", t);
      document.documentElement.dataset.theme = t;
    }, theme);
    expect(await scanAccessibility(page), `inline cell editor ${theme} a11y`).toEqual([]);
  }

  // Pressing Escape cancels editing and returns focus to the main prompt.
  await cellEditor.click();
  await page.keyboard.press("Escape");
  await expect(page.locator("#fr-cell-edit-cm")).toHaveCount(0);
  await expect(page.locator("#fr-cm .cm-content")).toBeFocused();

  // Edit single-line cell [1] and submit via button click.
  await page.locator(".fr-cell").nth(0).locator(".fr-cell-input-btn").click();
  await expect(cellEditor).toBeVisible({ timeout: 15_000 });
  await expect(cellEditor).toBeFocused();
  await page.keyboard.press("ControlOrMeta+a");
  await page.keyboard.insertText("20 + 22");
  await page.locator(".fr-cell-run-btn").click();
  await expect(page.locator("#fr-cell-edit-cm")).toHaveCount(0);
  await expect(page.locator(".fr-cell").nth(2)).toContainText("42 : Int", { timeout: 20_000 });

  // Edit cell [1] again and submit via Ctrl/Meta+Enter.
  await page.locator(".fr-cell").nth(0).locator(".fr-cell-input-btn").click();
  await expect(cellEditor).toBeVisible({ timeout: 15_000 });
  await page.keyboard.press("ControlOrMeta+a");
  await page.keyboard.insertText("6 * 7");
  await page.keyboard.press("ControlOrMeta+Enter");
  await expect(page.locator("#fr-cell-edit-cm")).toHaveCount(0);
  await expect(page.locator(".fr-cell").nth(3)).toContainText("42 : Int", { timeout: 20_000 });
});

test("REPL signature help follows the active argument without running the phrase", async ({ page }) => {
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
  await submitRepl(page, "let join x n = x ++ show (n + 1)");
  await expect(page.locator(".fr-cell").first()).toContainText("Added to the session", { timeout: 20_000 });
  await page.locator("#fr-cm .cm-content").click();
  const active = page.locator("#fr-cm .fp-ide-signature strong");
  await page.keyboard.insertText("join ");
  await expect(active).toHaveText("String");
  await page.keyboard.insertText('"🐝" ');
  await expect(active).toHaveText("Int");
  await page.keyboard.press("Home");
  await expect(active).toHaveCount(0);
  await expect(page.locator(".fr-cell")).toHaveCount(1);
});

for (const [prefix, readyWord, busyWord, widths] of [
  ["", "Ready", "Running", [880, 912, 952, 1020, 1440]],
  ["ru/", "Готов", "Выполняется", [940, 952, 1020, 1080, 1440]],
] as const) {
  test(`submitting phrases keeps the REPL toolbar height and earlier cell opacity steady (${prefix || "en"})`, async ({
    page,
  }) => {
    await page.setViewportSize({ width: widths[0], height: 900 });
    await page.goto(`/${prefix}repl/`);
    await expect(page.locator(".fr-status")).toContainText(readyWord, { timeout: 60_000 });

    await submitRepl(page, SLOW_LOOP_SETUP);
    await expect(page.locator(".fr-cell")).toHaveCount(1, { timeout: 20_000 });
    await expect(page.locator(".fr-status")).toContainText(readyWord, { timeout: 20_000 });

    let expectedCells = 1;
    for (const width of widths) {
      await page.setViewportSize({ width, height: 900 });
      await page.evaluate((busy) => {
        const root = document.querySelector(".fr");
        const toolbar = document.querySelector(".fr-toolbar");
        const transcript = document.querySelector(".fr-transcript");
        const backends = document.querySelector(".fr-backends");
        const packages = document.querySelector(".fr-packages");
        const cellBtn = document.querySelector(".fr-cell .fr-cell-input-btn");
        if (!root || !toolbar || !transcript || !backends || !packages || !cellBtn) {
          throw new Error("missing REPL layout nodes");
        }
        const samples: Array<{
          toolbarH: number;
          transcriptY: number;
          backendsY: number;
          packagesY: number;
          cellOpacity: number;
          busy: boolean;
        }> = [];
        const record = () => {
          const status = document.querySelector(".fr-status")?.textContent ?? "";
          samples.push({
            toolbarH: toolbar.getBoundingClientRect().height,
            transcriptY: transcript.getBoundingClientRect().top,
            backendsY: backends.getBoundingClientRect().top,
            packagesY: packages.getBoundingClientRect().top,
            cellOpacity: Number(getComputedStyle(cellBtn).opacity),
            busy: status.includes(busy),
          });
        };
        record();
        const mo = new MutationObserver(record);
        mo.observe(root, { childList: true, subtree: true, characterData: true, attributes: true });
        (window as unknown as Record<string, unknown>).__replStability = { samples, mo };
      }, busyWord);

      expectedCells += 1;
      await submitRepl(page, "2 + 10000");
      await expect(page.locator(".fr-cell")).toHaveCount(expectedCells, { timeout: 20_000 });
      await expect(page.locator(".fr-status")).toContainText(readyWord, { timeout: 20_000 });

      const samples = await page.evaluate(() => {
        const state = (
          window as unknown as Record<
            string,
            {
              samples: Array<{
                toolbarH: number;
                transcriptY: number;
                backendsY: number;
                packagesY: number;
                cellOpacity: number;
                busy: boolean;
              }>;
              mo: MutationObserver;
            }
          >
        ).__replStability;
        state.mo.disconnect();
        return state.samples;
      });

      const span = (values: number[]) => Math.max(...values) - Math.min(...values);
      expect(samples.some((s) => s.busy), `observed busy state at ${width}px`).toBe(true);
      expect(span(samples.map((s) => s.toolbarH)), `toolbar height jump at ${width}px`).toBeLessThanOrEqual(1);
      expect(span(samples.map((s) => s.transcriptY)), `transcript y jump at ${width}px`).toBeLessThanOrEqual(1);
      expect(span(samples.map((s) => s.backendsY)), `backends row jump at ${width}px`).toBeLessThanOrEqual(1);
      expect(span(samples.map((s) => s.packagesY)), `packages row jump at ${width}px`).toBeLessThanOrEqual(1);
      expect(Math.min(...samples.map((s) => s.cellOpacity)), `earlier cell dimmed at ${width}px`).toBe(1);
    }

    // Even during a sustained run (>120ms), toolbar height and earlier cell opacity stay steady while Stop lights up.
    await page.setViewportSize({ width: widths[1], height: 900 });
    const idleBox = await page.locator(".fr-toolbar").boundingBox();
    const idleTranscript = await page.locator(".fr-transcript").boundingBox();
    if (idleBox === null || idleTranscript === null) throw new Error("missing idle geometry");

    await submitRepl(page, SLOW_LOOP);
    const stopBtn = page.locator("#fr-stop-btn");
    await expect(stopBtn).toBeEnabled({ timeout: 15_000 });
    await page.waitForTimeout(200);

    const runningBox = await page.locator(".fr-toolbar").boundingBox();
    const runningTranscript = await page.locator(".fr-transcript").boundingBox();
    if (runningBox === null || runningTranscript === null) throw new Error("missing running geometry");
    expect(Math.abs(runningBox.height - idleBox.height)).toBeLessThanOrEqual(1);
    expect(Math.abs(runningTranscript.y - idleTranscript.y)).toBeLessThanOrEqual(1);

    const runningStyles = await page.evaluate(() => {
      const cellBtn = document.querySelector(".fr-cell .fr-cell-input-btn");
      const stop = document.querySelector("#fr-stop-btn");
      const runBtn = document.querySelector("#fr-run-btn");
      return {
        cellDisabled: cellBtn instanceof HTMLButtonElement ? cellBtn.disabled : false,
        cellOpacity: cellBtn ? Number(getComputedStyle(cellBtn).opacity) : -1,
        stopOpacity: stop ? Number(getComputedStyle(stop).opacity) : -1,
        runOpacity: runBtn ? Number(getComputedStyle(runBtn).opacity) : -1,
      };
    });
    expect(runningStyles.cellDisabled).toBe(true);
    expect(runningStyles.cellOpacity).toBe(1);
    expect(runningStyles.stopOpacity).toBe(1);
    expect(runningStyles.runOpacity).toBeLessThan(1);

    await stopBtn.click();
    await expect(stopBtn).toBeDisabled({ timeout: 20_000 });
  });
}
