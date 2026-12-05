import { expect, test, type Locator, type Page } from "@playwright/test";

const submitRepl = async (page: Page, source: string): Promise<void> => {
  const content = page.locator("#fr-cm .cm-content");
  await content.click();
  await page.keyboard.insertText(source);
  await page.keyboard.press("Enter");
};

/** Submits `source` and returns its cell, the transcript's `index`th. */
const cellOf = async (page: Page, index: number, source: string): Promise<Locator> => {
  await submitRepl(page, source);
  const cell = page.locator(".fr-cell").nth(index);
  await expect(cell).toBeVisible({ timeout: 30_000 });
  return cell;
};

test("breakpoints stop a phrase on the VM, the prompt shows where, and the paused frame answers phrases", async ({
  page,
}) => {
  test.setTimeout(180_000);
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
  const prompt = page.locator(".fr-prompt-glyph");
  let index = 0;
  const run = (source: string): Promise<Locator> => cellOf(page, index++, source);

  await expect(await run("let rec fact n = if n <= 1 then 1 else n * fact (n - 1)")).toContainText(
    "Added to the session",
    { timeout: 30_000 },
  );
  await expect(await run(":break fact")).toContainText("breakpoint 1 at Repl.P1.fact");

  const stop = await run("fact 3");
  await expect(stop).toContainText("stopped at breakpoint 1 in Repl.P1.fact (<repl:1>:1)");
  await expect(stop).toContainText("n = 3");
  await expect(prompt).toHaveText("λ[Repl.P1.fact:1]>");

  await expect(await run(":continue")).toContainText("n = 2");
  await expect(await run("n * 10")).toContainText("20 : Int");
  const stack = await run(":stack");
  await expect(stack).toContainText(">#0 Repl.P1.fact (<repl:1>:1)");
  await expect(stack).toContainText(" #1 Repl.P1.fact (<repl:1>:1)");
  await expect(await run(":frame 1")).toContainText("n = 3");
  await expect(await run(":locals")).toContainText("n = 3");
  await expect(await run(":breaks")).toContainText("1  at Repl.P1.fact");
  // The paused phrase holds the session: its own value is not ready, and
  // what would change the session waits.
  await expect(await run("it")).toContainText("is still being computed");
  await expect(await run(":handle fun thunk -> thunk ()")).toContainText("a phrase is paused");

  await expect(await run(":delete 1")).toContainText("deleted breakpoint 1");
  await expect(await run(":continue")).toContainText("6 : Int");
  await expect(prompt).toHaveText("λ>");
  await expect(await run("fact 4")).toContainText("24 : Int");

  // :next steps over the calls of a line, :step into them, :finish out.
  await expect(await run("let twice n = fact n + fact n")).toContainText("Added to the session");
  await expect(await run(":break twice")).toContainText(/breakpoint 2 at Repl\.P\d+\.twice/);
  await expect(await run("twice 3")).toContainText(/stopped at breakpoint 2 in Repl\.P\d+\.twice/);
  await expect(await run(":next")).toContainText(/stopped in Repl\.P\d+\.twice/);
  const step = await run(":step");
  await expect(step).toContainText("stopped in Repl.P1.fact");
  await expect(step).toContainText("n = 3");
  const finish = await run(":finish");
  await expect(finish).toContainText(/stopped in Repl\.P\d+\.twice/);
  await expect(finish).toContainText("returned 6");
  await expect(await run(":finish")).toContainText("12 : Int");
  await expect(prompt).toHaveText("λ>");
});

test("break on error stops under a handler, :abort ends the phrase, and the JS engine refuses to debug", async ({
  page,
}) => {
  test.setTimeout(180_000);
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
  const prompt = page.locator(".fr-prompt-glyph");
  let index = 0;
  const run = (source: string): Promise<Locator> => cellOf(page, index++, source);

  await expect(await run("effect Ask =\n  ask : Unit ->{} Int")).toContainText("Added to the session", {
    timeout: 30_000,
  });
  await expect(await run("type error Oops = Oops Int")).toContainText("Added to the session");
  await expect(
    await run("let check () = if Ask.ask () > 0 then Fail.fail (Oops 1) else 0"),
  ).toContainText("Added to the session");
  await expect(await run("let run_check () = try check () with | Ask.ask () -> 42")).toContainText(
    "Added to the session",
  );
  await expect(await run(":break error")).toContainText("breakpoint 1 on a raised error or defect");

  const stop = await run("run_check ()");
  await expect(stop).toContainText("stopped on a raised error");
  await expect(stop).toContainText("under handlers of Repl.P1.Ask.ask");
  await expect(await run(":stack --handlers")).toContainText("handles Repl.P1.Ask.ask");
  await expect(prompt).not.toHaveText("λ>");

  await run(":abort");
  await expect(prompt).toHaveText("λ>");
  await expect(await run(":continue")).toContainText("no phrase is paused");

  await expect(await run(":backend js")).toContainText("Switched backend to js", { timeout: 30_000 });
  await expect(await run(":break check")).toContainText("debugging needs :backend vm");
});
