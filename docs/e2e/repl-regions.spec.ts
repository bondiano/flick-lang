import { expect, test, type Locator, type Page } from "@playwright/test";

const submitRepl = async (page: Page, source: string): Promise<void> => {
  const content = page.locator("#fr-cm .cm-content");
  await content.click();
  await page.keyboard.insertText(source);
  await page.keyboard.press("Enter");
};

const cellOf = async (page: Page, index: number, source: string): Promise<Locator> => {
  await submitRepl(page, source);
  const cell = page.locator(".fr-cell").nth(index);
  await expect(cell).toBeVisible({ timeout: 30_000 });
  return cell;
};

test("the browser VM REPL executes native integer loops, pure closure regions, and redefinitions cleanly", async ({
  page,
}) => {
  test.setTimeout(180_000);
  const errors: Array<string> = [];
  page.on("pageerror", (err) => errors.push(err.message));

  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  let index = 0;
  const run = (source: string): Promise<Locator> => cellOf(page, index++, source);

  // 1. Hot integer while loop (native code, instantiated as browser WebAssembly).
  await expect(
    await run(
      "let sum_mod n =\n  let mut acc = 0\n  let mut i = n\n  while i > 0 do\n    acc = acc + i % 7\n    i = i - 1\n  acc",
    ),
  ).toContainText("Added to the session", { timeout: 30_000 });

  // Sum_{i=1..140000} (i % 7) = 20000 * (0+1+2+3+4+5+6) = 20000 * 21 = 420000
  const loopCell = await run("sum_mod 140000");
  await expect(loopCell.locator(".fr-cell-engine")).toHaveText("vm");
  await expect(loopCell.locator(".fr-value-code")).toHaveText("420000 : Int", { timeout: 30_000 });

  // 2. Higher-order pure state pipeline (pure region in browser WebAssembly).
  await expect(await run("let scale x = x * 2")).toContainText("Added to the session", {
    timeout: 30_000,
  });
  await expect(
    await run("let bind_s m k s =\n  let (a, s1) = m s\n  k a s1"),
  ).toContainText("Added to the session", { timeout: 30_000 });
  await expect(await run("let step_in s = (scale s, s + 1)")).toContainText(
    "Added to the session",
    { timeout: 30_000 },
  );
  await expect(await run("let step_out v s = (v + 1, s)")).toContainText(
    "Added to the session",
    { timeout: 30_000 },
  );
  await expect(
    await run(
      "let run_pipeline n =\n  let step = bind_s step_in step_out\n  let mut i = 0\n  let mut st = 1\n  let mut total = 0\n  while i < n do\n    let (out, next_s) = step st\n    total = total + out\n    st = next_s\n    i = i + 1\n  total",
    ),
  ).toContainText("Added to the session", { timeout: 30_000 });

  // i=0..9, st=1..10: sum (2*st + 1) = 2*55 + 10 = 120
  const pipeV1 = await run("run_pipeline 10");
  await expect(pipeV1.locator(".fr-value-code")).toHaveText("120 : Int", { timeout: 30_000 });

  // 3. Redefine `scale` and add `run_pipeline2` in the live browser REPL session.
  await expect(await run("let scale x = x * 3")).toContainText("Added to the session", {
    timeout: 30_000,
  });
  await expect(
    await run(
      "let run_pipeline2 n =\n  let mut i = 0\n  let mut total = 0\n  while i < n do\n    total = total + scale (i + 1)\n    i = i + 1\n  total",
    ),
  ).toContainText("Added to the session", { timeout: 30_000 });

  // Sum_{k=1..10} (3*k) = 165
  const pipeV2 = await run("run_pipeline2 10");
  await expect(pipeV2.locator(".fr-value-code")).toHaveText("165 : Int", { timeout: 30_000 });

  expect(errors).toEqual([]);
});
