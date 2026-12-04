import { expect, test, type Locator, type Page } from "@playwright/test";

const IDENTITY = "type module Identity =\n  identity : forall a. a -> a";
const WRAPPER = "type module Wrapper =\n  label : String -> String\n  double_apply : forall a. a -> a";
const MAKE = [
  "module Make(K : Identity) : Wrapper =",
  "  label : String -> String",
  '  let label name = "wrapped(" ++ K.identity name ++ ")"',
  "",
  "  double_apply : a -> a",
  "  let double_apply x = K.identity (K.identity x)",
].join("\n");

/** Opens the REPL on `engine` and returns a submit that yields each new cell. */
const openRepl = async (page: Page, engine: "vm" | "js") => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
  const content = page.locator("#fr-cm .cm-content");
  let index = 0;
  const run = async (source: string): Promise<Locator> => {
    await content.click();
    await page.keyboard.insertText(source);
    await page.keyboard.press("Enter");
    return page.locator(".fr-cell").nth(index++);
  };
  if (engine === "js") {
    await expect(await run(":backend js")).toContainText("Switched backend to js", { timeout: 30_000 });
  }
  return run;
};

const added = async (cell: Locator) =>
  expect(cell).toContainText("Added to the session", { timeout: 20_000 });

const value = async (cell: Locator, engine: "vm" | "js", expected: string) => {
  await expect(cell.locator(".fr-cell-engine")).toHaveText(engine, { timeout: 30_000 });
  await expect(cell.locator(".fr-value-code")).toHaveText(expected, { timeout: 20_000 });
};

for (const engine of ["vm", "js"] as const) {
  test(`a functor declared in one phrase applies in a later one on ${engine}`, async ({ page }) => {
    const run = await openRepl(page, engine);
    for (const phrase of [IDENTITY, WRAPPER, MAKE]) await added(await run(phrase));
    await added(await run("module Wrapped = Make(Prelude)"));
    await value(await run('Wrapped.label "a"'), engine, '"wrapped(a)" : String');
    await value(await run("Wrapped.double_apply 21"), engine, "21 : Int");
    const type = await run(":t Wrapped.label");
    await expect(type.locator(".fr-inspect")).toContainText("String -> String", { timeout: 20_000 });
    await expect(page.locator(".fr-transcript")).not.toContainText("Repl.P");
  });
}

test("an unknown functor reports one error on its name, and the session goes on", async ({ page }) => {
  const run = await openRepl(page, "vm");
  for (const phrase of [IDENTITY, WRAPPER, MAKE]) await added(await run(phrase));
  const failed = await run("module Wrapped = Nope(Prelude)");
  await expect(failed.locator(".fr-diag-code")).toHaveText(["error[FLICK-R003]"], { timeout: 20_000 });
  await expect(failed.locator(".fr-diag-msg")).toContainText("unknown module Nope");
  await expect(failed).not.toContainText("Repl.P");
  await expect(failed).not.toContainText("Wrapped.fl");
  await added(await run("module Wrapped = Make(Prelude)"));
  await value(await run('Wrapped.label "b"'), "vm", '"wrapped(b)" : String');
});

test("module aliases follow the newest definition", async ({ page }) => {
  const run = await openRepl(page, "vm");
  await added(await run("module L = List"));
  await value(await run("L.reverse [1, 2, 3]"), "vm", "[3, 2, 1] : List Int");
  await added(await run("module L = Prelude"));
  await value(await run("L.identity 5"), "vm", "5 : Int");
});

for (const engine of ["vm", "js"] as const) {
  test(`types, classes and instances from earlier phrases evaluate together on ${engine}`, async ({ page }) => {
    const run = await openRepl(page, engine);
    await added(await run("type Shape = Circle Float | Square Float"));
    await added(
      await run(
        "class Area a =\n  area : a -> Float\n\ninstance Area Shape =\n  let area s =\n    match s with\n    | Circle r -> 3.0 * r * r\n    | Square w -> w * w",
      ),
    );
    await value(await run("area (Square 2.0)"), engine, "4.0 : Float");
    await value(await run("List.map area [Square 1.0, Square 3.0]"), engine, "[1.0, 9.0] : List Float");
  });
}

test("a rejected phrase leaves earlier bindings and the next phrase intact", async ({ page }) => {
  const run = await openRepl(page, "vm");
  await added(await run("let base = 40"));
  await expect(await run('base + "two"')).toContainText("FLICK-T", { timeout: 20_000 });
  await value(await run("base + 2"), "vm", "42 : Int");
  await added(await run("let base = 1"));
  await value(await run("base + 2"), "vm", "3 : Int");
});
