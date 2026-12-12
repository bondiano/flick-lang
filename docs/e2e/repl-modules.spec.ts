import { expect, test, type Locator, type Page } from "@playwright/test";

// Each engine gets one page for all its phrases: a cold page instantiates both
// wasm modules, and the suite runs beside other REPL specs.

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
const SHAPE = "type Shape = Circle Float | Square Float";
const AREA =
  "class Area a =\n  area : a -> Float\n\ninstance Area Shape =\n  let area s =\n    match s with\n    | Circle r -> 3.0 * r * r\n    | Square w -> w * w";

type Engine = "vm" | "js";

/** Opens the REPL on `engine` and returns a submit that yields each new cell. */
const openRepl = async (page: Page, engine: Engine) => {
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
  const added = async (source: string) =>
    expect(await run(source)).toContainText("Added to the session", { timeout: 20_000 });
  const value = async (source: string, expected: string) => {
    const cell = await run(source);
    await expect(cell.locator(".fr-cell-engine")).toHaveText(engine, { timeout: 30_000 });
    await expect(cell.locator(".fr-value-code")).toHaveText(expected, { timeout: 20_000 });
  };
  return { run, added, value };
};

/** Phrases every engine evaluates alike: a functor applied in a later phrase, and a class with its instance. */
const sharedPhrases = async (page: Page, engine: Engine) => {
  const repl = await openRepl(page, engine);
  const { run, added, value } = repl;
  // `identity` is std's, in its module `Std.Base`
  await added("import Std.Base");
  for (const phrase of [IDENTITY, WRAPPER, MAKE]) await added(phrase);
  await added("module Wrapped = Make(Std.Base)");
  await value('Wrapped.label "a"', '"wrapped(a)" : String');
  await value("Wrapped.double_apply 21", "21 : Int");
  const type = await run(":t Wrapped.label");
  await expect(type.locator(".fr-inspect")).toContainText("String -> String", { timeout: 20_000 });

  await added(SHAPE);
  await added(AREA);
  await value("area (Square 2.0)", "4.0 : Float");
  await value("List.map area [Square 1.0, Square 3.0]", "[1.0, 9.0] : List Float");
  await expect(page.locator(".fr-transcript")).not.toContainText("Repl.P");
  return repl;
};

test("functors, classes and instances from earlier phrases evaluate on the VM, with errors kept to their phrase", async ({
  page,
}) => {
  const { run, added, value } = await sharedPhrases(page, "vm");

  const failed = await run("module Unknown = Nope(Std.Base)");
  await expect(failed.locator(".fr-diag-code")).toHaveText(["error[FLICK-R003]"], { timeout: 20_000 });
  await expect(failed.locator(".fr-diag-msg")).toContainText("unknown module Nope");
  await expect(failed).not.toContainText("Repl.P");
  await expect(failed).not.toContainText("Unknown.fl");
  await value('Wrapped.label "b"', '"wrapped(b)" : String');

  await added("module L = List");
  await value("L.reverse [1, 2, 3]", "[3, 2, 1] : List Int");
  await added("module L = Std.Base");
  await value("L.identity 5", "5 : Int");

  await added("let base = 40");
  await expect(await run('base + "two"')).toContainText("FLICK-T", { timeout: 20_000 });
  await value("base + 2", "42 : Int");
  await added("let base = 1");
  await value("base + 2", "3 : Int");
});

test("functors, classes and instances from earlier phrases evaluate on the JS engine", async ({ page }) => {
  await sharedPhrases(page, "js");
});
