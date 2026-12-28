import { expect, test, type Page } from "@playwright/test";

const submitReplPhrase = async (page: Page, source: string): Promise<void> => {
  const content = page.locator("#fr-cm .cm-content");
  await content.click();
  await page.keyboard.insertText(source);
  await page.keyboard.press("Enter");
};

test("Open in REPL on the REPL tour lesson loads declarations, leaves main pending, and supports :t and evaluation", async ({
  context,
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/tour/repl/");
  await expect(page.locator(".fp-status")).not.toHaveClass(/fp-status-loading/, { timeout: 60_000 });
  await expect(page.locator(".fp-output")).toHaveText("tea x2: 500c", { timeout: 30_000 });

  const openBtn = page.getByRole("button", { name: "Open in REPL", exact: true });
  await expect(openBtn).toBeVisible();

  const [replPage] = await Promise.all([context.waitForEvent("page"), openBtn.click()]);
  await replPage.setViewportSize({ width: 1440, height: 900 });
  await replPage.waitForLoadState("domcontentloaded");
  expect(replPage.url()).toMatch(/\/repl\/#session=/);

  await expect(replPage.locator(".fr-status")).toContainText("Shared session loaded", {
    timeout: 60_000,
  });

  // Imports (`Host`, `Platform`) and declarations (`Item`, `line_total`, `receipt_line`) replayed automatically.
  await expect(replPage.locator(".fr-cell").nth(2)).toContainText("Added to the session");
  await expect(replPage.locator(".fr-cell").nth(3)).toContainText("Added to the session");
  await expect(replPage.locator(".fr-cell").nth(4)).toContainText("Added to the session");
  await expect(replPage.locator(".fr-cell").nth(0)).not.toHaveClass(/fr-cell-err/);
  await expect(replPage.locator(".fr-cell").nth(1)).not.toHaveClass(/fr-cell-err/);

  // `main` was left out of replayed declarations and offered as a pending `let!` phrase with Run.
  const pendingMain = replPage.locator(".fr-cell").nth(5);
  await expect(pendingMain).not.toContainText("tea x2: 500c");
  const runBtn = pendingMain.getByRole("button", { name: "Run", exact: true });
  await expect(runBtn).toBeVisible();

  // `:t` works on the loaded declarations and expressions evaluate against them.
  await submitReplPhrase(replPage, ":t line_total");
  await expect(replPage.locator(".fr-cell").nth(6)).toContainText(
    "{ cents : Int; count : Int; name : String } -> Int",
    { timeout: 20_000 },
  );

  await submitReplPhrase(replPage, 'line_total { name = "coffee"; cents = 320; count = 3 }');
  await expect(replPage.locator(".fr-cell").nth(7)).toContainText("960 : Int", {
    timeout: 20_000,
  });

  // Clicking Run on the offered `main` phrase executes it on demand.
  await runBtn.click();
  await expect(pendingMain).toContainText("tea x2: 500c", { timeout: 20_000 });

  await replPage.close();
});

test("Открыть в REPL on a Russian tour lesson and Open in REPL on the playground load declarations in the matching locale", async ({
  context,
  page,
}) => {
  // 1. Russian tour lesson (`/ru/tour/program/`)
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/ru/tour/program/");
  await expect(page.locator(".fp-status")).not.toHaveClass(/fp-status-loading/, { timeout: 60_000 });

  const ruOpenBtn = page.getByRole("button", { name: "Открыть в REPL", exact: true });
  await expect(ruOpenBtn).toBeVisible();

  const [ruRepl] = await Promise.all([context.waitForEvent("page"), ruOpenBtn.click()]);
  await ruRepl.setViewportSize({ width: 1440, height: 900 });
  await ruRepl.waitForLoadState("domcontentloaded");
  expect(ruRepl.url()).toMatch(/\/ru\/repl\/#session=/);

  await expect(ruRepl.locator(".fr-status")).toContainText("Общая сессия загружена", {
    timeout: 60_000,
  });
  await expect(
    ruRepl.locator(".fr-cell").nth(5).getByRole("button", { name: "Запустить", exact: true }),
  ).toBeVisible();

  await submitReplPhrase(ruRepl, ":t total");
  await expect(ruRepl.locator(".fr-cell").nth(6)).toContainText(
    "List { name : String; seen : Int } -> Int",
    { timeout: 20_000 },
  );
  await ruRepl.close();

  // 2. Playground gallery example (`/play/`, selecting "Data and patterns")
  await page.goto("/play/");
  await expect(page.locator(".fp-status")).not.toHaveClass(/fp-status-loading/, { timeout: 60_000 });
  await page.locator(".fp-gallery-button").click();
  await page.locator(".fp-gallery").getByRole("button", { name: "Data and patterns", exact: true }).click();
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });

  const [playRepl] = await Promise.all([
    context.waitForEvent("page"),
    page.getByRole("button", { name: "Open in REPL", exact: true }).click(),
  ]);
  await playRepl.setViewportSize({ width: 1440, height: 900 });
  await playRepl.waitForLoadState("domcontentloaded");
  expect(playRepl.url()).toMatch(/\/repl\/#session=/);
  await expect(playRepl.locator(".fr-status")).toContainText("Shared session loaded", {
    timeout: 60_000,
  });

  await submitReplPhrase(playRepl, ":t area");
  await expect(playRepl.locator(".fr-cell").nth(5)).toContainText("Shape -> Float", {
    timeout: 20_000,
  });
  await playRepl.close();
});

test("Open in REPL on tour/modules preserves inline modules across phrases and evaluates Greeting.greet", async ({
  context,
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/tour/modules/");
  await expect(page.locator(".fp-status")).not.toHaveClass(/fp-status-loading/, { timeout: 60_000 });
  await expect(page.locator(".fp-output")).toContainText("Hello, modules!", { timeout: 30_000 });

  const [replPage] = await Promise.all([
    context.waitForEvent("page"),
    page.getByRole("button", { name: "Open in REPL", exact: true }).click(),
  ]);
  await replPage.setViewportSize({ width: 1440, height: 900 });
  await replPage.waitForLoadState("domcontentloaded");
  await expect(replPage.locator(".fr-status")).toContainText("Shared session loaded", {
    timeout: 60_000,
  });
  await expect(replPage.locator(".fr-cell-err")).toHaveCount(0);

  // Clicking Run on the pending `let! () = Platform.stdout_line (Greeting.greet "modules")` executes cleanly.
  const pendingMain = replPage.locator(".fr-cell").last();
  await pendingMain.getByRole("button", { name: "Run", exact: true }).click();
  await expect(pendingMain).toContainText("Hello, modules!", { timeout: 20_000 });
  await expect(replPage.locator(".fr-cell-err")).toHaveCount(0);

  // Inline module stays visible to subsequent user phrases while hiding private `mark`.
  await submitReplPhrase(replPage, 'Greeting.greet "world"');
  await expect(replPage.locator(".fr-cell").last()).toContainText('"Hello, world!"', {
    timeout: 20_000,
  });
  await expect(replPage.locator(".fr-cell-err")).toHaveCount(0);

  await replPage.close();
});

test("Open in REPL on a UI playground example opens on the JS engine with ui package and plugin active", async ({
  context,
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/play/");
  await expect(page.locator(".fp-status")).not.toHaveClass(/fp-status-loading/, { timeout: 60_000 });
  await page.locator(".fp-gallery-button").click();
  await page.locator(".fp-gallery").getByRole("button", { name: "A counter", exact: true }).click();
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 60_000 });

  const [replPage] = await Promise.all([
    context.waitForEvent("page"),
    page.getByRole("button", { name: "Open in REPL", exact: true }).click(),
  ]);
  await replPage.setViewportSize({ width: 1440, height: 900 });
  await replPage.waitForLoadState("domcontentloaded");
  await expect(replPage.locator(".fr-status")).toContainText("Shared session loaded", {
    timeout: 60_000,
  });
  await expect(replPage.locator(".fr-backends").getByRole("button", { name: "JS", exact: true })).toHaveAttribute(
    "aria-pressed",
    "true",
  );
  await expect(replPage.locator(".fr-packages-trigger")).toContainText("ui");
  await expect(replPage.locator(".fr-cell-err")).toHaveCount(0);

  await submitReplPhrase(replPage, ":t view");
  await expect(replPage.locator(".fr-cell").last()).not.toHaveClass(/fr-cell-err/, { timeout: 20_000 });
  await expect(replPage.locator(".fr-cell").last()).toContainText("Node Msg", { timeout: 20_000 });

  await replPage.close();
});
