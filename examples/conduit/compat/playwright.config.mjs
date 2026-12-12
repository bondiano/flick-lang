// Playwright configuration for the Conduit browser/HTTP compatibility matrix (#1631).
import { join, resolve } from "node:path";
import process from "node:process";

import { defineConfig } from "../client/node_modules/@playwright/test/index.mjs";
import { COMPAT_DIR, DEFAULT_ARTIFACTS_DIR } from "./common.mjs";

const outputDir = process.env.COMPAT_PW_OUTPUT_DIR
  ? resolve(process.env.COMPAT_PW_OUTPUT_DIR)
  : join(DEFAULT_ARTIFACTS_DIR, "pw-results");

export default defineConfig({
  testDir: COMPAT_DIR,
  testMatch: ["matrix.spec.mjs"],
  fullyParallel: false,
  workers: 1,
  retries: 0,
  timeout: 30_000,
  outputDir,
  reporter: "list",
  use: {
    baseURL: process.env.COMPAT_BASE_URL ?? "http://127.0.0.1:8038",
    headless: true,
    launchOptions: process.env.CHROMIUM ? { executablePath: process.env.CHROMIUM } : {},
  },
});
