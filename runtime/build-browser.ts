// Publish the same dependency-free hosts used by the portable UI package.
import { cpSync } from "node:fs";

cpSync(new URL("../packages/ui/js/", import.meta.url), new URL("./dist/browser/", import.meta.url), { recursive: true });
