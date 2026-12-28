// The Astro integration: adds the Vite plugin that compiles `.fl` imports,
// and writes the declarations editors read before the first build.
import { fileURLToPath } from "node:url";

import { declare, flickVite } from "./vite.mjs";

export { flickVite };

/** @param {Parameters<typeof flickVite>[0]} options */
export default function flick(options = {}) {
  return {
    name: "@flick-lang/astro",
    hooks: {
      "astro:config:setup": async ({ command, config, updateConfig, logger }) => {
        // Preview only serves compiled files and may run without a Flick toolchain.
        if (command === "preview") return;
        // Astro widgets mount through the rt browser runner by default.
        updateConfig({ vite: { plugins: [flickVite({ runtime: "rt", ...options })] } });
        if (options.declarations !== false) {
          const binary = options.binary ?? process.env.FLICK_BIN ?? "flick";
          await declare(binary, [fileURLToPath(config.srcDir)], (message) => logger.warn(message));
        }
      },
    },
  };
}
