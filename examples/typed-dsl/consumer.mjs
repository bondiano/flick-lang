import { copyFileSync, cpSync, mkdirSync } from "node:fs";
import path from "node:path";

export function prepareConsumer(directory, componentPath) {
  const root = path.resolve(directory);
  for (const project of ["app", "library"]) {
    const source = path.join(import.meta.dirname, project);
    const destination = path.join(root, project);
    mkdirSync(destination, { recursive: true });
    copyFileSync(path.join(source, "flick.toml"), path.join(destination, "flick.toml"));
    cpSync(path.join(source, "src"), path.join(destination, "src"), { recursive: true });
  }
  copyFileSync(componentPath, path.join(root, "library", "validation.wasm"));
  return path.join(root, "app");
}
