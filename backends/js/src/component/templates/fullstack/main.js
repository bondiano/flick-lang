// Vite interrupts the old program before the replacement mounts its root.
import { hotDispose, run } from "@flick-lang/effect-ts/runner/browser";
import { main } from "./App/Web.fl";

if (import.meta.hot) {
  import.meta.hot.dispose(hotDispose);
  import.meta.hot.accept();
}

run(main);
