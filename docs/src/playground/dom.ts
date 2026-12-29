import { lessonConfiguration } from "./lesson-config.ts";
import { ensureMarkdownRenderer, renderMarkdownUi } from "./markdown-lazy.ts";
import type { Exercise } from "../../exercises/load.ts";
import type { Configuration } from "./State.fl";

export { ensureMarkdownRenderer as loadMarkdown, renderMarkdownUi as renderMarkdown };

/** Bind only after the MVU root has adopted or replaced its server markup. */
export const watchSplit = async (signal: AbortSignal): Promise<void> => {
  const root = document.getElementById("flick-playground");
  if (root === null || typeof ResizeObserver === "undefined") return;
  const { bindSplit } = await import("./split.ts");
  if (signal.aborted) return;
  const dispose = bindSplit(root);
  await new Promise<void>((resolve) => {
    signal.addEventListener("abort", () => { dispose(); resolve(); }, { once: true });
  });
};

export const lessonData = (): Omit<Exercise, "starter"> | undefined => {
  const text = document.getElementById("flick-lesson")?.textContent;
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- the build validates and embeds this data
  return text ? JSON.parse(text) as Omit<Exercise, "starter"> : undefined;
};
export const lessonKey = (kind: string, lesson = document.getElementById("flick-playground")?.dataset.lesson ?? ""): string =>
  `flick.lesson.${lesson.replaceAll("/", ".")}.${kind}`;
export const completeLesson = (): void => {
  try { localStorage.setItem(lessonKey("done"), "1"); } catch { /* local progress is optional */ }
  const key = (document.getElementById("flick-playground")?.dataset.lesson ?? "").replaceAll("/", ".");
  if (key !== "" && typeof window !== "undefined") {
    window.dispatchEvent(new CustomEvent("flick:lesson-done", { detail: { key } }));
  }
};

export const safeText = (value: unknown): string => (typeof value === "string" ? value : "");

/** Page-provided configuration; decoding and all locale behavior belong to Flick. */
export const configuration = (): Configuration => {
  const root = document.getElementById("flick-playground");
  if (root === null) throw new Error("The page has no flick-playground container");
  const embedded = document.getElementById("flick-playground-examples")?.textContent ?? "[]";
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- the page writes this JSON from the gallery's index
  const examples = JSON.parse(embedded) as Configuration["examples"];
  let done = false;
  try { done = localStorage.getItem(lessonKey("done")) === "1"; } catch { /* local progress is optional */ }
  const exercise = lessonData();
  return {
    locale: root.dataset.locale ?? "",
    examples,
    lesson: exercise !== undefined,
    solution: exercise?.solution ?? "",
    ...lessonConfiguration(exercise),
    done,
    autorun: root.dataset.autorun === "true",
    run_mode: root.dataset.runMode ?? "",
    allow_release: root.dataset.allowRelease === "true",
    release_tag: root.dataset.releaseTag ?? "",
    next_href: root.dataset.nextHref ?? "",
    next_title: root.dataset.nextTitle ?? "",
  };
};

/** The tab a link names in its query, such as the old Transpile page's `?tab=js`. */
export const tabInAddress = (): string =>
  typeof location === "undefined" ? "" : new URLSearchParams(location.search).get("tab") ?? "";

/** The compiler channel a link asks for (`main` or `release`), via query or hash. */
export const compilerInAddress = (): string =>
  typeof location === "undefined"
    ? ""
    : new URLSearchParams(location.search).get("compiler")
      ?? new URLSearchParams(location.hash.slice(1)).get("compiler")
      ?? "";

/** The execution engine a link asks for (`js` or `vm`), via query or hash. */
export const engineInAddress = (): string =>
  typeof location === "undefined"
    ? ""
    : new URLSearchParams(location.search).get("engine")
      ?? new URLSearchParams(location.hash.slice(1)).get("engine")
      ?? "";

/** Read native text entered before hydration; Flick adopts it into its model. */
export const sourceValue = (): string => {
  const editor = document.querySelector<HTMLTextAreaElement>("#flick-playground textarea");
  if (editor === null) throw new Error("The playground source editor is missing");
  return editor.value;
};

/** Send the next browser action after the current MVU update commits. */
export const notify = (id: string): void => {
  queueMicrotask(() => document.getElementById(id)?.click());
};

/**
 * After Run, bring the result pane into view when it lies below the editor, as on a phone, where
 * the output would otherwise appear off screen. Side by side, its top is already visible.
 */
export const revealOutput = (): void => {
  requestAnimationFrame(() => {
    const result = document.querySelector<HTMLElement>(".fp-result");
    if (result === null) return;
    const top = result.getBoundingClientRect().top;
    if (top < innerHeight * 0.6) return;
    const header = document.querySelector<HTMLElement>(".site-header")?.offsetHeight ?? 0;
    const smooth = !matchMedia("(prefers-reduced-motion: reduce)").matches;
    scrollTo({ top: scrollY + top - header - 8, behavior: smooth ? "smooth" : "auto" });
  });
};
