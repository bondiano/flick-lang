// Platform/compiler interop only. Widget state and event policies live in Flick.
export const isRussian = (): boolean => document.documentElement.lang === "ru";

// The site path of the locale, under the deployment base.
export const localePrefix = (ru: boolean): string => `${import.meta.env.BASE_URL.replace(/\/$/, "")}${ru ? "/ru" : ""}`;

export const preferences = () => ({
  ru: isRussian(),
  dark: document.documentElement.dataset.theme === "dark",
});

const remember = (key: string, value: string): void => {
  try { localStorage.setItem(key, value); } catch { /* Private browsing may disable preference storage. */ }
};

export const setDark = (dark: boolean): void => {
  const theme = dark ? "dark" : "light";
  document.documentElement.dataset.theme = theme;
  remember("starlight-theme", theme);
};

export const openSearch = (): void => {
  const dialog = document.querySelector<HTMLDialogElement>("#flick-search-dialog");
  dialog?.showModal();
  dialog?.querySelector<HTMLInputElement>("input")?.focus();
};
export const closeSearch = (): void => document.querySelector<HTMLDialogElement>("#flick-search-dialog")?.close();
export const copyText = (source: string): Promise<void> => navigator.clipboard.writeText(source);

const maxPlaygroundBytes = 64 * 1024;

const readStreamBytes = async (stream: ReadableStream<Uint8Array>): Promise<Uint8Array> => {
  const reader = stream.getReader();
  const parts: Array<Uint8Array> = [];
  let length = 0;
  try {
    while (true) {
      const { done, value } = await reader.read();
      if (done) break;
      length += value.length;
      if (length > maxPlaygroundBytes) throw new Error("Code example is too large for Playground URL");
      parts.push(value);
    }
  } finally {
    reader.releaseLock();
  }
  const result = new Uint8Array(length);
  let offset = 0;
  for (const part of parts) {
    result.set(part, offset);
    offset += part.length;
  }
  return result;
};

const toBase64Url = (value: Uint8Array): string =>
  btoa(Array.from(value, (byte) => String.fromCharCode(byte)).join(""))
    .replaceAll("+", "-")
    .replaceAll("/", "_")
    .replaceAll("=", "");

/** Normalizes a moduleless or differently named snippet into `/Main.fl` for the Playground. */
export const toPlaygroundSource = (unhidden: string): string => {
  const lines = unhidden.split("\n");
  for (let i = 0; i < lines.length; i += 1) {
    const trimmed = (lines[i] ?? "").trimStart();
    if (trimmed === "" || trimmed.startsWith("//") || trimmed.startsWith("@")) continue;
    if (/^(?:private\s+)?module\s+[A-Z][A-Za-z0-9_.]*(?:\s|\(|$)/.test(trimmed)) {
      const updated = [...lines];
      updated[i] = (lines[i] ?? "").replace(
        /^(\s*)(?:private\s+)?module\s+[A-Z][A-Za-z0-9_.]*/,
        "$1module Main",
      );
      return `${updated.join("\n").trimEnd()}\n`;
    }
    break;
  }
  let insertAt = 0;
  while (insertAt < lines.length) {
    const trimmed = (lines[insertAt] ?? "").trimStart();
    if (trimmed === "" || trimmed.startsWith("//")) insertAt += 1;
    else break;
  }
  const before = lines.slice(0, insertAt);
  const after = lines.slice(insertAt);
  const prefix = before.length > 0 ? `${before.join("\n").trimEnd()}\n\n` : "";
  return `${prefix}module Main exposing (..)\n\n${after.join("\n").trimEnd()}\n`;
};

/** Encodes `source` with the Playground's `#code=` gzip+base64url format and opens it. */
export const openInPlayground = async (ru: boolean, source: string): Promise<void> => {
  const input = new TextEncoder().encode(source);
  if (input.length > maxPlaygroundBytes) throw new Error("Code example is too large");
  const compressed = await readStreamBytes(
    new Blob([input]).stream().pipeThrough(new CompressionStream("gzip")),
  );
  const hash = new URLSearchParams({ code: toBase64Url(compressed) }).toString();
  const url = `${localePrefix(ru)}/play/#${hash}`;
  // The noopener option returns null even on success. Detach the opener
  // synchronously so only a blocked popup triggers the same-tab fallback.
  const opened = window.open(url, "_blank");
  if (opened) opened.opener = null;
  else location.assign(url);
};

interface SearchData { meta: { title?: string }; excerpt: string; url: string }
interface SearchIndex {
  search(query: string): Promise<{ results: Array<{ data(): Promise<SearchData> }> }>;
}
interface SearchModule {
  createInstance(settings: { noWorker: boolean }): SearchIndex;
}
let index: Promise<SearchIndex> | undefined;

/** A run of a search result's text; `hit` marks a word the query found. */
interface Part { text: string; hit: boolean }

/** Pagefind's excerpt is HTML with the found words in `<mark>`; keep those marks as parts. */
const excerptParts = (html: string): Part[] =>
  [...new DOMParser().parseFromString(html, "text/html").body.childNodes].map((node) => ({
    text: node.textContent ?? "",
    hit: node.nodeName === "MARK",
  })).filter((part) => part.text !== "");

/** A title carries no marks, so mark the query's words in it, ignoring case. */
const titleParts = (title: string, query: string): Part[] => {
  const words = query.toLowerCase().split(/\s+/).filter((word) => word.length > 1);
  const lower = title.toLowerCase();
  const parts: Part[] = [];
  let from = 0;
  while (from < title.length) {
    const found = words
      .map((word) => ({ at: lower.indexOf(word, from), length: word.length }))
      .filter((match) => match.at >= 0)
      .sort((a, b) => a.at - b.at || b.length - a.length)[0];
    if (found === undefined) break;
    if (found.at > from) parts.push({ text: title.slice(from, found.at), hit: false });
    parts.push({ text: title.slice(found.at, found.at + found.length), hit: true });
    from = found.at + found.length;
  }
  if (from < title.length) parts.push({ text: title.slice(from), hit: false });
  return parts;
};

export const search = async (query: string) => {
  // The production-only Pagefind module does not exist in source, so a static import cannot resolve it.
  const path = `${import.meta.env.BASE_URL.replace(/\/$/, "")}/pagefind/pagefind.js`;
  const pagefind = await (index ??= import(/* @vite-ignore */ path).then((module: SearchModule) => {
    // shortcut: Pagefind 1.5 gives blob workers relative URLs; re-enable workers when its initializer preserves absolute paths.
    return module.createInstance({ noWorker: true });
  }).catch((error: unknown) => {
    index = undefined;
    throw error;
  }));
  const results = await pagefind.search(query);
  return Promise.all(results.results.slice(0, 12).map(async (hit) => {
    const data = await hit.data();
    return {
      title: titleParts(data.meta.title ?? data.url, query),
      excerpt: excerptParts(data.excerpt),
      url: data.url,
    };
  }));
};


// The flag a completed exercise leaves, as the playground writes it (`lessonKey` in `playground/dom.ts`).
export const exerciseDone = (key: string): boolean => {
  try { return localStorage.getItem(`flick.lesson.${key}.done`) === "1"; } catch { return false; }
};

export const tourVisited = (id: string): boolean => {
  try { return localStorage.getItem(`flick.tour.seen.${id}`) === "1"; } catch { return false; }
};

export const tourLast = (): string => {
  try { return localStorage.getItem("flick.tour.last") ?? ""; } catch { return ""; }
};

export const recordTourVisit = (id: string): void => {
  remember("flick.tour.last", id);
  remember(`flick.tour.seen.${id}`, "1");
};

const updateChapterMeters = (board: Element, countDone: (chapter: Element) => [number, number]): void => {
  board.querySelectorAll<HTMLElement>("[data-chapter-id]").forEach((chapter) => {
    const [done, total] = countDone(chapter);
    const pct = total > 0 ? Math.round((done * 100) / total) : 0;
    const meter = chapter.querySelector<HTMLElement>(".learning-chapter-progress");
    if (meter) meter.textContent = `${done}/${total}`;
    const bar = chapter.querySelector<HTMLElement>(".learning-chapter-bar-fill");
    if (bar) bar.style.width = `${pct}%`;
    chapter.toggleAttribute("data-chapter-done", total > 0 && done === total);
    chapter.toggleAttribute("data-chapter-started", done > 0 && done < total);
  });
};

export const syncCourseBoard = (doneKeys: ReadonlyArray<string>, nextKey: string): void => {
  const board = document.querySelector('.learning-grid[data-board="course"]');
  if (!board) return;
  const doneSet = new Set(doneKeys);
  board.querySelectorAll<HTMLElement>("[data-exercise-key]").forEach((item) => {
    const key = item.dataset.exerciseKey ?? "";
    item.toggleAttribute("data-done", doneSet.has(key));
    item.toggleAttribute("data-next", key !== "" && key === nextKey);
  });
  updateChapterMeters(board, (chapter) => {
    const items = chapter.querySelectorAll<HTMLElement>("[data-exercise-key]");
    let solved = 0;
    items.forEach((item) => { if (doneSet.has(item.dataset.exerciseKey ?? "")) solved += 1; });
    return [solved, items.length];
  });
};

export const syncTourBoard = (
  seenIds: ReadonlyArray<string>,
  doneKeys: ReadonlyArray<string>,
  lastId: string,
): void => {
  const board = document.querySelector('.learning-grid[data-board="tour"]');
  if (!board) return;
  const seenSet = new Set(seenIds);
  const doneSet = new Set(doneKeys);
  board.querySelectorAll<HTMLElement>("[data-lesson-id]").forEach((item) => {
    const id = item.dataset.lessonId ?? "";
    const exKey = item.dataset.exerciseKey ?? "";
    item.toggleAttribute("data-seen", seenSet.has(id));
    item.toggleAttribute("data-done", exKey !== "" && doneSet.has(exKey));
    item.toggleAttribute("data-last", id !== "" && id === lastId);
  });
  updateChapterMeters(board, (chapter) => {
    const items = chapter.querySelectorAll<HTMLElement>("[data-lesson-id]");
    let visited = 0;
    items.forEach((item) => {
      const id = item.dataset.lessonId ?? "";
      const exKey = item.dataset.exerciseKey ?? "";
      if (seenSet.has(id) || (exKey !== "" && doneSet.has(exKey))) visited += 1;
    });
    return [visited, items.length];
  });
};

export const syncLessonStepper = (
  doneKeys: ReadonlyArray<string>,
  seenIds: ReadonlyArray<string>,
  lastId: string,
): void => {
  const doneSet = new Set(doneKeys);
  const seenSet = new Set(seenIds);
  document.querySelectorAll<HTMLElement>("[data-step-key]").forEach((el) => {
    el.toggleAttribute("data-done", doneSet.has(el.dataset.stepKey ?? ""));
  });
  document.querySelectorAll<HTMLElement>("[data-step-id]").forEach((el) => {
    const id = el.dataset.stepId ?? "";
    const exKey = el.dataset.stepExercise ?? "";
    el.toggleAttribute("data-seen", seenSet.has(id));
    el.toggleAttribute("data-done", exKey !== "" && doneSet.has(exKey));
    el.toggleAttribute("data-last", id !== "" && id === lastId);
  });
  const drawer = document.getElementById("learning-syllabus");
  if (!drawer) return;
  drawer.querySelectorAll<HTMLElement>("[data-exercise-key]").forEach((el) => {
    el.toggleAttribute("data-done", doneSet.has(el.dataset.exerciseKey ?? ""));
  });
  drawer.querySelectorAll<HTMLElement>("[data-lesson-id]").forEach((el) => {
    const id = el.dataset.lessonId ?? "";
    const exKey = el.dataset.exerciseKey ?? "";
    el.toggleAttribute("data-seen", seenSet.has(id));
    el.toggleAttribute("data-done", exKey !== "" && doneSet.has(exKey));
  });
};

let watchingLessonDone = false;
export const watchLessonDone = (): void => {
  if (watchingLessonDone) return;
  watchingLessonDone = true;
  window.addEventListener("flick:lesson-done", (event: Event) => {
    const key = (event as CustomEvent<{ key?: string }>).detail?.key ?? "";
    if (key === "") return;
    document.querySelectorAll<HTMLElement>(`[data-step-key="${CSS.escape(key)}"], [data-step-exercise="${CSS.escape(key)}"], #learning-syllabus [data-exercise-key="${CSS.escape(key)}"]`).forEach((el) => {
      el.setAttribute("data-done", "");
    });
  });
};
