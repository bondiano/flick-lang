// What joins the statechart view to the page around it: messages both ways,
// the pane's size, the viewport, and the gestures that move it. What each of
// them means is in Flick.
import { pan, start, zoom } from "./Viewport.fl";

/** Lines and UTF-16 units, both from zero. */
export interface Place {
  readonly line: number;
  readonly character: number;
}

export interface Problem {
  readonly start: Place;
  readonly end: Place;
  readonly message: string;
}

/** Runs a machine of `source` with the choices in `run`, both as JSON. */
export type Simulate = (source: string, run: string, signal: AbortSignal) => Promise<string>;

/** The answer of the program at `address` to a question, both as text. */
export type AskProgram = (address: string, question: string, signal: AbortSignal) => Promise<string>;

/** What the reader does with the program under their control; `source` is its text and `module` the one of the machine. */
export interface Drive {
  readonly what: "start" | "go" | "finish" | "pause" | "leave";
  readonly module: string;
  readonly source: string;
  readonly address: string;
  readonly key: string;
}

/**
 * The page's program that stops at the steps of a machine: `here` when the
 * page runs it itself, else it connects to one. The answer to `start`, `go`
 * and `finish` is where the program stopped or how it ended, as JSON.
 */
export interface Debugger {
  readonly here: boolean;
  readonly drive: (drive: Drive) => Promise<string>;
}

/** Shows a place of `source` in the editor beside the view. */
export type Reveal = (source: string, start: Place, end: Place) => void;

interface Update {
  readonly about: "text" | "answer" | "failed" | "cursor" | "problems" | "ran" | "stuck" | "file" | "refused" | "fed" | "unfed" | "halted" | "lost" | "resized";
  readonly number: number;
  readonly file: string;
  readonly text: string;
  readonly reply: string;
  readonly at: Place;
  readonly problems: ReadonlyArray<Problem>;
}

type Viewport = typeof start;

const nothing: Omit<Update, "about"> = { number: 0, file: "", text: "", reply: "", at: { line: 0, character: 0 }, problems: [] };

/** No search and no run of a machine writes that much, and no program tells it at once. */
const LARGEST = 20_000_000;

/** The text of an answer, as far as a view takes it. */
export const textOf = async (answer: Response): Promise<string> => {
  const reader = answer.body?.pipeThrough(new TextDecoderStream()).getReader();
  let text = "";
  for (;;) {
    const part = await reader?.read();
    if (part?.value === undefined) return text;
    text += part.value;
    if (text.length > LARGEST) {
      await reader?.cancel();
      throw new Error("the answer is larger than 20 MB");
    }
  }
};

/** The milliseconds between two looks at whether the page shows the program again. */
const UNSEEN = 500;

/** How far a pointer goes before a press is a drag. */
const DRAG = 4;

/** A key goes to this computer, or to another one in secret. */
const allowed = (address: string): boolean => {
  if (!URL.canParse(address)) return false;
  const { protocol, hostname } = new URL(address);
  return protocol === "https:" || (protocol === "http:" && ["localhost", "127.0.0.1", "[::1]"].includes(hostname));
};

interface DriveQuestion extends Omit<Drive, "module"> {
  readonly number: number;
  readonly module_name: string;
}

interface ProgramQuestion {
  readonly address: string;
  readonly question: string;
  readonly number: number;
  readonly pause: number;
}

export class Host {
  /** What the types of the Flick module that it is passed to know it by. */
  declare readonly "~flick/brand": "Act.Host";
  readonly #root: HTMLElement;
  readonly #reveal: Reveal;
  readonly #simulate: Simulate;
  readonly #askProgram: AskProgram;
  readonly #debugger: Debugger;
  readonly #queue: Array<Update> = [];
  readonly #scope = new AbortController();
  readonly #pointers = new Map<number, { x: number; y: number }>();
  #wake: (() => void) | undefined;
  #running = new AbortController();
  #following = new AbortController();
  #view: Viewport = start;
  #dragged = false;
  #seen = false;

  constructor(root: HTMLElement, reveal: Reveal, simulate: Simulate, askProgram: AskProgram, controlled: Debugger) {
    this.#root = root;
    this.#reveal = reveal;
    this.#simulate = simulate;
    this.#askProgram = askProgram;
    this.#debugger = controlled;
    const { signal } = this.#scope;
    root.addEventListener("wheel", (event) => this.#wheel(event), { signal, passive: false });
    root.addEventListener("pointerdown", (event) => this.#down(event), { signal });
    root.addEventListener("pointermove", (event) => this.#move(event), { signal });
    for (const name of ["pointerup", "pointercancel"] as const) {
      root.addEventListener(name, (event) => this.#pointers.delete(event.pointerId), { signal });
    }
    // the end of a drag is no click on what is under the pointer
    root.addEventListener("click", (event) => {
      if (this.#dragged) event.stopPropagation();
      this.#dragged = false;
    }, { signal, capture: true });
    const observer = new ResizeObserver(() => {
      const seen = this.pane().width > 0;
      if (seen && !this.#seen) this.#tell({ ...nothing, about: "resized" });
      this.#seen = seen;
    });
    observer.observe(root);
    signal.addEventListener("abort", () => {
      observer.disconnect();
      this.#running.abort();
      this.#following.abort();
    });
  }

  /** The editor has another text of `file`, or another file. */
  text(file: string, text: string): void {
    this.#tell({ ...nothing, about: "text", file, text });
  }

  /** What the compiler answers about `text`, as JSON. */
  answer(text: string, reply: string): void {
    this.#tell({ ...nothing, about: "answer", text, reply });
  }

  failed(text: string, why: string): void {
    this.#tell({ ...nothing, about: "failed", text, reply: why });
  }

  /** Where the cursor of the editor is in `text`. */
  cursor(text: string, at: Place): void {
    this.#tell({ ...nothing, about: "cursor", text, at });
  }

  /** What is wrong with the text of the editor. */
  problems(problems: ReadonlyArray<Problem>): void {
    this.#tell({ ...nothing, about: "problems", problems });
  }

  close(): void {
    this.#scope.abort();
  }

  async next(signal: AbortSignal): Promise<Update> {
    while (!signal.aborted) {
      const update = this.#queue.shift();
      if (update !== undefined) return update;
      const { promise, resolve } = Promise.withResolvers<void>();
      this.#wake = resolve;
      signal.addEventListener("abort", () => resolve(), { once: true });
      await promise;
    }
    throw signal.reason;
  }

  /** The answer has the number of its question; a later question ends the one before. */
  runMachine(source: string, number: number, run: string): void {
    this.#running.abort();
    const { signal } = this.#running = new AbortController();
    this.#simulate(source, run, signal).then(
      (reply) => this.#tell({ ...nothing, about: "ran", number, reply }),
      (error: unknown) => {
        if (signal.aborted) return;
        this.#tell({ ...nothing, about: "stuck", number, reply: error instanceof Error ? error.message : String(error) });
      },
    );
  }

  /**
   * Asks a running program after `pause` milliseconds, or once the page shows
   * what comes of it; a later question ends the one before.
   */
  askProgram({ address, question, number, pause }: ProgramQuestion): void {
    this.leaveProgram();
    const { signal } = this.#following = new AbortController();
    const told = (about: "fed" | "unfed", reply: string): void => {
      if (!signal.aborted) this.#tell({ ...nothing, about, number, reply });
    };
    const ask = (): void => {
      if (this.#root.querySelector(".fc-running")?.checkVisibility() !== true) {
        timer = setTimeout(ask, UNSEEN);
        return;
      }
      if (!allowed(address)) return told("unfed", "the address is neither of this computer nor one with https");
      this.#askProgram(address, question, signal).then(
        (reply) => told("fed", reply),
        (error: unknown) => told("unfed", error instanceof Error ? error.message : String(error)),
      );
    };
    let timer = setTimeout(ask, pause);
    signal.addEventListener("abort", () => clearTimeout(timer));
  }

  /** The answer has the number of its question. */
  drive({ number, module_name, what, source, address, key }: DriveQuestion): void {
    const answer = this.#debugger.drive({ what, module: module_name, source, address, key });
    if (what === "pause" || what === "leave") {
      // the question before is the one that is answered
      answer.catch(() => undefined);
      return;
    }
    answer.then(
      (reply) => this.#tell({ ...nothing, about: "halted", number, reply }),
      (error: unknown) => this.#tell({ ...nothing, about: "lost", number, reply: error instanceof Error ? error.message : String(error) }),
    );
  }

  leaveProgram(): void {
    this.#following.abort();
  }

  chooseFile(): void {
    const input = document.createElement("input");
    input.type = "file";
    input.addEventListener("change", () => {
      const file = input.files?.[0];
      if (file === undefined) return;
      const refused = (why: string): void => this.#tell({ ...nothing, about: "refused", reply: why });
      if (file.size > LARGEST) return refused(`${file.name} is larger than 20 MB`);
      file.text().then((text) => this.opened(text), (error: unknown) => refused(String(error)));
    });
    input.click();
  }

  /** Goes through a result or a recorded run. */
  opened(text: string): void {
    this.#tell({ ...nothing, about: "file", text });
  }

  showSource(source: string, start: Place, end: Place): void {
    this.#reveal(source, start, end);
  }

  pane(): { width: number; height: number } {
    const stage = this.#root.querySelector(".fc-stage");
    return { width: stage?.clientWidth ?? 0, height: stage?.clientHeight ?? 0 };
  }

  get view(): Viewport {
    return this.#view;
  }

  look(view: Viewport): void {
    this.#view = view;
    const { style } = this.#root;
    style.setProperty("--fc-x", `${view.x}px`);
    style.setProperty("--fc-y", `${view.y}px`);
    style.setProperty("--fc-scale", String(view.scale));
  }

  focus(id: string): void {
    const found = [...this.#root.querySelectorAll<SVGElement>("[id]")].find((element) => element.id === id);
    found?.focus({ preventScroll: true });
  }

  /** The same when the element that had the focus is gone. */
  refocus(id: string): void {
    const { activeElement, body } = this.#root.ownerDocument;
    if (activeElement === null || activeElement === body) this.focus(id);
  }

  /** The last word of each kind that the view has not taken in is enough. */
  #tell(update: Update): void {
    const same = this.#queue.findIndex((one) => one.about === update.about);
    if (same >= 0) this.#queue.splice(same, 1);
    this.#queue.push(update);
    this.#wake?.();
  }

  #at(event: MouseEvent): { x: number; y: number } | undefined {
    const chart = event.target instanceof Element ? event.target.closest(".fc-chart") : null;
    if (chart === null) return undefined;
    const box = chart.getBoundingClientRect();
    return { x: event.clientX - box.left, y: event.clientY - box.top };
  }

  #wheel(event: WheelEvent): void {
    const at = this.#at(event);
    if (at === undefined) return;
    event.preventDefault();
    const unit = event.deltaMode === WheelEvent.DOM_DELTA_LINE ? 16 : 1;
    this.look(
      event.ctrlKey || event.metaKey
        ? zoom(at)(Math.exp(-event.deltaY * unit * 0.01))(this.#view)
        : pan(-event.deltaX * unit)(-event.deltaY * unit)(this.#view),
    );
  }

  #down(event: PointerEvent): void {
    // a drag by a finger ends without a click
    if (event.isPrimary) this.#dragged = false;
    const at = this.#at(event);
    if (at === undefined || event.button !== 0) return;
    this.#pointers.set(event.pointerId, at);
  }

  #move(event: PointerEvent): void {
    const from = this.#pointers.get(event.pointerId);
    const chart = this.#root.querySelector(".fc-chart");
    if (from === undefined || chart === null) return;
    if (event.buttons === 0) {
      // the button was let go outside the page
      this.#pointers.delete(event.pointerId);
      return;
    }
    const box = chart.getBoundingClientRect();
    const to = { x: event.clientX - box.left, y: event.clientY - box.top };
    const right = to.x - from.x;
    const down = to.y - from.y;
    if (!this.#dragged) {
      if (Math.hypot(right, down) < DRAG) return;
      this.#dragged = true;
      chart.setPointerCapture(event.pointerId);
    }
    this.#pointers.set(event.pointerId, to);
    const other = [...this.#pointers].find(([id]) => id !== event.pointerId)?.[1];
    if (other === undefined) {
      this.look(pan(right)(down)(this.#view));
      return;
    }
    const spread = (point: { x: number; y: number }): number => Math.hypot(point.x - other.x, point.y - other.y);
    this.look(zoom(other)(spread(to) / Math.max(1, spread(from)))(this.#view));
  }
}

export const next = (host: Host, signal: AbortSignal): Promise<Update> => host.next(signal);
export const showSource = (host: Host, source: string, start: Place, end: Place): void => host.showSource(source, start, end);
export const runMachine = (host: Host, source: string, number: number, run: string): void => host.runMachine(source, number, run);
export const askProgram = (host: Host, asked: ProgramQuestion): void => host.askProgram(asked);
export const drive = (host: Host, asked: DriveQuestion): void => host.drive(asked);
export const leaveProgram = (host: Host): void => host.leaveProgram();
export const chooseFile = (host: Host): void => host.chooseFile();
export const writeClipboard = (_: Host, text: string): void => void navigator.clipboard.writeText(text).catch(() => undefined);
export const pane = (host: Host): { width: number; height: number } => host.pane();
export const viewport = (host: Host): Viewport => host.view;
export const look = (host: Host, view: Viewport): void => host.look(view);
export const focus = (host: Host, id: string): void => host.focus(id);
export const refocus = (host: Host, id: string): void => host.refocus(id);
