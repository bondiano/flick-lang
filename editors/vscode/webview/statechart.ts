// The page of the statechart panel: it hands the view what the extension
// sends, and the extension what the reader picks.
import { openStatechart, type Drive, type Place, type Problem } from "../../../docs/src/statechart/statechart.ts";
import "./statechart.css";

type Message =
  | { readonly about: "text"; readonly file: string; readonly text: string }
  | { readonly about: "answer"; readonly text: string; readonly reply: string }
  | { readonly about: "failed"; readonly text: string; readonly why: string }
  | { readonly about: "ran"; readonly number: number; readonly reply: string }
  | { readonly about: "stuck"; readonly number: number; readonly why: string }
  | { readonly about: "fed"; readonly number: number; readonly reply: string }
  | { readonly about: "unfed"; readonly number: number; readonly why: string }
  | { readonly about: "halted"; readonly number: number; readonly reply: string }
  | { readonly about: "lost"; readonly number: number; readonly why: string }
  | { readonly about: "opened"; readonly text: string }
  | { readonly about: "cursor"; readonly at: Place }
  | { readonly about: "problems"; readonly problems: ReadonlyArray<Problem> };

declare const acquireVsCodeApi: () => { postMessage(message: unknown): void };

const editor = acquireVsCodeApi();
const root = document.getElementById("flick-statechart");
if (root === null) throw new Error("The page has no place for a statechart");
/** What the extension was asked for last: the view waits for no other. */
interface Asked {
  readonly number: number;
  readonly resolve: (reply: string) => void;
  readonly reject: (why: Error) => void;
}

const nothing: Asked = { number: 0, resolve: () => undefined, reject: () => undefined };
let run = nothing;
let program = nothing;
let controlled = nothing;

const next = (before: Asked): readonly [Asked, Promise<string>] => {
  const { promise, resolve, reject } = Promise.withResolvers<string>();
  return [{ number: before.number + 1, resolve, reject }, promise];
};

const host = openStatechart(
  root,
  document.documentElement.lang === "ru",
  (source, start, end) => {
    editor.postMessage({ about: "reveal", source, start, end });
  },
  (source, choices) => {
    const [asked, reply] = next(run);
    run = asked;
    editor.postMessage({ about: "simulate", number: asked.number, source, run: choices });
    return reply;
  },
  // the extension is on the computer of the program, and this page may not be
  (address, question) => {
    const [asked, reply] = next(program);
    program = asked;
    editor.postMessage({ about: "ask", number: asked.number, address, question });
    return reply;
  },
  {
    here: false,
    drive: (drive: Drive) => {
      if (drive.what === "pause" || drive.what === "leave") {
        // the question before is the one that is answered
        editor.postMessage({ about: "drive", number: controlled.number, asked: drive });
        return Promise.resolve("");
      }
      const [asked, reply] = next(controlled);
      controlled = asked;
      editor.postMessage({ about: "drive", number: asked.number, asked: drive });
      return reply;
    },
  },
);

/** The last text that came: the extension sends the cursor after it. */
let text = "";

addEventListener("message", ({ data }: MessageEvent<Message>) => {
  switch (data.about) {
    case "text":
      text = data.text;
      return host.text(data.file, text);
    case "answer":
      return host.answer(data.text, data.reply);
    case "failed":
      return host.failed(data.text, data.why);
    case "ran":
      return data.number === run.number ? run.resolve(data.reply) : undefined;
    case "stuck":
      return data.number === run.number ? run.reject(new Error(data.why)) : undefined;
    case "fed":
      return data.number === program.number ? program.resolve(data.reply) : undefined;
    case "unfed":
      return data.number === program.number ? program.reject(new Error(data.why)) : undefined;
    case "halted":
      return data.number === controlled.number ? controlled.resolve(data.reply) : undefined;
    case "lost":
      return data.number === controlled.number ? controlled.reject(new Error(data.why)) : undefined;
    case "opened":
      return host.opened(data.text);
    case "cursor":
      return host.cursor(text, data.at);
    case "problems":
      return host.problems(data.problems);
  }
});
editor.postMessage({ about: "ready" });
