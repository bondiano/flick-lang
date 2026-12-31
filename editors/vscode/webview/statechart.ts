// The page of the statechart panel: it hands the view what the extension
// sends, and the extension what the reader picks.
import { openStatechart, type Place, type Problem } from "../../../docs/src/statechart/statechart.ts";
import "./statechart.css";

type Message =
  | { readonly about: "text"; readonly file: string; readonly text: string }
  | { readonly about: "answer"; readonly text: string; readonly reply: string }
  | { readonly about: "failed"; readonly text: string; readonly why: string }
  | { readonly about: "cursor"; readonly at: Place }
  | { readonly about: "problems"; readonly problems: ReadonlyArray<Problem> };

declare const acquireVsCodeApi: () => { postMessage(message: unknown): void };

const editor = acquireVsCodeApi();
const root = document.getElementById("flick-statechart");
if (root === null) throw new Error("The page has no place for a statechart");
const host = openStatechart(root, document.documentElement.lang === "ru", (source, start, end) => {
  editor.postMessage({ about: "reveal", source, start, end });
});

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
    case "cursor":
      return host.cursor(text, data.at);
    case "problems":
      return host.problems(data.problems);
  }
});
editor.postMessage({ about: "ready" });
