// The conversation of an agent and what it costs. A request to a model sends
// all that was said before: what the request before it sent too counts as
// cached, the rest as input.

const size = (value) =>
  Buffer.byteLength(typeof value === "string" ? value : JSON.stringify(value));

export class Session {
  /** `prefix` is what every request starts with, `run` makes a call of the model. */
  constructor(prefix, run) {
    this.run = run;
    this.context = size(prefix);
    this.sent = 0;
    this.seen = new Set();
    this.counts = { turns: 0, calls: 0, input: 0, cached: 0, output: 0 };
  }

  /** One request that the model answers with `answer`: calls, or its last words. */
  async turn(answer) {
    const { counts } = this;
    counts.turns += 1;
    counts.cached += this.sent;
    counts.input += this.context - this.sent;
    counts.output += size(answer);
    this.sent = this.context;
    this.context += size(answer);
    if (typeof answer === "string") return [];
    const results = [];
    for (const call of answer) {
      counts.calls += 1;
      const result = await this.run(call);
      this.context += size(result);
      this.learn(result);
      for (const { new: text } of call.arguments.edits ?? []) this.learn(text);
      results.push(result);
    }
    return results;
  }

  learn(text) {
    for (const line of text.split("\n")) this.seen.add(line);
  }

  /** The edits that make `after` of `before`, all of it lines the model has seen. */
  edits(before, after) {
    const found = hunks(before.split("\n"), after.split("\n"));
    const unseen = found.flatMap((edit) => edit.old.split("\n")).find((line) => !this.seen.has(line));
    if (unseen !== undefined) throw new Error(`the model has not seen: ${unseen}`);
    return found;
  }
}

/** The changed runs of lines, each `old` with enough lines before it to be there once. */
function hunks(a, b) {
  const common = Array.from({ length: a.length + 1 }, () => new Array(b.length + 1).fill(0));
  for (let i = a.length - 1; i >= 0; i--)
    for (let j = b.length - 1; j >= 0; j--)
      common[i][j] = a[i] === b[j] ? common[i + 1][j + 1] + 1 : Math.max(common[i + 1][j], common[i][j + 1]);
  const text = a.join("\n");
  const found = [];
  for (let i = 0, j = 0; i < a.length || j < b.length; ) {
    if (i < a.length && j < b.length && a[i] === b[j]) {
      i++;
      j++;
      continue;
    }
    let [from, start] = [i, j];
    while ((i < a.length || j < b.length) && (i === a.length || j === b.length || a[i] !== b[j])) {
      if (j === b.length || (i < a.length && common[i + 1][j] >= common[i][j + 1])) i++;
      else j++;
    }
    while (from > 0 && (from === i || text.split(a.slice(from, i).join("\n")).length !== 2)) {
      from--;
      start--;
    }
    found.push({ old: a.slice(from, i).join("\n"), new: b.slice(start, j).join("\n") });
  }
  return found;
}
