// `Js.Shared` in a browser. The page and its workers run this same file.
import {
  jsSharedAdopt,
  jsSharedCompareExchange,
  jsSharedFetchAdd,
  jsSharedLoad,
  jsSharedMake,
  jsSharedPost,
  jsSharedSize,
} from "@flick-lang/runtime/core/js_shared";

const agents = 3;
const rounds = 20000;
const failed = (run) => {
  try {
    run();
    return "ran";
  } catch (error) {
    return error.message;
  }
};

const work = (cells) => {
  jsSharedFetchAdd(cells, 0, 1);
  // holds this thread until the others have come on theirs
  while (jsSharedLoad(cells, 0) < agents);
  for (let round = 0; round < rounds; round++) {
    jsSharedFetchAdd(cells, 1, 1);
    let seen = jsSharedLoad(cells, 2);
    for (;;) {
      const now = jsSharedCompareExchange(cells, 2, seen, seen + 1);
      if (now === seen) break;
      seen = now;
    }
  }
};

const shared = async () => {
  const cells = jsSharedMake(3);
  await Promise.all(Array.from({ length: agents }, () => new Promise((resolve, reject) => {
    const worker = new Worker("/cells.js", { type: "module" });
    worker.onmessage = resolve;
    worker.onerror = reject;
    jsSharedPost(worker, cells);
  })));
  return { met: jsSharedLoad(cells, 0), added: jsSharedLoad(cells, 1), exchanged: jsSharedLoad(cells, 2) };
};

// a page that is not isolated can still get such memory here, and not send it
const refused = () => {
  const cells = jsSharedAdopt(new WebAssembly.Memory({ initial: 1, maximum: 1, shared: true }).buffer);
  return {
    made: failed(() => jsSharedMake(1)),
    adopted: jsSharedSize(cells),
    posted: failed(() => jsSharedPost(new MessageChannel().port1, cells)),
  };
};

if (typeof document === "undefined") {
  onmessage = ({ data }) => {
    work(jsSharedAdopt(data));
    postMessage("done");
  };
} else {
  const seen = { isolated: crossOriginIsolated, ...(crossOriginIsolated ? await shared() : refused()) };
  document.querySelector("output").textContent = JSON.stringify(seen);
}
