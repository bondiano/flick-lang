// Browser host callback adapter for `flick-vm-wasm` (`ReplVmSession`).
// - Console (`writeStdout`/`writeStderr`) streams live to the page.
// - Clock and Random come from browser APIs (`Date.now`, `performance.now`,
//   `crypto.getRandomValues`).
// - `fetch` is gated behind `Capability::Net` (OFF by default in `ReplVmSession`)
//   and uses synchronous XHR inside the Web Worker only when explicitly enabled.
// - `fs`, `process`, `env`, and C ABI are intentionally omitted and rejected by
//   the VM sandbox as typed `CapabilityDenied` errors.

export interface BrowserHostFetchRequest {
  readonly url: string;
  readonly method: string;
  readonly headers: ReadonlyArray<readonly [string, string]>;
  readonly bodyBase64?: string | undefined;
  readonly bodyText?: string | undefined;
}

export interface BrowserHostFetchResponse {
  readonly status: number;
  readonly headers: ReadonlyArray<readonly [string, string]>;
  readonly bodyText?: string | undefined;
  readonly bodyBase64?: string | undefined;
}

export interface BrowserVmHostCallbacks {
  readonly writeStdout: (text: string) => void;
  readonly writeStderr: (text: string) => void;
  readonly currentTimeMillis: () => number;
  readonly currentTimeNanos: () => number;
  readonly monotonicTimeNanos: () => number;
  readonly randomNext: () => number;
  readonly fetch?: (req: BrowserHostFetchRequest) => BrowserHostFetchResponse;
}

export interface BrowserHostOptions {
  readonly onStdout: (text: string) => void;
  readonly onStderr: (text: string) => void;
  readonly fetchImpl?: ((req: BrowserHostFetchRequest) => BrowserHostFetchResponse) | undefined;
}

/** Generates a uniform `[0, 1)` double using `crypto.getRandomValues` when available. */
export const browserRandomNext = (): number => {
  if (typeof crypto !== "undefined" && typeof crypto.getRandomValues === "function") {
    const words = new Uint32Array(2);
    crypto.getRandomValues(words);
    const hi = (words[0] ?? 0) >>> 5;
    const lo = (words[1] ?? 0) >>> 6;
    return (hi * 67108864 + lo) / 2 ** 53;
  }
  return Math.random();
};

/** Monotonic timestamp in nanoseconds from `performance.now()` (falling back to `Date.now()`). */
export const browserMonotonicNanos = (): number => {
  const ms = typeof performance !== "undefined" && typeof performance.now === "function"
    ? performance.now()
    : Date.now();
  return Math.max(0, Math.floor(ms * 1_000_000));
};

const defaultWorkerSyncFetch = (req: BrowserHostFetchRequest): BrowserHostFetchResponse => {
  if (typeof XMLHttpRequest !== "function") {
    throw new Error("synchronous worker fetch is unavailable in this environment");
  }
  const xhr = new XMLHttpRequest();
  xhr.open(req.method, req.url, false);
  for (const [k, v] of req.headers) {
    xhr.setRequestHeader(k, v);
  }
  xhr.send(req.bodyText ?? null);
  const rawHeaders = xhr.getAllResponseHeaders().trim();
  const headers: Array<readonly [string, string]> = rawHeaders.length === 0
    ? []
    : rawHeaders.split(/\r?\n/).flatMap((line) => {
        const idx = line.indexOf(":");
        if (idx <= 0) return [];
        return [[line.slice(0, idx).trim().toLowerCase(), line.slice(idx + 1).trim()] as const];
      });
  return {
    status: xhr.status,
    headers,
    bodyText: xhr.responseText,
  };
};

/** Builds the JS callback object passed to `ReplVmSession.set_host_callbacks`. */
export const createBrowserVmHost = (options: BrowserHostOptions): BrowserVmHostCallbacks => ({
  writeStdout: options.onStdout,
  writeStderr: options.onStderr,
  currentTimeMillis: () => Date.now(),
  currentTimeNanos: () => Date.now() * 1_000_000,
  monotonicTimeNanos: browserMonotonicNanos,
  randomNext: browserRandomNext,
  fetch: options.fetchImpl ?? defaultWorkerSyncFetch,
});
