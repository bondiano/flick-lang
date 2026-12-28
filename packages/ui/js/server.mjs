import { checked } from './state.mjs';

// Each iterator belongs to one request. State is sent before the markup it
// describes. Returning early does not evaluate the view or start client work.
export function* streamRoot(document, app, root, model = app.init) {
  yield checked(document.state(app)(root)(model));
  yield checked(document.markup(app)(root)(model));
}

export function renderRoot(...args) {
  return Array.from(streamRoot(...args)).join('');
}

// A Fetch response body for one asynchronous, request-owned model. Register
// resource cleanup on the signal passed to load. Finish, failure, cancellation
// and disconnect all end the same scope, even during a pending load.
export function responseStream(document, app, root, load, requestSignal) {
  const scope = new AbortController();
  const encoder = new TextEncoder();
  let chunks;
  let disconnect;
  function release(reason) {
    requestSignal?.removeEventListener('abort', disconnect);
    scope.abort(reason);
    chunks?.return();
  }
  return new ReadableStream({
    start(controller) {
      disconnect = () => {
        controller.error(requestSignal.reason);
        release(requestSignal.reason);
      };
      if (requestSignal?.aborted) disconnect();
      else requestSignal?.addEventListener('abort', disconnect, { once: true });
    },
    async pull(controller) {
      try {
        const first = !chunks;
        if (first) {
          const model = await load(scope.signal);
          if (scope.signal.aborted) return;
          chunks = streamRoot(document, app, root, model);
        }
        controller.enqueue(encoder.encode(chunks.next().value));
        if (!first) {
          controller.close();
          release();
        }
      } catch (error) {
        if (scope.signal.aborted) return;
        controller.error(error);
        release(error);
      }
    },
    cancel: release,
  }, { highWaterMark: 0 });
}
