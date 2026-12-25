// WebSockets of an HTTP server: `Http.ServerResponse.websocket` answers a
// request with the connection Effect upgrades, and the Flick handler serves
// it in a fiber of the request's own, so that its failure ends that
// connection alone. `Http.WebSocket` sends and receives its messages.
import { Effect, Fiber, Option } from "effect";
import { HttpServerRequest } from "effect/http/HttpServerRequest";
import * as Response from "effect/http/HttpServerResponse";
import { CloseEvent, type Reader, type Socket, type SocketError, type Writer } from "effect/socket/Socket";

import { tag } from "@flick-lang/runtime/tags";
import type { Data } from "../../data.ts";
import { CurrentServerShutdown } from "./HttpServer.ts";

/** A Flick handler of a connection, as JS gets it: an Effect per message operation. */
export type OnSocket = (socket: unknown) => Effect.Effect<unknown, unknown, unknown>;

const ERROR = /*#__PURE__*/ tag("Http.WebSocket.WebSocketError.WebSocketError");
const TEXT = /*#__PURE__*/ tag("Http.WebSocket.Message.Text");
const BINARY = /*#__PURE__*/ tag("Http.WebSocket.Message.Binary");

/** The Flick `WebSocketError` of a failure of the connection. */
const toFlick = (error: unknown): Data => ({ _tag: ERROR, _0: String(error) });

/** The Flick `Message` of a frame: text, or bytes. */
const message = (frame: string | Uint8Array): Data =>
  typeof frame === "string" ? { _tag: TEXT, _0: frame } : { _tag: BINARY, _0: Array.from(frame) };

/**
 * Whether a close of `code` ends the connection normally, so that `receive`
 * answers `None`: 1000 and 1001 are a close, 1005 and 1006 a connection that
 * went without one, and 3000-4999 are the application's own. The Go runtime's
 * `orderlyClose` has the same table, so a protocol error or a message over the
 * limit fails the same way on both.
 */
const orderlyClose = (code: number): boolean =>
  code === 1000 || code === 1001 || code === 1005 || code === 1006 || (code >= 3000 && code <= 4999);

/** Whether a pull failed because the connection ended normally, not because it broke. */
const closed = (error: SocketError): boolean => {
  const reason = error.reason;
  if (reason._tag !== "SocketCloseError") return false;
  return orderlyClose(reason.code);
};

/** Whether a comma-separated header lists `token`, ignoring case. */
const hasToken = (header: string, token: string): boolean =>
  header.split(",").some((part) => part.trim().toLowerCase() === token);

/** Whether the headers ask for a WebSocket, not another upgrade. */
export const isWebSocketUpgrade = (headers: { readonly [key: string]: string }): boolean =>
  hasToken(headers["upgrade"] ?? "", "websocket") && hasToken(headers["connection"] ?? "", "upgrade");

/**
 * A connection a handler serves: the reader the handshake completed for, and
 * the writer. A pull coalesces the frames that arrived together, so the ones
 * after the first wait here until the handler asks for them.
 */
export class WebSocket {
  readonly #reader: Reader;
  readonly #writer: Writer;
  readonly #pending: Array<string | Uint8Array> = [];
  // reading is held while a fiber pulls, so that two fibers never interleave.
  #reading = false;
  #closed = false;

  constructor(reader: Reader, writer: Writer) {
    this.#reader = reader;
    this.#writer = writer;
  }

  /** The next message, or `None` once the connection closed. */
  receive(): Effect.Effect<Option.Option<Data>, Data> {
    return Effect.suspend(() => {
      if (this.#reading) {
        return Effect.fail(toFlick(new Error("another fiber of the handler reads this connection")));
      }
      const buffered = this.#pending.shift();
      if (buffered !== undefined) return Effect.succeed(Option.some(message(buffered)));
      this.#reading = true;
      return Effect.ensuring(
        Effect.map(this.#frame(), Option.map(message)),
        Effect.sync(() => { this.#reading = false; }),
      );
    });
  }

  /** The next frame, `None` once the connection closed. */
  #frame(): Effect.Effect<Option.Option<string | Uint8Array>, Data> {
    const pulled = Effect.map(this.#reader.pull, (batch): Option.Option<string | Uint8Array> => {
      const [first, ...rest] = batch;
      for (const frame of rest) this.#pending.push(frame);
      return Option.some(first);
    });
    return Effect.catch(pulled, (error: SocketError) =>
      closed(error) ? Effect.succeed<Option.Option<string | Uint8Array>>(Option.none()) : Effect.fail(toFlick(error)),
    );
  }

  /** Sends `text` as a text message. */
  sendText(text: string): Effect.Effect<void, Data> {
    return this.#send(text);
  }

  /** Sends `bytes` as a binary message; each element is a byte, 0 to 255. */
  sendBytes(bytes: ReadonlyArray<number>): Effect.Effect<void, Data> {
    return this.#send(Uint8Array.from(bytes));
  }

  /** Writes a message, failing once the close frame went out. */
  #send(data: string | Uint8Array): Effect.Effect<void, Data> {
    return Effect.suspend(() => {
      if (this.#closed) return Effect.fail(toFlick(new Error("the connection is closed")));
      return Effect.mapError(this.#writer.write(data), toFlick);
    });
  }

  /** Closes the connection with the code 1000. */
  close(): Effect.Effect<void> {
    return Effect.suspend(() => {
      if (this.#closed) return Effect.void;
      this.#closed = true;
      return Effect.catch(Effect.asVoid(this.#writer.write(new CloseEvent(1000))), () => Effect.void);
    });
  }
}

/** What a request that cannot be taken over is answered with. */
const REFUSED = /*#__PURE__*/ Response.empty({ status: 400 });

/**
 * `Http.ServerResponse.websocket on_socket`: the request's connection becomes
 * a WebSocket whose messages `on_socket` answers, in a fiber of the request's
 * scope. The request lives as long as that fiber, so the socket stays open
 * and the server's shutdown closes it.
 */
export const flickWebsocket = (onSocket: OnSocket) =>
  Effect.gen(function* () {
    const request = yield* Effect.service(HttpServerRequest);
    if (!isWebSocketUpgrade(request.headers)) return REFUSED;
    const upgraded = yield* Effect.result(request.upgrade);
    if (upgraded._tag === "Failure") return REFUSED;
    const socket: Socket = upgraded.success;
    const reader = yield* Effect.result(socket.reader);
    if (reader._tag === "Failure") return REFUSED;
    const written = yield* Effect.result(socket.writer);
    if (written._tag === "Failure") return REFUSED;
    const writer = written.success;
    const ws = new WebSocket(reader.success, writer);
    // A handler's failure is its connection's: `Exit` keeps it from the server.
    const served = yield* Effect.forkScoped(Effect.ensuring(Effect.exit(onSocket(ws)), ws.close()));
    const shutdown = yield* Effect.service(CurrentServerShutdown);
    const stop = () => Effect.ensuring(ws.close(), Fiber.interrupt(served));
    const detach = shutdown?.onStop(stop);
    if (shutdown?.closing()) yield* stop();
    yield* Effect.ensuring(Fiber.await(served), Effect.sync(() => { detach?.(); }));
    return /*#__PURE__*/ Response.empty({ status: 101 });
  });

/** `Http.WebSocket.send_text socket text`. */
export const flickSendText = (socket: WebSocket, text: string) => socket.sendText(text);

/** `Http.WebSocket.send_bytes socket bytes`. */
export const flickSendBytes = (socket: WebSocket, bytes: ReadonlyArray<number>) => socket.sendBytes(bytes);

/** `Http.WebSocket.receive socket`. */
export const flickReceive = (socket: WebSocket) => socket.receive();

/** `Http.WebSocket.close socket`. */
export const flickClose = (socket: WebSocket) => socket.close();
