/* oxlint-disable typescript/no-unsafe-type-assertion -- the values of atoms are what they were made with */
// `Ui.Server.stream` on Flick's own runtime, returning a native rt stream:
// the shell with a suspended view's fallback first, then the serializable
// task's value, then its markup; an error after the shell fails the stream;
// cancelling it releases what it watched, once.
import assert from "node:assert/strict";
import { test } from "node:test";

import { uiText } from "../src/ui/react/nodes.ts";
import { atomPending, atomSerializableTask, atomTask } from "../src/rt/atoms/atom.ts";
import { type Atom, Registry } from "../src/rt/atoms/registry.ts";
import { READ, REGISTRY } from "../src/rt/atoms/services.ts";
import { type Run, Under, currentCtx, extend } from "../src/rt/fiber.ts";
import { implementation } from "../src/rt/handle.ts";
import * as Deferred from "../src/rt/effect/Deferred.ts";
import { Owner, close } from "../src/rt/owner.ts";
import { succeeded } from "../src/rt/cause.ts";
import { describeDefect } from "../src/rt/describe.ts";
import { schemaString } from "../src/rt/schema.ts";
import { type RtStream, asChunk, isStep, toPullScoped } from "../src/rt/stream/pull_core.ts";
import { runCollect } from "../src/rt/stream/stream_core.ts";
import { tag } from "../src/tags.ts";
import { uiRender, uiSuspended } from "../src/rt/ui/views.ts";
import { uiServerStream } from "../src/rt/ui/server.ts";
import { root } from "./rt-support.ts";

const LOADED = tag("ui/Atom.Async.Loaded");

/** `Atom.ready` in a view: the loaded value, or the pending read a suspended view shows its fallback for. */
const ready = (atom: Atom): unknown => {
  const value = (implementation(READ) as { get(a: Atom): unknown }).get(atom);
  return Reflect.get(Object(value), "_tag") === LOADED ? Reflect.get(Object(value), "_0") : atomPending();
};

const renderStream = (view: Parameters<typeof uiRender>[0]): RtStream =>
  uiServerStream("app", uiRender(view, undefined));

test("the shell with the fallback comes first, then the task's state, then its markup", async () => {
  const gate = Deferred.make();
  const user = atomSerializableTask("App.user", schemaString, atomTask(() => Deferred.await(gate)) as Atom<object>);
  const view = uiSuspended(() => uiText("failed"), uiText("waiting"), () => uiText(`hello ${String(ready(user))}`));
  setTimeout(() => Deferred.succeed("ann")(gate), 20);
  const exit = await root(() => {
    const registry = new Registry(currentCtx());
    return new Under(extend(currentCtx(), REGISTRY, { registry }), () => runCollect(renderStream(view)));
  });
  assert.equal(exit.cause, undefined);
  const text = (exit.value as ReadonlyArray<string>).join("");
  const shell = text.indexOf("waiting");
  const state = text.indexOf('{"key":"App.user","value":"ann"}');
  const markup = text.indexOf("hello ann");
  assert.ok(text.startsWith('<div id="app" data-flick-ssr="">'), text);
  assert.ok(shell >= 0 && state > shell && markup > state, text);
});

test("an error in a view after the shell fails the stream", async () => {
  const gate = Deferred.make();
  const late = atomTask(() => Deferred.await(gate));
  const view = uiSuspended(() => uiText("failed"), uiText("waiting"), () => {
    ready(late);
    throw new Error("broken view");
  });
  setTimeout(() => Deferred.succeed("x")(gate), 20);
  const exit = await root(() => {
    const registry = new Registry(currentCtx());
    return new Under(extend(currentCtx(), REGISTRY, { registry }), () => runCollect(renderStream(view)));
  });
  assert.ok(exit.cause !== undefined);
  const first = exit.cause.reasons[0];
  assert.ok(first !== undefined && first._tag === "Die");
  assert.match(describeDefect(first.defect), /broken view/);
});

test("cancelling the stream releases the atoms it watched, once", async () => {
  const gate = Deferred.make();
  const late = atomTask(() => Deferred.await(gate));
  const view = uiSuspended(() => uiText("failed"), uiText("waiting"), () => uiText(String(ready(late))));
  const exit = await root(function* (): Run {
    const registry = new Registry(currentCtx());
    const ctx = extend(currentCtx(), REGISTRY, { registry });
    const scope = new Owner();
    const first = yield new Under(ctx, function* (): Run {
      const pull = toPullScoped(renderStream(view).ch, scope);
      const raw = pull();
      return isStep(raw) ? yield raw : raw;
    });
    assert.match(String(asChunk(first)[0]), /waiting/);
    const watched = (): number => [...registry.all()].filter((n) => n.atom === late).reduce((sum, n) => sum + n.listeners.size, 0);
    assert.equal(watched(), 1);
    yield close(scope, succeeded(undefined));
    yield close(scope, succeeded(undefined));
    assert.equal(watched(), 0);
    return undefined;
  });
  assert.equal(exit.cause, undefined);
});
