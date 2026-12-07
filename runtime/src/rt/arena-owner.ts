// Arena storage belongs to an opaque owner and retires after its finalizers.
// Both runtime adapters use the same lifecycle; allocation stays independently
// removable from programs that never make an arena.
import { Arena } from "../core/Arena.ts";
import { currentCtx } from "./fiber.ts";
import { arenaOwnerHooks } from "./owner.ts";

const storage = /*#__PURE__*/ new WeakMap<object, Array<Arena> | null>();

const retired = (o: object): boolean => "arenas" in o && o.arenas === 2;

export const arenasClosed = (owner: object): boolean => storage.get(owner) === null || retired(owner);

export const closeArenas = (owner: object): void => {
  const arenas = storage.get(owner);
  storage.set(owner, null);
  if (arenas) for (const arena of arenas) arena.close();
};

arenaOwnerHooks.close = closeArenas;

export const ownedArena = (owner: object): Arena => {
  let arenas = storage.get(owner);
  if (arenas === null || retired(owner)) throw new Error("arena owner is closed");
  if (arenas === undefined) storage.set(owner, (arenas = []));
  const arena = new Arena();
  arenas.push(arena);
  return arena;
};

/** `Arena.make ()`: allocation belongs to the compiler-selected owner. */
export const arenaMake = (): Arena => {
  const owner = currentCtx().owner;
  if (owner === undefined) throw new Error("arena requires a scope owner");
  const arena = ownedArena(owner);
  owner.arenas = 1;
  return arena;
};
