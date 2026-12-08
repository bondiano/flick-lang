// Bridge hook for `Atom.query_stream` when an adapter-owned `Stream` (such as
// `Stream.from_pubsub`) is passed into the native atom registry. Kept in a
// separate module so the adapter bridge does not load React.
export const streamHooks: {
  each: ((stream: unknown, element: (value: unknown) => void) => unknown) | undefined;
} = { each: undefined };
