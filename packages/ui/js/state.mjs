// Functions come from one Flick build. Constructor IDs can differ across
// builds, so the host never interprets a user-defined ADT.
export function checked(result) {
  if (result._tag !== 'Success') throw new Error(result.failure);
  return result.success;
}

export function snapshot(app, root, model) {
  return checked(app.encode(root)(model));
}

export function restore(app, root, text) {
  return checked(app.decode(root)(text));
}
