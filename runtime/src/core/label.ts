/** A user-defined `@label` type keeps its prototype and any existing label. */
export const label = <A extends object>(name: string, value: A): A => {
  if (Reflect.get(value, "label") !== undefined) return value;
  const labelled = { ...value, label: name };
  const prototype: unknown = Object.getPrototypeOf(value);
  if (prototype === null || typeof prototype === "object" || typeof prototype === "function")
    Object.setPrototypeOf(labelled, prototype);
  return Object.freeze(labelled);
};
