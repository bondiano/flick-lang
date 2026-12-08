// Effect's `Boolean` for the bindings of the standard library (`Bool`).
import { Boolean as Bool } from "effect";

export * from "effect/Boolean";

export const flickAnd = (that: boolean, self: boolean): boolean => Bool.and(self, that);
export const flickNand = (that: boolean, self: boolean): boolean => Bool.nand(self, that);
export const flickOr = (that: boolean, self: boolean): boolean => Bool.or(self, that);
export const flickNor = (that: boolean, self: boolean): boolean => Bool.nor(self, that);
export const flickXor = (that: boolean, self: boolean): boolean => Bool.xor(self, that);
export const flickEqv = (that: boolean, self: boolean): boolean => Bool.eqv(self, that);
export const flickImplies = (that: boolean, self: boolean): boolean => Bool.implies(self, that);
export const flickMatch = <A>(cases: { readonly onFalse: () => A; readonly onTrue: () => A }, self: boolean): A =>
  Bool.match(self, cases);
