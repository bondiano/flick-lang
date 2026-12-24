export declare let factoryCalls: number;
export declare let promisesMade: number;
export declare const counted: (n: number) => any;
export declare const later: (n: number) => Promise<number>;
export declare const fail: (message: string) => never;
export declare const reject: (message: string) => Promise<never>;
export declare const log: (text: string) => number;
export declare const readText: (path: string, signal: AbortSignal) => Promise<string>;
export declare const fetchUser: (id: number) => any;
export declare const lookup: (key: string) => string | null;
export declare const greet: (name: string, greeting?: string) => string;
export declare const sum: (...xs: number[]) => number;
export declare const combine: (f: any, a: any, b: any) => any;
export declare const combineThree: (f: (a: number, b: number, c: number) => number, a: number, b: number, c: number) => number;
export declare const sameCallback: (left: (value: string) => string, right: (value: string) => string) => boolean;
export declare const twice: (f: any) => any;
export declare const awaitBoth: (f: any) => Promise<number>;
export declare const emitter: () => any;
export declare const on: (e: any, fn: any) => void;
export declare const off: (e: any, fn: any) => void;
export declare const emit: (e: any, event: any) => void;
export declare const getter: () => any;
export declare const withFunction: () => any;
export declare const cyclic: () => any;
export declare const shared: () => any;
export declare const trap: () => any;
export declare const deep: (n: number) => any;
export declare const sortInPlace: (xs: number[]) => number[];
export declare const kept: () => number[];
export declare const spoil: () => void;
export declare const rename: (user: { name: string; tags: string[] }) => void;
export declare const pushInto: (f: () => number[]) => number;

export interface CopyDeep {
  _tag: string;
  _0?: CopyDeep[];
}
export declare const copyDeep: (depth: number, leaf: CopyDeep, branch: CopyDeep) => CopyDeep;
export declare const copyDeepDepth: (value: CopyDeep) => number;
export declare const spoilDeep: (value: CopyDeep) => number;
export declare const copyDeepCallbackArg: (callback: (value: CopyDeep) => number, leaf: CopyDeep, branch: CopyDeep) => number;
export declare const copyDeepCallbackResult: (callback: (unit: undefined) => CopyDeep) => number;
export declare const copyDeepEffect: (value: CopyDeep) => import("@flick-lang/effect-ts").Effect.Effect<CopyDeep>;
export declare const copyDeepAsync: (depth: number, leaf: CopyDeep, branch: CopyDeep) => Promise<CopyDeep>;

export interface Handle {
  name: string;
  open: boolean;
}
export declare const openHandle: (name: string) => Handle;
export declare const readHandle: (handle: Handle, line: number) => string;
export declare const closeHandle: (handle: Handle) => string;
