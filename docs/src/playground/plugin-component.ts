// Browser host for zero-WASI `flick:plugin@0.7.0` WebAssembly compiler plugins.
//
// Extracts the section-1 core module from a Component binary, verifies an
// optional SHA-256 pin, enforces the strict `flick:plugin/compiler@0.7.0`
// import allowlist (zero WASI / filesystem / network / DOM authority), and runs
// each plugin hook synchronously inside a fresh isolated WebAssembly instance.

import { extractCoreModule, makeMemory, type CabiMemory } from "./component-abi.ts";
import {
  arenaResultCodec,
  artifactListCodec,
  artifactResultCodec,
  blockFactsListCodec,
  blockListCodec,
  byteArrayCodec,
  bytesResultCodec,
  callSiteListCodec,
  checkArgsCodec,
  checkStructureArgsCodec,
  completeArgsCodec,
  completionListCodec,
  deriveArgsCodec,
  diagnosticListCodec,
  expandArgsCodec,
  formatArgsCodec,
  formatOptionCodec,
  highlightArgsCodec,
  highlightListCodec,
  hoverArgsCodec,
  hoverOptionCodec,
  pluginMetadataCodec,
  projectionListCodec,
  publishedListCodec,
} from "./plugin-component-codecs.ts";
import { sha256Hex } from "./component-types.ts";
import {
  ALLOWED_COMPILER_IMPORTS,
  buildCompilerImports,
  COMPILER_IMPORT_MODULE,
  lowerFlatBytes,
  lowerFlatString,
  NO_HOST,
  toSerdeResult,
  type JsCompilerPlugin,
  type PluginCompilerHost,
  type PluginCoreExports,
} from "./plugin-component-host.ts";

export type { JsCompilerPlugin, PluginCompilerHost };

export class PluginComponent implements JsCompilerPlugin {
  readonly id: string;
  readonly #module: WebAssembly.Module;

  private constructor(id: string, module: WebAssembly.Module) {
    this.id = id;
    this.#module = module;
  }

  /**
   * Verifies optional `expectedSha256`, extracts section-1 core module, enforces
   * the `flick:plugin/compiler@0.7.0`-only import allowlist, and compiles the
   * WebAssembly module once asynchronously.
   */
  static async load(id: string, componentBytes: Uint8Array, expectedSha256?: string): Promise<PluginComponent> {
    if (expectedSha256 !== undefined) {
      const actual = await sha256Hex(componentBytes);
      if (actual !== expectedSha256.toLowerCase()) {
        throw new Error(`Plugin "${id}" digest mismatch: expected ${expectedSha256}, got ${actual}`);
      }
    }
    const coreBytes = extractCoreModule(componentBytes);
    const copy = new Uint8Array(coreBytes.byteLength);
    copy.set(coreBytes);
    const module = await WebAssembly.compile(copy);
    for (const imp of WebAssembly.Module.imports(module)) {
      if (imp.module !== COMPILER_IMPORT_MODULE || !ALLOWED_COMPILER_IMPORTS.has(imp.name)) {
        throw new Error(
          `Plugin "${id}" requests disallowed import ${imp.module}#${imp.name} (only ${COMPILER_IMPORT_MODULE} is permitted)`,
        );
      }
    }
    return new PluginComponent(id, module);
  }

  #run<T>(host: PluginCompilerHost, invoke: (exports: PluginCoreExports, mem: CabiMemory) => T): T {
    let mem: CabiMemory | undefined;
    const imports = buildCompilerImports(this.id, host, () => mem);
    const instance = new WebAssembly.Instance(this.#module, imports);
    const exports = instance.exports as unknown as PluginCoreExports;
    mem = makeMemory(exports.memory, exports.cabi_realloc);
    return invoke(exports, mem);
  }

  metadata(): string {
    return this.#run(NO_HOST, (exports, mem) => {
      const retPtr = exports.metadata() >>> 0;
      try {
        return JSON.stringify(pluginMetadataCodec.lift(mem, retPtr));
      } finally {
        exports.cabi_post_metadata(retPtr);
      }
    });
  }

  collect(blocksJson: string, host: PluginCompilerHost): string {
    const blocks = JSON.parse(blocksJson) as ReadonlyArray<unknown>;
    return this.#run(host, (exports, mem) => {
      const listPtr = mem.alloc(blockListCodec.size, blockListCodec.align);
      blockListCodec.lower(mem, listPtr, blocks);
      const v = mem.view();
      const retPtr = exports.collect(v.getUint32(listPtr, true), v.getUint32(listPtr + 4, true)) >>> 0;
      try {
        return JSON.stringify(byteArrayCodec.lift(mem, retPtr));
      } finally {
        exports.cabi_post_collect(retPtr);
      }
    });
  }

  publish(stateJson: string): string {
    const state = JSON.parse(stateJson) as ReadonlyArray<number>;
    return this.#run(NO_HOST, (exports, mem) => {
      const [ptr, len] = lowerFlatBytes(mem, state);
      const retPtr = exports.publish(ptr, len) >>> 0;
      try {
        return JSON.stringify(publishedListCodec.lift(mem, retPtr));
      } finally {
        exports.cabi_post_publish(retPtr);
      }
    });
  }

  load(path: string, bytes: Uint8Array): string {
    return this.#run(NO_HOST, (exports, mem) => {
      const [pPtr, pLen] = lowerFlatString(mem, path);
      const [bPtr, bLen] = lowerFlatBytes(mem, bytes);
      const retPtr = exports.load(pPtr, pLen, bPtr, bLen) >>> 0;
      try {
        return JSON.stringify(toSerdeResult(arenaResultCodec.lift(mem, retPtr)));
      } finally {
        exports.cabi_post_load(retPtr);
      }
    });
  }

  transform(program: Uint8Array): string {
    return this.#run(NO_HOST, (exports, mem) => {
      const [ptr, len] = lowerFlatBytes(mem, program);
      const retPtr = exports.transform(ptr, len) >>> 0;
      try {
        return JSON.stringify(toSerdeResult(bytesResultCodec.lift(mem, retPtr)));
      } finally {
        exports.cabi_post_transform(retPtr);
      }
    });
  }

  emit(artifactsJson: string): string {
    const artifacts = JSON.parse(artifactsJson) as ReadonlyArray<unknown>;
    return this.#run(NO_HOST, (exports, mem) => {
      const boxPtr = mem.alloc(artifactListCodec.size, artifactListCodec.align);
      artifactListCodec.lower(mem, boxPtr, artifacts);
      const v = mem.view();
      const retPtr = exports.emit(v.getUint32(boxPtr, true), v.getUint32(boxPtr + 4, true)) >>> 0;
      try {
        return JSON.stringify(toSerdeResult(artifactResultCodec.lift(mem, retPtr)));
      } finally {
        exports.cabi_post_emit(retPtr);
      }
    });
  }

  expand(blockJson: string, stateJson: string, host: PluginCompilerHost): string {
    const block = JSON.parse(blockJson);
    const state = JSON.parse(stateJson) as ReadonlyArray<number>;
    return this.#run(host, (exports, mem) => {
      const argPtr = mem.alloc(expandArgsCodec.size, expandArgsCodec.align);
      expandArgsCodec.lower(mem, argPtr, { block, state });
      const retPtr = exports.expand(argPtr) >>> 0;
      try {
        return JSON.stringify(toSerdeResult(arenaResultCodec.lift(mem, retPtr)));
      } finally {
        exports.cabi_post_expand(retPtr);
      }
    });
  }

  complete(blockJson: string, stateJson: string, offset: number, member: boolean, host: PluginCompilerHost): string {
    const block = JSON.parse(blockJson);
    const state = JSON.parse(stateJson) as ReadonlyArray<number>;
    return this.#run(host, (exports, mem) => {
      const argPtr = mem.alloc(completeArgsCodec.size, completeArgsCodec.align);
      completeArgsCodec.lower(mem, argPtr, { block, state, offset, member });
      const retPtr = exports.complete(argPtr) >>> 0;
      try {
        return JSON.stringify(completionListCodec.lift(mem, retPtr));
      } finally {
        exports.cabi_post_complete(retPtr);
      }
    });
  }

  hover(blockJson: string, stateJson: string, offset: number, factsJson: string): string {
    const block = JSON.parse(blockJson);
    const state = JSON.parse(stateJson) as ReadonlyArray<number>;
    const facts = JSON.parse(factsJson) as ReadonlyArray<unknown>;
    return this.#run(NO_HOST, (exports, mem) => {
      const argPtr = mem.alloc(hoverArgsCodec.size, hoverArgsCodec.align);
      hoverArgsCodec.lower(mem, argPtr, { block, state, offset, facts });
      const retPtr = exports.hover(argPtr) >>> 0;
      try {
        return JSON.stringify(hoverOptionCodec.lift(mem, retPtr));
      } finally {
        exports.cabi_post_hover(retPtr);
      }
    });
  }

  highlight(blockJson: string, stateJson: string): string {
    const block = JSON.parse(blockJson);
    const state = JSON.parse(stateJson) as ReadonlyArray<number>;
    return this.#run(NO_HOST, (exports, mem) => {
      const argPtr = mem.alloc(highlightArgsCodec.size, highlightArgsCodec.align);
      highlightArgsCodec.lower(mem, argPtr, { block, state });
      const retPtr = exports.highlight(argPtr) >>> 0;
      try {
        return JSON.stringify(highlightListCodec.lift(mem, retPtr));
      } finally {
        exports.cabi_post_highlight(retPtr);
      }
    });
  }

  format(blockJson: string, stateJson: string, host: PluginCompilerHost): string {
    const block = JSON.parse(blockJson);
    const state = JSON.parse(stateJson) as ReadonlyArray<number>;
    return this.#run(host, (exports, mem) => {
      const argPtr = mem.alloc(formatArgsCodec.size, formatArgsCodec.align);
      formatArgsCodec.lower(mem, argPtr, { block, state });
      const retPtr = exports.format(argPtr) >>> 0;
      try {
        return JSON.stringify(formatOptionCodec.lift(mem, retPtr));
      } finally {
        exports.cabi_post_format(retPtr);
      }
    });
  }

  derive(
    targetJson: string,
    className: string,
    argsJson: string | null,
    moduleJson: string,
    stateJson: string,
    host: PluginCompilerHost,
  ): string {
    const target = JSON.parse(targetJson);
    const args = argsJson === null ? null : JSON.parse(argsJson);
    const module = JSON.parse(moduleJson) as ReadonlyArray<unknown>;
    const state = JSON.parse(stateJson) as ReadonlyArray<number>;
    return this.#run(host, (exports, mem) => {
      const argPtr = mem.alloc(deriveArgsCodec.size, deriveArgsCodec.align);
      deriveArgsCodec.lower(mem, argPtr, { target, className, args, module, state });
      const retPtr = exports.derive(argPtr) >>> 0;
      try {
        return JSON.stringify(toSerdeResult(arenaResultCodec.lift(mem, retPtr)));
      } finally {
        exports.cabi_post_derive(retPtr);
      }
    });
  }

  check(blockJson: string, stateJson: string, factsJson: string): string {
    const block = JSON.parse(blockJson);
    const state = JSON.parse(stateJson) as ReadonlyArray<number>;
    const facts = JSON.parse(factsJson) as ReadonlyArray<unknown>;
    return this.#run(NO_HOST, (exports, mem) => {
      const argPtr = mem.alloc(checkArgsCodec.size, checkArgsCodec.align);
      checkArgsCodec.lower(mem, argPtr, { block, state, facts });
      const retPtr = exports.check(argPtr) >>> 0;
      try {
        return JSON.stringify(diagnosticListCodec.lift(mem, retPtr));
      } finally {
        exports.cabi_post_check(retPtr);
      }
    });
  }

  check_structure(blockJson: string, factsJson: string): string {
    const block = JSON.parse(blockJson);
    const facts = JSON.parse(factsJson);
    return this.#run(NO_HOST, (exports, mem) => {
      const argPtr = mem.alloc(checkStructureArgsCodec.size, checkStructureArgsCodec.align);
      checkStructureArgsCodec.lower(mem, argPtr, { block, facts });
      const retPtr = exports["check-structure"](argPtr) >>> 0;
      try {
        return JSON.stringify(diagnosticListCodec.lift(mem, retPtr));
      } finally {
        exports["cabi_post_check-structure"](retPtr);
      }
    });
  }

  check_calls(callsJson: string, stateJson: string): string {
    const calls = JSON.parse(callsJson) as ReadonlyArray<unknown>;
    const state = JSON.parse(stateJson) as ReadonlyArray<number>;
    return this.#run(NO_HOST, (exports, mem) => {
      const callsBox = mem.alloc(callSiteListCodec.size, callSiteListCodec.align);
      callSiteListCodec.lower(mem, callsBox, calls);
      const [sPtr, sLen] = lowerFlatBytes(mem, state);
      const v = mem.view();
      const retPtr = exports["check-calls"](
        v.getUint32(callsBox, true),
        v.getUint32(callsBox + 4, true),
        sPtr,
        sLen,
      ) >>> 0;
      try {
        return JSON.stringify(diagnosticListCodec.lift(mem, retPtr));
      } finally {
        exports["cabi_post_check-calls"](retPtr);
      }
    });
  }

  project_facts(factsJson: string): string {
    const facts = JSON.parse(factsJson) as {
      readonly module: string;
      readonly blocks: ReadonlyArray<unknown>;
      readonly state: ReadonlyArray<number>;
      readonly calls: ReadonlyArray<unknown>;
    };
    return this.#run(NO_HOST, (exports, mem) => {
      const [mPtr, mLen] = lowerFlatString(mem, facts.module);
      const blocksBox = mem.alloc(blockFactsListCodec.size, blockFactsListCodec.align);
      blockFactsListCodec.lower(mem, blocksBox, facts.blocks);
      const [sPtr, sLen] = lowerFlatBytes(mem, facts.state);
      const callsBox = mem.alloc(callSiteListCodec.size, callSiteListCodec.align);
      callSiteListCodec.lower(mem, callsBox, facts.calls);
      const v = mem.view();
      const retPtr = exports["project-facts"](
        mPtr,
        mLen,
        v.getUint32(blocksBox, true),
        v.getUint32(blocksBox + 4, true),
        sPtr,
        sLen,
        v.getUint32(callsBox, true),
        v.getUint32(callsBox + 4, true),
      ) >>> 0;
      try {
        return JSON.stringify(projectionListCodec.lift(mem, retPtr));
      } finally {
        exports["cabi_post_project-facts"](retPtr);
      }
    });
  }
}
