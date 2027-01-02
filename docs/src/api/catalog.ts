// Build-time loader and link resolver for `docs/.generated/api.json`.
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";

import {
  assignStdCategory,
  computeModuleAnchors,
  OFFICIAL_DOC_PACKAGES,
  PACKAGE_META,
  STD_CATEGORIES,
  summarizeDoc,
} from "../../scripts/api-meta.mjs";

export { assignStdCategory, computeModuleAnchors, OFFICIAL_DOC_PACKAGES, PACKAGE_META, STD_CATEGORIES, summarizeDoc };

export interface TypeToken {
  readonly kind: "text" | "keyword" | "punct" | "var" | "literal" | "ref";
  readonly text: string;
  readonly module?: string;
  readonly name?: string;
}

export interface DocSignature {
  readonly text: string;
  readonly tokens: ReadonlyArray<TypeToken>;
}

export interface DocTypeRef {
  readonly module: string;
  readonly name: string;
}

export interface DocInstance {
  readonly module: string;
  readonly implicit?: boolean;
  readonly text: string;
  readonly context?: ReadonlyArray<DocSignature>;
  readonly head: DocSignature;
  readonly class_ref: DocTypeRef;
  readonly target_types?: ReadonlyArray<DocTypeRef>;
}

export interface DocField {
  readonly name: string;
  readonly optional?: boolean;
  readonly mode: "plain" | "mutable" | "atomic";
  readonly signature: DocSignature;
  readonly doc?: string;
}

export interface DocConstructor {
  readonly name: string;
  readonly signature: DocSignature;
  readonly doc?: string;
  readonly source_url?: string;
}

export interface DocKindMember {
  readonly name: string;
  readonly kind: DocSignature;
  readonly doc?: string;
}

export interface DocType {
  readonly name: string;
  readonly form:
    | "adt"
    | "error"
    | "alias"
    | "opaque"
    | "kind"
    | "type_let"
    | "module_contract"
    | "module_signature"
    | "nominal";
  readonly kind: DocSignature;
  readonly variance?: string;
  readonly ownership: "unrestricted" | "affine" | "linear";
  readonly doc?: string;
  readonly source_url?: string;
  readonly origin_module: string;
  readonly via?: ReadonlyArray<string>;
  readonly reexport?: boolean;
  readonly hidden?: boolean;
  readonly params?: ReadonlyArray<string>;
  readonly alias_body?: DocSignature;
  readonly fields?: ReadonlyArray<DocField>;
  readonly constructors?: ReadonlyArray<DocConstructor>;
  readonly kind_members?: ReadonlyArray<DocKindMember>;
  readonly kind_declaration?: string;
  readonly contract_code?: string;
  readonly expanded_signature?: string;
  readonly instances?: ReadonlyArray<DocInstance>;
}

export interface DocMethod {
  readonly name: string;
  readonly signature: DocSignature;
  readonly has_default?: boolean;
  readonly doc?: string;
  readonly source_url?: string;
}

export interface DocClass {
  readonly name: string;
  readonly params?: ReadonlyArray<string>;
  readonly supers?: ReadonlyArray<DocSignature>;
  readonly fundeps?: ReadonlyArray<string>;
  readonly derive?: boolean;
  readonly variance?: string;
  readonly doc?: string;
  readonly source_url?: string;
  readonly origin_module: string;
  readonly via?: ReadonlyArray<string>;
  readonly reexport?: boolean;
  readonly hidden?: boolean;
  readonly methods: ReadonlyArray<DocMethod>;
  readonly implementors?: ReadonlyArray<DocInstance>;
}

export interface DocOperation {
  readonly name: string;
  readonly signature: DocSignature;
  readonly op_class: "tail" | "abort" | "control";
  readonly doc?: string;
}

export interface DocService {
  readonly name: string;
  readonly params?: ReadonlyArray<string>;
  readonly effect?: boolean;
  readonly doc?: string;
  readonly source_url?: string;
  readonly origin_module: string;
  readonly via?: ReadonlyArray<string>;
  readonly reexport?: boolean;
  readonly hidden?: boolean;
  readonly operations: ReadonlyArray<DocOperation>;
}

export interface DocEffects {
  readonly pure: boolean;
  readonly polymorphic_services?: boolean;
  readonly polymorphic_errors?: boolean;
  readonly services?: ReadonlyArray<DocTypeRef>;
  readonly errors?: ReadonlyArray<DocTypeRef>;
}

export interface DocValue {
  readonly name: string;
  readonly decl_kind: "let" | "foreign" | "blocked";
  readonly signature: DocSignature;
  readonly effects: DocEffects;
  readonly blocked?: string;
  readonly server_fn?: boolean;
  readonly doc?: string;
  readonly source_url?: string;
  readonly origin_module: string;
  readonly via?: ReadonlyArray<string>;
  readonly reexport?: boolean;
  readonly hidden?: boolean;
}

export interface DocModule {
  readonly name: string;
  readonly package: string;
  readonly doc?: string;
  readonly source_url?: string;
  readonly hidden?: boolean;
  readonly prelude?: boolean;
  readonly std_prelude?: boolean;
  readonly when?: string;
  readonly types: ReadonlyArray<DocType>;
  readonly classes: ReadonlyArray<DocClass>;
  readonly services: ReadonlyArray<DocService>;
  readonly values: ReadonlyArray<DocValue>;
}

export interface DocPackage {
  readonly name: string;
  readonly modules: ReadonlyArray<string>;
}

export interface DocCatalog {
  readonly schema_version: number;
  readonly packages: ReadonlyArray<DocPackage>;
  readonly modules: ReadonlyArray<DocModule>;
}

export interface ModuleAnchors {
  readonly types: ReadonlyMap<string, string>;
  readonly classes: ReadonlyMap<string, string>;
  readonly services: ReadonlyMap<string, string>;
  readonly values: ReadonlyMap<string, string>;
}

export interface IndexedCatalog {
  readonly raw: DocCatalog;
  readonly visibleModules: ReadonlyArray<DocModule>;
  readonly hiddenModules: ReadonlyArray<DocModule>;
  readonly byName: ReadonlyMap<string, DocModule>;
  readonly bySlug: ReadonlyMap<string, DocModule>;
  readonly anchorsByModule: ReadonlyMap<string, ModuleAnchors>;
  /** Maps canonical `(origin_module, item_name)` -> `(display_module, anchor)` for cross-links. */
  readonly typeTargets: ReadonlyMap<string, { readonly module: string; readonly anchor: string }>;
  readonly packagesOrdered: ReadonlyArray<{
    readonly name: string;
    readonly modules: ReadonlyArray<DocModule>;
    readonly symbolCount: number;
  }>;
  readonly stdByCategory: ReadonlyArray<{
    readonly id: string;
    readonly en: string;
    readonly ru: string;
    readonly descEn: string;
    readonly descRu: string;
    readonly modules: ReadonlyArray<DocModule>;
  }>;
}

const docsRoot = (): string => {
  const cwd = process.cwd();
  if (existsSync(path.join(cwd, "astro.config.mjs"))) return cwd;
  return path.join(cwd, "docs");
};

let cachedCatalog: IndexedCatalog | null = null;

export const loadCatalog = (): IndexedCatalog => {
  if (cachedCatalog !== null) return cachedCatalog;
  const apiPath = path.join(docsRoot(), ".generated/api.json");
  const raw: DocCatalog = existsSync(apiPath)
    ? (JSON.parse(readFileSync(apiPath, "utf8")) as DocCatalog)
    : { schema_version: 1, packages: [], modules: [] };

  const visibleModules = raw.modules.filter((m) => !m.hidden);
  const hiddenModules = raw.modules.filter((m) => Boolean(m.hidden));
  const byName = new Map<string, DocModule>();
  const bySlug = new Map<string, DocModule>();
  const anchorsByModule = new Map<string, ModuleAnchors>();
  const typeTargets = new Map<string, { readonly module: string; readonly anchor: string }>();

  for (const mod of raw.modules) {
    byName.set(mod.name, mod);
    bySlug.set(mod.name.toLowerCase(), mod);
    const anchors = computeModuleAnchors(mod);
    anchorsByModule.set(mod.name, anchors);
  }

  // Register public direct definitions first, then re-exports (so types defined
  // in private modules like `List.Core` or `Chunk.Core` link to their public
  // facade `List` / `Chunk`!).
  const registerTarget = (key: string, modName: string, anchor: string, overwrite: boolean) => {
    if (overwrite || !typeTargets.has(key)) {
      typeTargets.set(key, { module: modName, anchor });
    }
  };

  for (const mod of visibleModules) {
    const anchors = anchorsByModule.get(mod.name)!;
    for (const ty of mod.types) {
      if (ty.hidden) continue;
      const anchor = anchors.types.get(ty.name)!;
      registerTarget(`${mod.name}.${ty.name}`, mod.name, anchor, !ty.reexport);
      registerTarget(`${ty.origin_module}.${ty.name}`, mod.name, anchor, !ty.reexport);
    }
    for (const cls of mod.classes) {
      if (cls.hidden) continue;
      const anchor = anchors.classes.get(cls.name)!;
      registerTarget(`${mod.name}.${cls.name}`, mod.name, anchor, !cls.reexport);
      registerTarget(`${cls.origin_module}.${cls.name}`, mod.name, anchor, !cls.reexport);
    }
    for (const svc of mod.services) {
      if (svc.hidden) continue;
      const anchor = anchors.services.get(svc.name)!;
      registerTarget(`${mod.name}.${svc.name}`, mod.name, anchor, !svc.reexport);
      registerTarget(`${svc.origin_module}.${svc.name}`, mod.name, anchor, !svc.reexport);
    }
  }

  const byPkg = new Map<string, DocModule[]>();
  for (const mod of visibleModules) {
    const list = byPkg.get(mod.package) ?? [];
    list.push(mod);
    byPkg.set(mod.package, list);
  }
  const orderedNames = [
    ...OFFICIAL_DOC_PACKAGES.filter((p) => byPkg.has(p)),
    ...[...byPkg.keys()].filter((p) => !OFFICIAL_DOC_PACKAGES.includes(p)).sort(),
  ];
  const packagesOrdered = orderedNames.map((name) => {
    const mods = (byPkg.get(name) ?? []).sort((a, b) => a.name.localeCompare(b.name));
    const symbolCount = mods.reduce(
      (sum, m) =>
        sum +
        m.types.filter((x) => !x.hidden).length +
        m.classes.filter((x) => !x.hidden).length +
        m.services.filter((x) => !x.hidden).length +
        m.values.filter((x) => !x.hidden).length,
      0,
    );
    return { name, modules: mods, symbolCount };
  });

  const stdMods = byPkg.get("std") ?? [];
  const catBuckets = new Map<string, DocModule[]>();
  for (const mod of stdMods) {
    const cat = assignStdCategory(mod.name);
    const bucket = catBuckets.get(cat) ?? [];
    bucket.push(mod);
    catBuckets.set(cat, bucket);
  }
  const stdByCategory = STD_CATEGORIES.map((cat) => ({
    ...cat,
    modules: (catBuckets.get(cat.id) ?? []).sort((a, b) => a.name.localeCompare(b.name)),
  })).filter((cat) => cat.modules.length > 0);

  cachedCatalog = {
    raw,
    visibleModules,
    hiddenModules,
    byName,
    bySlug,
    anchorsByModule,
    typeTargets,
    packagesOrdered,
    stdByCategory,
  };
  return cachedCatalog;
};

export const apiPrefix = (base: string, ru: boolean): string =>
  `${base.replace(/\/$/, "")}${ru ? "/ru" : ""}/api`;

export const moduleHref = (base: string, ru: boolean, moduleName: string): string =>
  `${apiPrefix(base, ru)}/${moduleName.toLowerCase()}/`;

export const packageHref = (base: string, ru: boolean, pkgName: string): string =>
  `${apiPrefix(base, ru)}/packages/${pkgName.toLowerCase()}/`;

export const resolveTypeHref = (
  catalog: IndexedCatalog,
  base: string,
  ru: boolean,
  moduleName: string,
  itemName: string,
): string | null => {
  const hit = catalog.typeTargets.get(`${moduleName}.${itemName}`);
  if (hit !== undefined) {
    return `${moduleHref(base, ru, hit.module)}#${hit.anchor}`;
  }
  const mod = catalog.byName.get(moduleName);
  if (mod !== undefined && !mod.hidden) {
    return moduleHref(base, ru, mod.name);
  }
  return null;
};

export const packageMeta = (pkgName: string) =>
  PACKAGE_META[pkgName as keyof typeof PACKAGE_META] ?? {
    en: pkgName,
    ru: pkgName,
    descEn: `Public API for package \`${pkgName}\`.`,
    descRu: `Публичный API пакета \`${pkgName}\`.`,
    line: "violet",
  };
