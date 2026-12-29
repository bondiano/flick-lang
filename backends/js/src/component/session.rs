//! Optional `flick:backend/session@0.1.0` implementation for live Node.js REPL
//! sessions on Flick's own `rt` runtime.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::mem;

use flick_backend::session::{
    BackendSession, PhraseKind, PhraseOutput, PhraseRequest, SessionCapability, SessionConfig,
    SessionPlan,
};
use flick_backend::{Artifact, ArtifactKind, Diagnostic, OptionValue};
use flick_backend_support::sourcemap;
use flick_ir::{Expr, ExprKind, Item, ItemKind, Lit, Module, Param, Pat, Program, Stage, Stmt};

use super::{Javascript, emit, failure};
use crate::codegen::{self, EffectBridge, Known, Labels, Options, ident};

const RUNNER_SCRIPT: &str = "\
import { existsSync, lstatSync, mkdirSync, symlinkSync } from \"node:fs\";
import { dirname, join, resolve } from \"node:path\";

const isRuntimeDir = (dir) =>
  Boolean(dir) &&
  existsSync(join(dir, \"package.json\")) &&
  existsSync(join(dir, \"dist\", \"rt\", \"repl_session.js\"));

const walkAncestors = (start) => {
  if (!start) return null;
  let dir = resolve(start);
  for (;;) {
    const nm = join(dir, \"node_modules\", \"@flick-lang\", \"runtime\");
    if (isRuntimeDir(nm)) return nm;
    const rt = join(dir, \"runtime\");
    if (isRuntimeDir(rt)) return rt;
    const parent = dirname(dir);
    if (parent === dir) return null;
    dir = parent;
  }
};

const findRuntime = () => {
  if (isRuntimeDir(process.env.FLICK_RUNTIME_PATH)) return resolve(process.env.FLICK_RUNTIME_PATH);
  const root = process.env.FLICK_SESSION_PROJECT_ROOT;
  if (root) {
    for (const rel of [join(\"node_modules\", \"@flick-lang\", \"runtime\"), \"runtime\"]) {
      const candidate = join(root, rel);
      if (isRuntimeDir(candidate)) return resolve(candidate);
    }
  }
  const fromCwd = walkAncestors(process.env.FLICK_SESSION_CWD);
  if (fromCwd) return fromCwd;
  const fromExe = walkAncestors(process.env.FLICK_SESSION_EXE_DIR);
  if (fromExe) return fromExe;
  const stdPath = process.env.FLICK_STD_PATH;
  if (stdPath) {
    const candidate = resolve(stdPath, \"..\", \"..\", \"runtime\");
    if (isRuntimeDir(candidate)) return candidate;
  }
  return null;
};

const linkRuntime = () => {
  const runtimeDir = findRuntime();
  if (!runtimeDir) return;
  const scopeDir = join(process.cwd(), \"node_modules\", \"@flick-lang\");
  const linkPath = join(scopeDir, \"runtime\");
  try {
    lstatSync(linkPath);
    return;
  } catch {
    // link does not exist yet
  }
  mkdirSync(scopeDir, { recursive: true });
  symlinkSync(runtimeDir, linkPath, process.platform === \"win32\" ? \"junction\" : \"dir\");
};

linkRuntime();
const { startReplSession } = await import(\"@flick-lang/runtime/rt/repl_session\");
const idx = process.argv.indexOf(\"--protocol-version\");
const ver = idx >= 0 ? Number(process.argv[idx + 1]) : undefined;
startReplSession(Number.isFinite(ver) ? ver : undefined);
";

const LET_BANG_UNWRAP: &str = "__repl_let_bang_unwrap";
const LET_BANG_VAL: &str = "__repl_let_bang_val";
const LET_BANG_EXTRACT: &str = "__repl_let_bang_extract";
const EVAL_HELPER: &str = "__repl_eval";
const EVAL_IT_ENTRY: &str = "__repl_eval_it";

impl BackendSession for Javascript {
    fn session_capability(&self) -> SessionCapability {
        SessionCapability::Live
    }

    fn session_open(&self, config: &SessionConfig) -> Result<SessionPlan, Vec<Diagnostic>> {
        let command = option_str(&config.options, "session.node")
            .unwrap_or("node")
            .to_owned();
        let mut args = vec![
            "--enable-source-maps".to_owned(),
            "repl-runner.mjs".to_owned(),
        ];
        if let Some(version) = option_str(&config.options, "session.runner_protocol_version") {
            args.push("--protocol-version".to_owned());
            args.push(version.to_owned());
        }
        let bootstrap = vec![
            emit::artifact(
                "package.json".to_owned(),
                ArtifactKind::Metadata,
                "{\"type\":\"module\"}\n".to_owned(),
            ),
            emit::artifact(
                "repl-runner.mjs".to_owned(),
                ArtifactKind::Source,
                RUNNER_SCRIPT.to_owned(),
            ),
        ];
        Ok(SessionPlan {
            command,
            args,
            env: Vec::new(),
            protocol_version: config.protocol_version,
            bootstrap,
        })
    }

    fn session_emit_phrase(
        &self,
        request: &PhraseRequest,
    ) -> Result<PhraseOutput, Vec<Diagnostic>> {
        let mut program = Program::from_cbor(&request.program)
            .map_err(|e| failure(format!("failed to decode phrase IR: {e}")))?;

        let Some(phrase_pos) = program
            .modules
            .iter()
            .position(|m| m.name == request.module)
        else {
            return Err(failure(format!(
                "phrase IR does not contain module `{}`",
                request.module
            )));
        };

        let mut extra_tail = String::new();
        let mut entry_symbol = request.entry.clone();

        if request.kind == PhraseKind::LetBang {
            let binders = rewrite_let_bang(&mut program.modules[phrase_pos], &request.options);
            append_let_bang_commit(&mut extra_tail, &binders);
        } else if request.kind == PhraseKind::Expression
            && !request.is_task
            && request.entry.as_deref() == Some("it")
            && rewrite_pure_expression(&mut program.modules[phrase_pos])
        {
            extra_tail.push_str("\nexport let it;\nexport const ");
            extra_tail.push_str(EVAL_IT_ENTRY);
            extra_tail.push_str(" = () => {\n  it = ");
            extra_tail.push_str(EVAL_HELPER);
            extra_tail.push_str("(undefined);\n  return it;\n};\n");
            entry_symbol = Some(EVAL_IT_ENTRY.to_owned());
        }

        let phrase_path = phrase_chunk_path(&request.module, &request.options);
        let lang = Known::of(&program.lang);
        let builtin_names: Vec<&str> = program
            .modules
            .iter()
            .filter(|m| m.name != request.module)
            .map(|m| m.name.as_str())
            .collect();
        let paths = build_session_paths(&program.modules, request, &phrase_path);
        let packages = BTreeMap::new();
        let workers = HashMap::new();
        let direct = HashSet::new();
        let effect_bridge = if request
            .options
            .iter()
            .any(|o| o.key == "session.effect_bridge" && o.value == "available")
        {
            EffectBridge::Available
        } else {
            EffectBridge::Absent
        };
        let adapter_stubs =
            codegen::collect_adapter_stubs(&program.modules, &[], true, effect_bridge);

        let options = Options {
            builtins: &builtin_names,
            paths: Some(&paths),
            packages: &packages,
            resolved: &[],
            typescript: None,
            release: false,
            workers: &workers,
            direct: &direct,
            labels: Labels::None,
            rt: true,
            effect_bridge,
            lang: &lang,
            adapter_stubs: Some(&adapter_stubs),
            types: None,
            sync_foreigns: None,
        };

        let phrase_module = &program.modules[phrase_pos];
        let phrase_out = codegen::js(phrase_module, &options);

        let mut code = phrase_out.code.clone();
        if !extra_tail.is_empty() {
            code.push_str(&extra_tail);
        }

        let mut artifacts: Vec<Artifact> = Vec::new();
        emit_phrase_with_sourcemap(
            &phrase_path,
            code,
            &phrase_out,
            &request.options,
            &mut artifacts,
        );
        emit_reachable_builtins(
            &program.modules,
            &request.module,
            phrase_out.imports,
            &options,
            &mut artifacts,
        );
        artifacts.sort_by(|a, b| a.path.cmp(&b.path));
        Ok(PhraseOutput {
            artifacts,
            entry_artifact: phrase_path,
            entry_symbol,
            diagnostics: Vec::new(),
        })
    }
}

fn emit_reachable_builtins(
    modules: &[Module],
    phrase_module: &str,
    initial_imports: Vec<String>,
    options: &Options<'_>,
    artifacts: &mut Vec<Artifact>,
) {
    let builtin_map: BTreeMap<&str, &Module> = modules
        .iter()
        .filter(|m| m.name != phrase_module)
        .map(|m| (m.name.as_str(), m))
        .collect();
    let mut written: BTreeSet<String> = BTreeSet::new();
    let mut pending: BTreeSet<String> = initial_imports.into_iter().collect();
    while let Some(name) = pending.pop_first() {
        let Some(&module) = builtin_map.get(name.as_str()) else {
            continue;
        };
        if !written.insert(name.clone()) {
            continue;
        }
        let out = codegen::js(module, options);
        for dep in out.imports {
            if !written.contains(&dep) {
                pending.insert(dep);
            }
        }
        artifacts.push(emit::artifact(
            flat_module_path(&module.name),
            ArtifactKind::Source,
            out.code,
        ));
    }
}

fn flat_module_path(module: &str) -> String {
    format!("{}.js", module.replace('.', "/"))
}

fn phrase_chunk_path(module: &str, options: &[OptionValue]) -> String {
    match option_str(options, "session.chunk_seq") {
        Some(seq) if !seq.is_empty() => format!("{}_c{seq}.js", module.replace('.', "/")),
        _ => flat_module_path(module),
    }
}

fn build_session_paths(
    modules: &[Module],
    request: &PhraseRequest,
    phrase_path: &str,
) -> BTreeMap<String, String> {
    let mut paths: BTreeMap<String, String> = modules
        .iter()
        .map(|m| {
            let p = if m.name == request.module {
                phrase_path.to_owned()
            } else {
                flat_module_path(&m.name)
            };
            (m.name.clone(), p)
        })
        .collect();
    for prior in &request.prior_phrases {
        if let Some(path) = &prior.artifact_path {
            paths.insert(prior.module.clone(), path.clone());
        }
    }
    paths
}

fn option_str<'a>(options: &'a [OptionValue], key: &str) -> Option<&'a str> {
    options
        .iter()
        .find(|o| o.key == key)
        .map(|o| o.value.as_str())
}

struct LetBangBinders {
    names: Vec<String>,
    use_extractor: bool,
}

fn rewrite_let_bang(module: &mut Module, options: &[OptionValue]) -> LetBangBinders {
    let hint_binders: Vec<String> =
        option_str(options, "session.let_bang_binders").map_or_default(|raw| {
            raw.split(',')
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .collect()
        });
    let hint_set: BTreeSet<&str> = hint_binders.iter().map(String::as_str).collect();

    let mut kept = Vec::with_capacity(module.items.len());
    let mut found_binders = Vec::new();
    let mut use_extractor = false;

    for item in module.items.drain(..) {
        let span = item.span;
        match item.kind {
            ItemKind::Value { ref name, .. } if name == LET_BANG_UNWRAP || name == LET_BANG_VAL => {
            }
            ItemKind::Value { ref name, .. } if hint_set.contains(name.as_str()) => {
                found_binders.push(name.clone());
            }
            ItemKind::Destructure {
                pattern,
                binder_types,
                ..
            } => {
                let mut names = Vec::new();
                pattern.binders(&mut names);
                let owned: Vec<String> = names.into_iter().map(str::to_owned).collect();
                let result_expr = match owned.as_slice() {
                    [] => Expr::new(ExprKind::Lit(Lit::Unit), span),
                    [only] => Expr::new(ExprKind::Local(only.clone()), span),
                    many => Expr::new(
                        ExprKind::Tuple(
                            many.iter()
                                .map(|n| Expr::new(ExprKind::Local(n.clone()), span))
                                .collect(),
                        ),
                        span,
                    ),
                };
                let extract_body = Expr::new(
                    ExprKind::Lambda {
                        params: vec![Param {
                            pat: Pat::Bind("__repl_v".to_owned()),
                            ty: None,
                            stage: Stage::Pure,
                            binder_types: Vec::new(),
                        }],
                        body: Box::new(Expr::new(
                            ExprKind::Block(
                                vec![Stmt::Let {
                                    pat: pattern,
                                    binder_types,
                                    value: Expr::new(ExprKind::Local("__repl_v".to_owned()), span),
                                }],
                                Box::new(result_expr),
                            ),
                            span,
                        )),
                    },
                    span,
                );
                kept.push(Item {
                    kind: ItemKind::Value {
                        name: LET_BANG_EXTRACT.to_owned(),
                        type_params: Vec::new(),
                        dicts: Vec::new(),
                        dict_constraints: Vec::new(),
                        ty: None,
                        inline: None,
                        optimize: None,
                        body: extract_body,
                    },
                    span,
                });
                found_binders.extend(owned);
                use_extractor = true;
            }
            other => kept.push(Item { kind: other, span }),
        }
    }
    module.items = kept;
    let names = if found_binders.is_empty() {
        hint_binders
    } else {
        found_binders
    };
    LetBangBinders {
        names,
        use_extractor,
    }
}

fn append_let_bang_commit(out: &mut String, binders: &LetBangBinders) {
    let js_names: Vec<String> = binders.names.iter().map(|n| ident(n)).collect();
    if !js_names.is_empty() {
        let _ = write!(out, "\nexport let {};", js_names.join(", "));
    }
    out.push_str("\nexport const __repl_let_bang_commit = (__v) => {\n");
    if binders.use_extractor {
        match js_names.as_slice() {
            [] => {
                let _ = writeln!(out, "  {LET_BANG_EXTRACT}(__v);");
            }
            [only] => {
                let _ = writeln!(out, "  {only} = {LET_BANG_EXTRACT}(__v);");
            }
            many => {
                let _ = writeln!(out, "  const __r = {LET_BANG_EXTRACT}(__v);");
                for (i, name) in many.iter().enumerate() {
                    let _ = writeln!(out, "  {name} = __r[{i}];");
                }
            }
        }
    } else if let [only] = js_names.as_slice() {
        let _ = writeln!(out, "  {only} = __v;");
    }
    out.push_str("};\n");
}

fn rewrite_pure_expression(module: &mut Module) -> bool {
    for item in &mut module.items {
        if let ItemKind::Value {
            name, dicts, body, ..
        } = &mut item.kind
            && name == "it"
            && dicts.is_empty()
        {
            let span = item.span;
            let inner = mem::replace(body, Expr::new(ExprKind::Lit(Lit::Unit), span));
            EVAL_HELPER.clone_into(name);
            *body = Expr::new(
                ExprKind::Lambda {
                    params: vec![Param {
                        pat: Pat::Bind("__repl_unit".to_owned()),
                        ty: None,
                        stage: Stage::Pure,
                        binder_types: Vec::new(),
                    }],
                    body: Box::new(inner),
                },
                span,
            );
            return true;
        }
    }
    false
}

fn emit_phrase_with_sourcemap(
    file: &str,
    mut code: String,
    output: &codegen::Output,
    options: &[OptionValue],
    artifacts: &mut Vec<Artifact>,
) {
    let base = file.rsplit('/').next().unwrap_or(file);
    if let (Some(source_name), Some(source_text)) = (
        option_str(options, "session.source_name"),
        option_str(options, "session.source_text"),
    ) {
        let header_lines: u32 = option_str(options, "session.source_header_lines")
            .and_then(|s| s.parse().ok())
            .unwrap_or(0);
        let line_starts = compute_line_starts(source_text);
        let source_path = |_id: flick_ir::FileId| source_name.to_owned();
        let position = |span: flick_ir::Span| {
            let start_off = (span.start as usize).min(source_text.len());
            let start_u32 = u32::try_from(start_off).unwrap_or(u32::MAX);
            let line = line_starts
                .partition_point(|&start| start <= start_u32)
                .saturating_sub(1);
            let line_start = line_starts[line] as usize;
            let col = source_text[line_start..start_off].encode_utf16().count();
            let mapped_line = u32::try_from(line)
                .unwrap_or(0)
                .saturating_sub(header_lines);
            (mapped_line, col)
        };
        let map = sourcemap::source_map(base, &output.mappings, &source_path, &position);
        let _ = writeln!(code, "//# sourceMappingURL={base}.map");
        artifacts.push(emit::artifact(
            format!("{file}.map"),
            ArtifactKind::SourceMap,
            map,
        ));
    }
    artifacts.push(emit::artifact(file.to_owned(), ArtifactKind::Source, code));
}

fn compute_line_starts(text: &str) -> Vec<u32> {
    let mut starts = vec![0_u32];
    for (idx, b) in text.bytes().enumerate() {
        if b == b'\n'
            && let Ok(next) = u32::try_from(idx + 1)
        {
            starts.push(next);
        }
    }
    starts
}
