#[test]
fn a_tail_call_assigns_only_the_arguments_it_changes() {
    let js = compile(
        "module App.Loop exposing (..)\n\
         import List\nfind : (a -> Bool) -> List a -> Option a\n\
         let find p xs =\n  match xs with\n  | [] -> None\n  | [x, ...rest] -> if p x then Some x else find p (List.drop 1 rest)\n",
    );
    let find = export_of(&js, "find");
    assert!(find.contains("for (;;)"), "{find}");
    assert!(!find.contains("const $t"), "{find}");
    // only the initialization sets `p`
    assert_eq!(find.matches("$l0 =").count(), 1, "{find}");
    assert!(find.contains("$l1 ="), "{find}");
}

#[test]
fn a_constrained_function_loops_on_a_call_passing_its_own_dictionaries() {
    let js = compile(
        "module App.Loop exposing (..)\n\
         elem : Eq a => a -> List a -> Bool\n\
         let elem y xs =\n  match xs with\n  | [] -> false\n  | [x, ...rest] -> if x == y then true else elem y rest\n\
         nest : forall a. Show a => Float -> a -> String\n\
         let nest n x = if n == 0 then show x else nest (n - 1) [x]\n",
    );
    let elem = export_of(&js, "elem");
    assert!(elem.contains("for (;;)"), "{elem}");
    assert!(!elem.contains("elem($d0)"), "{elem}");
    // polymorphic recursion passes another dictionary: a call, not a jump
    let nest = export_of(&js, "nest");
    assert!(!nest.contains("for (;;)"), "{nest}");
}

#[test]
fn the_right_operand_of_and_and_or_is_a_tail_position() {
    let js = compile(
        "module App.Loop exposing (..)\n\
         all : (a -> Bool) -> List a -> Bool\n\
         let all p xs =\n  match xs with\n  | [] -> true\n  | [x, ...rest] -> p x && all p rest\n\
         any : (a -> Bool) -> List a -> Bool\n\
         let any p xs =\n  match xs with\n  | [] -> false\n  | [x, ...rest] -> p x || any p rest\n",
    );
    let all = export_of(&js, "all");
    assert!(
        all.contains("if (!p(x)) {\n") && all.contains("return false;"),
        "{all}"
    );
    assert!(!all.contains("all(p)"), "{all}");
    let any = export_of(&js, "any");
    assert!(
        any.contains("if (p(x)) {\n") && any.contains("return true;"),
        "{any}"
    );
    assert!(!any.contains("any(p)"), "{any}");
}

#[test]
fn mutually_tail_recursive_functions_run_as_one_loop() {
    let text = "module App.Parity exposing (..)\n\
         is_even : Float -> Bool\nlet is_even n = if n == 0 then true else is_odd (n - 1)\n\
         is_odd : Float -> Bool\nlet is_odd n = if n == 0 then false else is_even (n - 1)\n\
         a : Float -> Float -> Float\nlet a acc n = if n == 0 then acc else b (acc + 1) (n - 1)\n\
         b : Float -> Float -> Float\nlet b acc n = if n == 0 then acc else c acc (n - 1)\n\
         c : Float -> Float -> Float\nlet c acc n = if n == 0 then acc else a (a 0 acc) (n - 1)\n";
    for release in [false, true] {
        let js = compile_with(text, release, Labels::default()).code;
        let parity = js.split("export const").next().unwrap_or_default();
        assert!(parity.contains("const is_even$rec = ($f, $l0) =>"), "{js}");
        assert!(
            parity.contains("switch ($f)") && parity.contains("$f = 1;"),
            "{js}"
        );
        assert!(!parity.contains("is_odd("), "{js}");
        let group = &js[js.find("const a$rec").expect("a group")..];
        let group = &group[..group.find("\nexport").unwrap_or(group.len())];
        // the inner `a 0 acc` is not in tail position: it calls the member
        let inner = if release { "a$2(0, acc)" } else { "a(0)(acc)" };
        assert!(
            group.contains("$f = 2;") && group.contains(inner),
            "{group}"
        );
        let calls_a = if release {
            "a$rec(0, acc, n)"
        } else {
            "(n) => a$rec(0, acc, n)"
        };
        assert!(js.contains(calls_a), "{js}");
    }
}

#[test]
fn a_function_over_local_state_loops_on_its_tail_call() {
    let text = "module App exposing (..)\n\n\
         fill : Int -> Local.Array.Array s Int ->{mut s} Int\n\
         let fill i a = if Local.Array.try_set a i i then fill (i + 1) a else i\n\n\
         ping : Int -> Local.Array.Array s Int ->{mut s} Int\n\
         let ping i a = if Local.Array.try_set a i 0 then pong (i + 1) a else i\n\n\
         pong : Int -> Local.Array.Array s Int ->{mut s} Int\n\
         let pong i a = if Local.Array.try_set a i 1 then ping (i + 1) a else i\n";
    for js in [compile(text), on_rt(text)] {
        let fill = export_of(&js, "fill");
        assert!(fill.contains("for (;;)"), "{fill}");
        assert!(!fill.contains("fill("), "{fill}");
        assert!(js.contains("const ping$rec = ($f, $l0, $l1) =>"), "{js}");
        assert!(!js.contains("pong("), "{js}");
    }
}

#[test]
fn a_loop_walks_a_list_by_offset_unless_its_rest_escapes() {
    let text = "module App.Walk exposing (..)\n\
         pairs : Float -> List Float -> Float\n\
         let pairs acc xs =\n  match xs with\n  | [a, b, ...rest] -> pairs (acc + a * b) rest\n  | [a] -> acc + a\n  | _ -> acc\n\
         restart : Float -> List Float -> Float\n\
         let restart n xs =\n  match xs with\n  | [] -> if n == 0 then 0 else restart (n - 1) [1, 2]\n  | [_, ...rest] -> restart n rest\n\
         sum : List Float -> Float\n\
         let sum xs =\n  match xs with\n  | [] -> 0\n  | [x, ...rest] -> x + sum rest\n\
         total : Float -> List Float -> Float\n\
         let total acc xs =\n  match xs with\n  | [] -> acc\n  | [x, ...rest] -> if x > 9 then acc + sum rest else total (acc + x) rest\n\
         even_len : List a -> Bool\nlet even_len xs =\n  match xs with\n  | [] -> true\n  | [_, ...rest] -> odd_len rest\n\
         odd_len : List a -> Bool\nlet odd_len xs =\n  match xs with\n  | [] -> false\n  | [_, ...rest] -> even_len rest\n";
    for release in [false, true] {
        let js = compile_with(text, release, Labels::default()).code;
        let pairs = export_of(&js, if release { "pairs$2" } else { "pairs" });
        assert!(!pairs.contains("slice("), "{pairs}");
        assert!(
            pairs.contains("xs[$o1 + 1]") && pairs.contains("$o1 = $o1 + 2;"),
            "{pairs}"
        );
        // another list on the walked position starts at its beginning
        let restart = export_of(&js, if release { "restart$2" } else { "restart" });
        assert!(
            restart.contains("$l1 = [1, 2];\n") && restart.contains("$o1 = 0;"),
            "{restart}"
        );
        assert!(!restart.contains("slice("), "{restart}");
        let group = &js[js.find("const even_len$rec").expect("a group")..];
        assert!(
            group.contains("let $o0 = 0;") && !group.contains("slice("),
            "{group}"
        );
        // `rest` is a value of its own outside a loop, or when it escapes one
        let total = export_of(&js, if release { "total$2" } else { "total" });
        assert!(total.contains("slice(1)"), "{total}");
        assert!(export_of(&js, "sum").contains("slice(1)"), "{js}");
    }
}

#[test]
fn a_portable_view_needs_no_renderer_imports() {
    let code = compile(
        "module App.Counter exposing (view)\nimport Ui.Node as N\nview : Int -> N.Node Unit\nlet view n = N.button [N.on_click ()] [N.text (show n)]\n",
    );
    assert!(code.contains("button"), "{code}");
    assert!(!code.contains("react-dom"), "{code}");
}

#[test]
fn effect_bridge_does_not_treat_a_user_api_type_as_http_handlers() {
    let code = on_rt_with_bridge(
        "module App exposing (use)\n\ntype Api a = Api a\n\n\
         use : Api a -> a -> a\n\
foreign pure use from \"@flick-lang/effect-ts\" \"use\"\n  arity 2\n",
        EffectBridge::Available,
    );
    assert!(!code.contains("handlersToEffect"), "{code}");
}

#[test]
fn effect_bridge_adapts_the_handler_record_of_an_rpc_group() {
    let code = on_rt_with_bridge(
        "module App exposing (use)\n\nimport Rpc\n\nuse : Rpc.Group r hs -> hs -> Unit\n\
foreign pure use from \"@flick-lang/effect-ts\" \"use\"\n  arity 2\n",
        EffectBridge::Available,
    );
    assert!(code.contains("handlersToEffect"), "{code}");
}

#[test]
fn generic_owner_transport_does_not_restore_default_owner() {
    let js = compile(
        "module App exposing (forward)\nforward : (Unit ->{r} a) ->{r} a\nlet forward body = body ()\n",
    );
    assert!(js.contains(".readOwnerEvidence()"), "{js}");
    assert!(js.contains(".withOwnerEvidence("), "{js}");
    assert!(
        !js.contains(".within("),
        "compiled forwarding must leave provider/cancellation ownership intact: {js}"
    );
    assert!(
        !js.contains("Scope.js"),
        "evidence reads are compiler-runtime operations: {js}"
    );
}

fn compile_rt(text: &str, release: bool) -> String {
    let ir = lower_text("App.Main", text).expect("lowers");
    let packages = BTreeMap::new();
    let resolved = resolved_by(&ir, &|s| {
        rt_specifier(s).unwrap_or_else(|| effect_specifier(s))
    });
    let lang = lang_items();
    let known = Known::of(&lang);
    let options = Options {
        builtins: &[],
        paths: None,
        packages: &packages,
        resolved: &resolved,
        typescript: None,
        release,
        workers: &HashMap::new(),
        direct: &HashSet::new(),
        labels: Labels::default(),
        rt: true,
        effect_bridge: EffectBridge::Absent,
        lang: &known,
        adapter_stubs: None,
        types: None,
        sync_calls: None,
    };
    js(&ir, &options).code
}

#[test]
fn rt_hoists_closed_operations_and_keeps_local_dict_at_call_site() {
    let handlers = include_str!("../../../../tests/run/codegen/handlers.fl");
    let platform = builtin_modules()
        .iter()
        .find(|m| m.name == "Platform")
        .expect("Platform builtin")
        .clone();
    let service_dict = include_str!("../../../../tests/run/codegen/service_dictionary.fl");

    let has_op_call_in_fn_body = |code: &str| {
        code.lines().any(|line| {
            let trimmed = line.trim();
            !trimmed.starts_with("const $op_")
                && (trimmed.contains("$rt.operation(") || trimmed.contains("$rt_operation("))
        })
    };

    for release in [false, true] {
        let handlers_js = compile_rt(handlers, release);
        assert!(
            handlers_js.contains("const $op_0 = /*#__PURE__*/ $rt_operation("),
            "handlers.fl should hoist $op_0 (release={release}):\n{handlers_js}"
        );
        assert!(
            !has_op_call_in_fn_body(&handlers_js),
            "handlers.fl must not call operation() inside function bodies (release={release}):\n{handlers_js}"
        );

        let resolved = resolved_by(&platform, &|s| {
            rt_specifier(s).unwrap_or_else(|| effect_specifier(s))
        });
        let lang = lang_items();
        let known = Known::of(&lang);
        let packages = BTreeMap::new();
        let options = Options {
            builtins: &["Platform"],
            paths: None,
            packages: &packages,
            resolved: &resolved,
            typescript: None,
            release,
            workers: &HashMap::new(),
            direct: &HashSet::new(),
            labels: Labels::default(),
            rt: true,
            effect_bridge: EffectBridge::Absent,
            lang: &known,
            adapter_stubs: None,
            types: None,
        sync_calls: None,
        };
        let platform_js = js(&platform, &options).code;
        assert!(
            platform_js.contains("const $op_0 = /*#__PURE__*/ $rt_operation("),
            "Platform should hoist $op_0 (release={release}):\n{platform_js}"
        );
        assert!(
            !has_op_call_in_fn_body(&platform_js),
            "Platform must not call operation() inside function bodies (release={release}):\n{platform_js}"
        );

        let dict_js = compile_rt(service_dict, release);
        let twice = export_of(&dict_js, if release { "twice$2" } else { "twice" });
        let twice_body = if twice.contains("$g_") {
            let start = dict_js.find("function* $g_0(").expect("lifted $g_0 for twice");
            &dict_js[start..]
        } else {
            twice
        };
        assert!(
            twice_body.contains("$rt_operation("),
            "operation with local dictionary must stay at call site (release={release}):\n{twice}\n{dict_js}"
        );
        assert!(
            dict_js.contains("const $op_0 = /*#__PURE__*/ $rt_operation(")
                || dict_js.contains("const $op_0$ = () =>"),
            "closed-dictionary operations should hoist (release={release}):\n{dict_js}"
        );
    }
}

#[test]
fn rt_lifts_nested_generator_stages_and_keeps_mut_capture_nested() {
    let scoped = "module App.Main exposing (main)\n\nimport Host\nimport Platform\n\
                  run_scoped : Int ->{Host.Console} Int\n\
                  let run_scoped n =\n\
                  \x20 scope s {\n\
                  \x20   Platform.stdout_line (show n)\n\
                  \x20   n + 1\n\
                  \x20 }\n\
                  curried : Int -> Int ->{Host.Console} Int\n\
                  let curried a b =\n\
                  \x20 Platform.stdout_line (show (a + b))\n\
                  \x20 a + b\n\
                  main : Unit ->{Host.Console} Unit\n\
                  let main () =\n\
                  \x20 let _ = run_scoped 1\n\
                  \x20 let _ = curried 2 3\n\
                  \x20 ()\n";
    let js = compile_rt(scoped, true);
    assert!(
        js.contains("function* $g_0("),
        "nested scope/curried generators must lift to module-level $g_n:\n{js}"
    );
    // Every `function*` inside the module is either a top-level `export const ... = function*`,
    // a top-level private worker `const ... = function*`, or a module-level `function* $g_n(`.
    for line in js.lines() {
        if line.contains("function*") {
            assert!(
                line.starts_with("function* $g_")
                    || line.starts_with("export const ")
                    || line.starts_with("const "),
                "nested generator expression remained in output:\nline: {line}\nfull:\n{js}"
            );
        }
    }

    // A stage capturing and assigning an outer `let mut` stays nested.
    let mut_capture = "module App.Main exposing (main)\n\nimport Host\nimport Platform\n\
                       main : Unit ->{Host.Console} Unit\n\
                       let main () =\n\
                       \x20 let mut total = 0\n\
                       \x20 scope s {\n\
                       \x20   Platform.stdout_line \"tick\"\n\
                       \x20   total = total + 1\n\
                       \x20 }\n\
                       \x20 Platform.stdout_line (show total)\n";
    let mut_js = compile_rt(mut_capture, true);
    assert!(
        mut_js.contains("function* (s)") || mut_js.contains("function* ($_)"),
        "stage assigning outer let mut must stay nested:\n{mut_js}"
    );
}

#[test]
fn trailing_clause_fun_flattens_into_js_worker_and_tco_loop() {
    let src = "module App.Clause exposing (..)\n\
               type Frm = F0 | F1 Frm Int | F2 Frm Int Int\n\
               local_slot : Int -> Frm -> Int\n\
               let local_slot idx = fun\n\
               \x20 | F0 -> 0\n\
               \x20 | F1 p v0 -> if idx == 0 then v0 else local_slot (idx - 1) p\n\
               \x20 | F2 p v0 v1 -> if idx == 0 then v0 else if idx == 1 then v1 else local_slot (idx - 2) p\n\
               sum_slots : Int -> Frm -> Int -> Int\n\
               let sum_slots n frm acc =\n\
               \x20 if n <= 0 then acc else sum_slots (n - 1) frm (acc + local_slot (n % 3) frm)\n";
    let js = compile_with(src, true, Labels::default()).code;
    assert!(
        js.contains("const local_slot$2 = (idx$, $clause$) =>") && js.contains("for (;;)"),
        "expected flattened 2-arg worker and TCO loop for local_slot:\n{js}"
    );
    assert!(
        js.contains("local_slot$2(") && !js.contains("local_slot(n % 3"),
        "expected saturated caller to invoke local_slot$2 directly:\n{js}"
    );
}
