use super::fmt;

#[test]
fn provide_lists_keep_a_comma_after_a_long_conditional_head() {
    let src = "let run () = provide if use_test_configuration then test_environment_with_a_local_database else production_environment, log { run () }\n";
    let out = fmt(src);
    assert!(
        out.contains("else production_environment,\n  log,"),
        "{out}"
    );
}

#[test]
fn provide_lists_keep_one_body_and_break_one_provider_per_line() {
    let src = "let short ()=provide a,File.node { f () }\nlet run ()=provide a, // outer\n  S ({get=f}),File.node,{ f ();g () }\nlet many () = provide first_very_long_provider,second_very_long_provider,third_very_long_provider,another_provider { f () }\n";
    insta::assert_snapshot!(fmt(src), @r#"
    let short () = provide a, File.node { f () }
    let run () = provide
      a, // outer
      S ({ get = f }),
      File.node,
    {
      f ()
      g ()
    }
    let many () = provide
      first_very_long_provider,
      second_very_long_provider,
      third_very_long_provider,
      another_provider,
    { f () }
    "#);
}
