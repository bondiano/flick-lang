use super::fmt;

/// `use p … <- e` stays on its line and the statements it holds follow at
/// its column, with their comments and blank lines, as in a plain block.
#[test]
fn lays_out_a_use_and_the_rest_of_its_block_at_one_column() {
    let src = "let two () =\n  use   n name<-with_pair // binds\n  // the rest\n  let x = n\n\n\n  x\nlet braces () = task { use a b <- with_pair; a + 1 }\nlet branch flag =\n  if flag then\n    use a _ <- with_pair\n    use (b, c) <- (fun f -> f (1, 2))\n    a + b + c\n  else 0\nlet none () =\n  use <- twice\n  say \"again\"\n";
    let formatted = fmt(src);
    insta::assert_snapshot!(formatted, @r#"
    let two () =
      use n name <- with_pair // binds
      // the rest
      let x = n

      x
    let braces () = task {
      use a b <- with_pair
      a + 1
    }
    let branch flag =
      if flag then
        use a _ <- with_pair
        use (b, c) <- (fun f -> f (1, 2))
        a + b + c
      else
        0
    let none () =
      use <- twice
      say "again"
    "#);
}

/// A value too long for the line of `use` goes on the next line, one level
/// in, as the value after `<-` of a `do` binding does.
#[test]
fn breaks_a_long_value_after_the_arrow() {
    let src = "let f () =\n  use connection <- Database.with_connection configuration.primary_database_url configuration.pool_options\n  connection\n";
    insta::assert_snapshot!(fmt(src), @r"
    let f () =
      use connection <-
        Database.with_connection configuration.primary_database_url configuration.pool_options
      connection
    ");
}
