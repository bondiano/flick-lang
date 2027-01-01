//! What the table of a plugin says.

use super::super::*;
use super::parse_text;
use crate::diagnostics::codes;

#[test]
fn a_project_grants_a_plugin_files_hosts_and_variables() {
    let with = |grants: &str| {
        parse_text(&format!(
            "schema-version = 1\n[project]\nkind = \"lib\"\n[plugins.sql]\n{grants}\n"
        ))
    };
    let config = with(
        "fs-read = [\"schema/\", \"db/extra.sql\"]\nnet = [\"db.example.com\", \"localhost:8080\", \"[::1]\", \"[2001:DB8::1]:443\"]\nenv = [\"SQL_TOKEN\"]",
    )
    .expect("valid");
    let sql = &config.plugins["sql"];
    assert_eq!(sql.fs_read, ["schema/", "db/extra.sql"]);
    assert_eq!(
        sql.net,
        [
            "db.example.com",
            "localhost:8080",
            "[::1]",
            "[2001:DB8::1]:443"
        ]
    );
    assert_eq!(sql.env, ["SQL_TOKEN"]);
    let empty = with("").expect("valid").plugins["sql"].clone();
    assert!(empty.span.is_some());
    assert_eq!(
        Grants {
            span: None,
            ..empty
        },
        Grants::default()
    );
    let disabled = with("disable = [\"sql\", \"Cli.Value\"]").expect("valid");
    assert_eq!(disabled.plugins["sql"].disable, ["sql", "Cli.Value"]);
    let frozen = with("frozen = \"made/sql.run\"\nfrozen-required = true").expect("valid");
    let frozen = &frozen.plugins["sql"];
    assert_eq!(frozen.frozen.as_deref(), Some("made/sql.run"));
    assert!(frozen.frozen_required);
    for wrong in [
        "fs-read = [\"../secrets\"]",
        "fs-read = [\"/etc/passwd\"]",
        "net = [\"https://db.example.com\"]",
        "net = [\"Db.example.com\"]",
        "net = [\"localhost:http\"]",
        "net = [\".\"]",
        "net = [\"-\"]",
        "net = [\"a..b\"]",
        "net = [\"db-.example.com\"]",
        "net = [\"::1\"]",
        "net = [\"[::1%eth0]\"]",
        "net = [\"[gggg::1]\"]",
        "net = [\"[::1]:99999\"]",
        "net = [\"[]\"]",
        "net = [\"[::1]:\"]",
        "env = [\"A-B\"]",
        "disable = [\"no such\"]",
        "disable = [\"Cli.\"]",
        "exec = [\"sh\"]",
        "frozen = \"../sql.run\"",
        "frozen-required = true",
    ] {
        let refused = with(wrong).expect_err(wrong);
        assert_eq!(refused.code, codes::P005, "{wrong}: {}", refused.message);
    }
}
