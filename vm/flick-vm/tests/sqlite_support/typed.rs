//! Checked SQLite queries of `fixtures/sqlite_typed_app.fl` run through
//! `Vm.Sqlite.fetch` and `Vm.Sqlite.apply` against a real database.

use std::sync::OnceLock;

use flick_core::ir::memory::{Name, Program};

use super::{Output, execute, lower_analytics, lower_typed};

fn program() -> &'static (Program, Name) {
    static LOWERED: OnceLock<(Program, Name)> = OnceLock::new();
    LOWERED.get_or_init(lower_typed)
}

/// A typed write and read bound and run against SQLite, each row decoded as
/// the types the compiler inferred, a nullable result among them.
#[test]
fn checked_queries_run_against_sqlite_and_decode_their_rows() {
    let (program, root) = program();
    let (out, ended) = execute(program, root, &["typed"], Output::default());
    assert!(ended, "{out}");
    assert_eq!(
        out,
        "added [1]\n\
         inserted 1\n\
         list slots 5\n\
         list [\"second\"]\n\
         empty slots 3\n\
         empty []\n\
         omitted [\"second\"]\n\
         first Some 1.5 3 true\n\
         second None 9000000000 false\n\
         first Some 1.5 3 true\n\
         changed 1\n\
         count 2\n\
         SELECT \"n\".\"body\" AS \"body\", \"n\".\"score\" AS \"score\", \
         \"n\".\"level\" AS \"level\", \"n\".\"pinned\" AS \"pinned\" FROM \"notes\" AS \"n\" \
         WHERE ((\"n\".\"id\" >= ?1) AND (((?2 IS NULL) OR (\"n\".\"score\" >= ?3)))) \
         ORDER BY \"n\".\"id\"\n"
    );
}

/// `limit`, `offset`, `Option Int` and `Int` parameter/result decoding, and
/// rejecting an INTEGER outside the 32-bit `Int` range.
#[test]
fn limit_offset_and_int_parameters_and_results_work() {
    let (program, root) = program();
    let (out, ended) = execute(program, root, &["ints"], Output::default());
    assert!(ended, "{out}");
    assert_eq!(
        out,
        "page [\"two\", \"three\"]\n\
         sum none [42]\n\
         sum some [42]\n\
         sum miss []\n\
         overflow total: an INTEGER out of the range of `Int`\n"
    );
}

/// An `INTEGER` value stored in a `REAL` result column decodes as `Float`.
#[test]
fn integer_stored_in_real_column_decodes_as_float() {
    let (program, root) = program();
    let (out, ended) = execute(program, root, &["int-real"], Output::default());
    assert!(ended, "{out}");
    assert_eq!(
        out,
        "stored [[Text \"integer\", Integer 7]]\n\
         whole Some 7 1 true\n"
    );
}

/// `Bytes` (`BLOB`) parameter binding, row decoding, and storage-class mismatch.
#[test]
fn blob_parameters_decode_and_reject_wrong_storage_class() {
    let (program, root) = program();
    let (out, ended) = execute(program, root, &["blobs"], Output::default());
    assert!(ended, "{out}");
    assert_eq!(
        out,
        "ids [1] [2]\n\
         found [0, 127, 255] Some [104, 105]\n\
         all [0, 127, 255] Some [104, 105]\n\
         all [104, 105] None\n\
         blob mismatch payload: expected BLOB, got TEXT\n"
    );
}

/// A `via` codec refusing a parameter fails with `Sql.EncodeError` carrying
/// the codec's message, and multiple failing parameters report the first.
#[test]
fn via_codec_encode_failure_reports_first_parameter_and_message() {
    let (program, root) = program();
    let (out, ended) = execute(program, root, &["encode-refused"], Output::default());
    assert!(ended, "{out}");
    assert_eq!(
        out,
        "fetch encode error first: (root): a negative level\n\
         apply encode error second: (root): a negative level\n"
    );
}

/// Checked `fetch` and `apply` share `Vm.Sqlite.transaction` for commits,
/// rollbacks, and nested savepoints.
#[test]
fn checked_queries_participate_in_transactions() {
    let (program, root) = program();
    let (out, ended) = execute(program, root, &["tx"], Output::default());
    assert!(ended, "{out}");
    assert_eq!(
        out,
        "committed [2]\n\
         inside rollback tx 3\n\
         rolled back\n\
         applied Some 2 1 true\n\
         fetched None 2 false\n"
    );
}

#[test]
fn scopes_dynamic_order_and_partial_updates_run_against_sqlite() {
    let (program, root) = program();
    let (out, ended) = execute(program, root, &["scopes"], Output::default());
    assert!(ended, "{out}");
    assert_eq!(
        out,
        "high [\"gamma\", \"beta\"] [2]\n\
         null [\"beta\"]\n\
         eq [\"gamma\"]\n\
         poly [\"beta\", \"gamma\"]\n\
         patch none\n\
         patched alpha2 None\n\
         patched2 alpha2 Some 9.5\n"
    );
}

#[test]
fn on_conflict_safe_deletes_and_fetch_read_run_against_sqlite() {
    let (program, root) = program();
    let (out, ended) = execute(program, root, &["conflict"], Output::default());
    assert!(ended, "{out}");
    assert_eq!(
        out,
        "do_nothing 1 0\n\
         upsert [5] [2]\n\
         read [\"fp:5\", \"sql:2\"]\n\
         deletes 0 1 1\n"
    );
}

#[test]
fn analytics_fn_expr_cte_case_like_filter_and_windows_run_against_sqlite() {
    let (program, root) = lower_analytics();
    let (out, ended) = execute(&program, &root, &[], Output::default());
    assert!(ended, "{out}");
    assert_eq!(
        out,
        "grp=news:1:1\n\
         grp=tech:3:2\n\
         cte=Alpha!,Beta!,Gamma!\n\
         rec=1,2,3\n\
         row=Alpha:mid:None:2:Some(c1):2:250\n\
         row=Beta:top:Some(yes):1:Some(c3):1:0\n\
         row=Gamma:top:Some(yes):0:None:1:0\n"
    );
}

/// A stored value that does not fit its result is a typed decode error
/// naming the first failing column: a TEXT SQLite keeps in an INTEGER column,
/// a value the column's codec refuses (with the codec's message), `NULL` in a
/// result that is no `Option`, an integer other than 0 and 1 read as a `Bool`,
/// and multi-column / multi-row failures reporting the first error.
#[test]
fn a_stored_value_that_does_not_fit_is_a_decode_error() {
    let (program, root) = program();
    for (case, expected) in [
        (
            "mistyped",
            "decode error level: expected INTEGER, got TEXT\n",
        ),
        ("refused", "decode error level: (root): a negative level\n"),
        ("null", "decode error body: unexpected NULL\n"),
        (
            "boolean",
            "decode error pinned: expected the INTEGER 0 or 1 of a boolean\n",
        ),
        ("multi-col", "decode error body: unexpected NULL\n"),
        (
            "multi-row",
            "decode error level: (root): a negative level\n",
        ),
    ] {
        let (out, ended) = execute(program, root, &[case], Output::default());
        assert!(ended, "{case}: {out}");
        assert_eq!(out, expected, "{case}");
    }
}
