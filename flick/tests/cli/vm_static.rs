//! Static areas and tables on every VM tier: each run is a session with its
//! own reservations, filled before `main`.

use std::fs;
use std::path::Path;

use crate::vm::{VM_TIERS, flick_no_path, stderr, stdout};

#[test]
fn static_reservations_run_on_every_vm_tier() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    for case in ["static_area", "static_area_reclaim", "static_table"] {
        let rel = format!("tests/run/runtime/{case}.fl");
        let expected = fs::read_to_string(repo.join(format!("tests/run/runtime/{case}.stdout")))
            .unwrap_or_else(|e| panic!("read expected stdout for {case}: {e}"));
        for tier in VM_TIERS {
            let mut args = vec!["run", "--project", "tests/run/flick.toml", "--target", "vm"];
            args.extend_from_slice(tier);
            args.push(&rel);
            let out = flick_no_path(&repo, &args);
            assert!(
                out.status.success(),
                "{case} {tier:?} failed:\n{}",
                stderr(&out)
            );
            assert_eq!(stdout(&out), expected, "{case} {tier:?}");
        }
    }
}
