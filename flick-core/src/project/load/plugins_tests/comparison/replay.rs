//! Pairs of functions as a Lean replay (`just formal-proofs`): the two
//! revisions as they are checked and lowered, all that the comparison asks of
//! them, and the certificates it finds. Lean makes the same questions from the
//! two functions, so another way to build a statement here fails there.

mod file;

use std::path::Path;
use std::{env, fs};

use super::super::definitions::{contracted, main_with};
use super::{MAIN, defined};
use crate::logic::contract::asked::Question;
use crate::project::comparison::{Pairs, Side, Taken};

/// Two revisions of a module that exposes `f`.
struct Sources {
    name: &'static str,
    /// What the pair is there for, for a reader of the replay.
    why: &'static str,
    old: String,
    new: String,
}

/// `f` of both revisions, and all that is asked of them.
struct Found {
    name: &'static str,
    why: &'static str,
    old: Vec<Taken>,
    new: Vec<Taken>,
    asked: [Question; 7],
    swapped: Question,
    dropped: Question,
}

/// A function of the type `ty`, with `clauses` for its contract.
fn function(ty: &str, head: &str, clauses: [&str; 2], body: &str) -> String {
    let clauses = clauses.join("\n  ");
    format!("f : {ty}\nlet {head}\nwhere\n  {clauses}\n=\n  {body}\n")
}

/// The new contract allows more and promises more, and the old body has its
/// value from a call.
fn wider() -> Sources {
    let clauses = ["require (0 <= n)", "ensure (fun r -> r == n)"];
    let callee = contracted("keep", &clauses, "if n < 0 then 0 else n");
    let old = ["require (10 <= n)", "ensure (fun r -> 1 <= r)"];
    let new = ["require (0 <= m)", "ensure (fun r -> m <= r)"];
    Sources {
        name: "wider",
        why: "The new function allows more and promises another thing, and the old one calls a\n\
              function with a contract",
        old: format!("{callee}{}", function("Int -> Int", "f n", old, "keep n")),
        new: function("Int -> Int", "f m", new, "m"),
    }
}

/// Each revision has its own `State`, which the type of `f` does not name.
fn unshared() -> Sources {
    let of = |types: &str, below: &str, state: &str| {
        let high = |of: &str| format!("match state {of} with | {below} -> false | _ -> true");
        let clauses = [
            format!("require ({})", high("n")),
            format!("ensure (fun r -> {})", high("r")),
        ];
        format!(
            "type State =\n{types}\n\nstate : Int -> State\nlet state n\nwhere\n  \
             ensure (fun s -> match s with | {below} -> n < 3 | _ -> 3 <= n)\n=\n  \
             if n < 3 then {state}\n\n{}",
            contracted("f", &clauses.each_ref().map(|c| &**c), "n")
        )
    };
    Sources {
        name: "unshared",
        why: "Both revisions have a type `State`, and it is not the same one",
        old: of("  | Low\n  | High", "Low", "Low else High"),
        new: of(
            "  | High Int\n  | Hot\n  | Low Bool",
            "Low _",
            "Low (n < 0) else High n",
        ),
    }
}

/// The type of the result has its constructors in another order.
fn reordered() -> Sources {
    let of = |ctors: [&str; 2], clauses, body: &str| {
        format!(
            "type Move =\n  | {}\n  | {}\n\n{}",
            ctors[0],
            ctors[1],
            function("Move -> Int -> Move", "f last n", clauses, body)
        )
    };
    let old = [
        "require (match last with | Stay -> 1 <= n | Step k -> k <= n)",
        "ensure (fun r -> match r with | Stay -> true | Step k -> k <= n + 1)",
    ];
    let new = [
        "require (match last with | Step k -> k <= n | Stay -> 0 <= n)",
        "ensure (fun r -> match r with | Step k -> k <= n | Stay -> 0 <= n)",
    ];
    Sources {
        name: "reordered",
        why: "The new revision has the constructors of `Move` in another order",
        old: of(["Stay", "Step Int"], old, "last"),
        new: of(
            ["Step Int", "Stay"],
            new,
            "match last with | Step k -> Step k | Stay -> Stay",
        ),
    }
}

/// Each revision leaves another parameter without a name.
fn unnamed() -> Sources {
    let ty = "Int -> Int -> Int -> Int";
    let old = ["require (y <= z && 1 <= y)", "ensure (fun r -> y <= r + 1)"];
    let new = ["require (0 <= z)", "ensure (fun r -> r == z)"];
    Sources {
        name: "unnamed",
        why: "Each function has a parameter without a name, and not the same one",
        old: function(ty, "f _ y z", old, "if z < y then y else z"),
        new: function(ty, "f x _ z", new, "if x == 0 then z else z"),
    }
}

fn generic() -> Sources {
    let some = |of: &str| format!("match {of} with | None -> false | Some _ -> true");
    let old = [
        &*format!("require ({})", some("x")),
        &*format!("ensure (fun r -> {})", some("r")),
    ];
    let new = [
        "require (true)",
        "ensure (fun r -> match x with | None -> true | Some _ -> match r with | None -> false | Some _ -> true)",
    ];
    let ty = "Option a -> Option a -> Option a";
    Sources {
        name: "generic",
        why: "The functions are generic, so a statement has `Int` for the type parameter",
        old: function(ty, "f x y", old, "x"),
        new: function(
            ty,
            "f x y",
            new,
            "match x with | None -> y | Some v -> Some v",
        ),
    }
}

fn found(sources: &Sources) -> Found {
    let of = |rest: &str| defined(&[(MAIN, &main_with("f", rest))]);
    let (old, new) = (of(&sources.old), of(&sources.new));
    let pairs = Pairs::new(&old, &new);
    let f = ("App.Main".to_owned(), "f".to_owned());
    Found {
        name: sources.name,
        why: sources.why,
        old: pairs.taken(Side::Baseline, &f),
        new: pairs.taken(Side::Candidate, &f),
        asked: pairs.asked(&f, &f),
        swapped: pairs.swapped(&f, &f),
        dropped: pairs.dropped(&f, &f),
    }
}

/// The replay is what the sources and the comparison give: `just
/// formal-proofs` writes it, and a change of any of them fails this until it is
/// written again.
#[test]
fn the_comparisons_replay_in_lean() {
    let pairs = [wider(), unshared(), reordered(), unnamed(), generic()];
    let replay = file::replay(&pairs.each_ref().map(found));
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let path = root.join("formal/FormalCert/Gen/Revision.lean");
    if env::var_os("FLICK_FORMAL_PROOFS").is_some() {
        fs::write(&path, &replay).expect("write the replay");
    } else {
        let kept = fs::read_to_string(&path).unwrap_or_default();
        assert!(
            kept == replay,
            "{} is stale: run `just formal-proofs`",
            path.display()
        );
    }
}
