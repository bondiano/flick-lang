use super::*;
use crate::source::FileId;
use crate::syntax::parse;

/// The first attribute of `src`, read as a claim.
fn claim_of(src: &str) -> Result<Claim<'_>, String> {
    let parsed = parse(src, FileId::new(0));
    let attr = parsed
        .tree
        .nodes()
        .find(|n| n.kind == K::Attribute)
        .expect("attribute");
    read(attr, src).expect("a capability attribute")
}

fn reviewed_of(src: &str) -> Result<String, &'static str> {
    let parsed = parse(src, FileId::new(0));
    let attr = parsed
        .tree
        .nodes()
        .find(|n| n.kind == K::Attribute)
        .expect("attribute");
    reviewed(attr, src).expect("a reviewed attribute")
}

#[test]
fn reads_a_claim_with_and_without_conditions() {
    assert_eq!(
        claim_of("@capability DeepImmutable\ntype Bytes\n"),
        Ok(Claim {
            class: "DeepImmutable",
            when: Vec::new()
        })
    );
    assert_eq!(
        claim_of("@capability Send when Send k, Share v\ntype Map k v\n"),
        Ok(Claim {
            class: "Send",
            when: vec![("k", "Send"), ("v", "Share")]
        })
    );
}

#[test]
fn rejects_what_is_not_a_claim() {
    let cases = [
        ("@capability\ntype T\n", USAGE.to_owned()),
        (
            "@capability Sync\ntype T\n",
            "`@capability` claims `Send`, `Share` or `DeepImmutable`, not `Sync`".to_owned(),
        ),
        ("@capability Send if Send a\ntype T a\n", USAGE.to_owned()),
        ("@capability Send, Share\ntype T\n", USAGE.to_owned()),
        (
            "@capability Send when\ntype T a\n",
            "`when` lists the class each parameter needs: `when Send a`".to_owned(),
        ),
        (
            "@capability Send when Send\ntype T a\n",
            "`when` names a parameter of the type after `Send`: `when Send a`".to_owned(),
        ),
        (
            "@capability Send when Send a,\ntype T a\n",
            "a `when` list does not end with a comma".to_owned(),
        ),
        (
            "@capability Send when Send a Send b\ntype T a b\n",
            "commas separate the conditions of `when`: `when Send k, Send v`".to_owned(),
        ),
        (
            "@capability Send when Send a, Share a\ntype T a\n",
            "`when` lists `a` twice".to_owned(),
        ),
        (
            "@capability Send when Sync a\ntype T a\n",
            "`@capability` claims `Send`, `Share` or `DeepImmutable`, not `Sync`".to_owned(),
        ),
    ];
    for (src, why) in cases {
        assert_eq!(claim_of(src), Err(why), "{src}");
    }
}

#[test]
fn a_review_is_one_package_and_its_sha256_digest() {
    let digest = "0123456789abcdef".repeat(4);
    let good = format!("@reviewed \"pkg@1.2.0 sha256:{digest}\"\ntype T\n");
    assert_eq!(reviewed_of(&good), Ok(format!("pkg@1.2.0 sha256:{digest}")));
    let scoped = format!("@reviewed \"@scope/pkg@1.2.0 sha256:{digest}\"\ntype T\n");
    assert!(reviewed_of(&scoped).is_ok());
    for bad in [
        "@reviewed\ntype T\n".to_owned(),
        "@reviewed \"TODO\"\ntype T\n".to_owned(),
        format!("@reviewed \"pkg sha256:{digest}\"\ntype T\n"),
        "@reviewed \"pkg@1.2.0 sha256:abc\"\ntype T\n".to_owned(),
        format!(
            "@reviewed \"pkg@1.2.0 sha256:{}\"\ntype T\n",
            digest.to_uppercase()
        ),
        format!("@reviewed \"pkg@1.2.0 sha256:{digest}\", \"more\"\ntype T\n"),
    ] {
        assert_eq!(reviewed_of(&bad), Err(REVIEWED_USAGE), "{bad}");
    }
}
