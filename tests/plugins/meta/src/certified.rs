//! An IR hook that sends evidence with what it changed: the body of each
//! function `added` is `41`, and the one of `forged` is `99`, both as a sum that
//! the host can check. Without one of them the program goes back as it came.

use flick_ir::{ExprKind, ItemKind, Lit, Program};
use sha2::{Digest, Sha256};

const BYTES: u8 = 2;
const TEXT: u8 = 3;
const ARRAY: u8 = 4;

/// The head of a value in canonical CBOR.
fn head(out: &mut Vec<u8>, major: u8, len: usize) {
    let major = major << 5;
    match (u8::try_from(len), u16::try_from(len), u32::try_from(len)) {
        (Ok(len @ 0..24), ..) => out.push(major | len),
        (Ok(len), ..) => out.extend([major | 0x18, len]),
        (_, Ok(len), _) => {
            out.push(major | 0x19);
            out.extend(len.to_be_bytes());
        }
        (.., Ok(len)) => {
            out.push(major | 0x1a);
            out.extend(len.to_be_bytes());
        }
        _ => unreachable!("a guest has 32-bit addresses"),
    }
}

fn run(out: &mut Vec<u8>, major: u8, bytes: &[u8]) {
    head(out, major, bytes.len());
    out.extend(bytes);
}

pub(crate) fn transform(given: Vec<u8>) -> Result<Vec<u8>, String> {
    let mut program = Program::from_cbor(&given).map_err(|e| e.to_string())?;
    let mut changed = Vec::new();
    for module in &mut program.modules {
        for item in &mut module.items {
            let ItemKind::Value { name, body, .. } = &mut item.kind else {
                continue;
            };
            let sum = match name.as_str() {
                "added" => 41,
                "forged" => 99,
                _ => continue,
            };
            if let ExprKind::Lambda { body, .. } = &mut body.kind {
                body.kind = ExprKind::Lit(Lit::Int(sum));
                changed.push((module.name.clone(), name.clone()));
            }
        }
    }
    if changed.is_empty() {
        return Ok(given);
    }
    let mut out = Vec::new();
    head(&mut out, ARRAY, 3);
    run(&mut out, TEXT, b"flick:certified-ir:v1");
    out.push(1);
    head(&mut out, ARRAY, 3);
    run(&mut out, BYTES, &Sha256::digest(&given));
    run(&mut out, BYTES, &program.to_cbor());
    head(&mut out, ARRAY, changed.len());
    for (module, function) in changed {
        head(&mut out, ARRAY, 5);
        run(&mut out, TEXT, module.as_bytes());
        run(&mut out, TEXT, function.as_bytes());
        head(&mut out, ARRAY, 1); // the body of the function
        out.push(0);
        head(&mut out, ARRAY, 0); // no facts of the place
        head(&mut out, ARRAY, 1);
        run(&mut out, TEXT, b"linear");
    }
    Ok(out)
}
