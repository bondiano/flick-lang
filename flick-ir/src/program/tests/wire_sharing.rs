//! The wire type table depends on the structure of types, never on whether
//! equal types share an allocation.

use super::program;
use crate::{Expr, ExprKind, IrType, ItemKind, Lit, Stage, TypeInterner, TypeRef};

/// The types of `pair : (Float, Float -> Float)` with its elements typed
/// `Float` and `Float -> Float`, every handle made by `ty`.
fn typed(ty: &mut dyn FnMut(IrType) -> TypeRef) -> crate::Program {
    let mut float = || {
        ty(IrType::Named {
            module: "Prelude".into(),
            name: "Float".into(),
            args: Vec::new(),
        })
    };
    let (f1, f2, f3, f4, f5) = (float(), float(), float(), float(), float());
    let fun = ty(IrType::Fun {
        param: f1,
        stage: Stage::Pure,
        result: f2,
    });
    let fun_again = ty(IrType::Fun {
        param: f3,
        stage: Stage::Pure,
        result: f4,
    });
    let pair = ty(IrType::Tuple(vec![f5.clone(), fun.clone()]));
    let mut p = program(1.0);
    let span = p.modules[0].items[0].span;
    let a = Expr::with_ty(ExprKind::Lit(Lit::Float(1.0)), span, Some(f5));
    let b = Expr::with_ty(ExprKind::Lit(Lit::Float(2.0)), span, Some(fun_again));
    p.modules[0].items[0].kind = ItemKind::Value {
        name: "pair".into(),
        type_params: Vec::new(),
        dicts: Vec::new(),
        dict_constraints: Vec::new(),
        ty: Some(pair.clone()),
        inline: None,
        optimize: None,
        body: Expr::with_ty(ExprKind::Tuple(vec![a, b]), span, Some(pair)),
    };
    p
}

#[test]
fn the_wire_table_ignores_how_equal_types_share_allocations() {
    let mut interner = TypeInterner::new();
    let shared = typed(&mut |ty| interner.intern(ty));
    let fresh = typed(&mut TypeRef::new);
    let json = shared.to_json();
    let raw: serde_json::Value = serde_json::from_str(&json).expect("JSON");
    // Float, Float -> Float and the pair, each once
    assert_eq!(raw["types"].as_array().map(Vec::len), Some(3));
    assert_eq!(fresh.to_json(), json);
    assert_eq!(fresh.as_view().to_json(), json);
    #[cfg(feature = "cbor")]
    {
        let cbor = shared.to_cbor();
        assert_eq!(fresh.to_cbor(), cbor);
        assert_eq!(fresh.as_view().to_cbor(), cbor);
        assert_eq!(shared.as_view().to_cbor(), cbor);
    }
}
