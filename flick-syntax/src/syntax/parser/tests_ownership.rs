#[test]
fn ownership_type_and_binder_modifiers_are_contextual() {
    for ok in [
        "linear type Upload (s : Region) (p : Phase)\n",
        "affine type Socket (s : Region)\n",
        "opaque linear unboxed type Token = Token Int\n",
        "opaque affine untagged type Mode = Fast = 1 | Slow = 2\n",
        "map : forall (linear a) (linear b). (a -> b)^c -> List a -> List b\n",
        "with_default : forall (affine a). a -> Option a -> a\n",
        "id_k : forall (linear a : Type) (affine b : Type). a -> b -> a\n",
        "class Box (linear a) =\n  open : a -> Int\n",
        "type AnyBox = forall (linear b). Pack b : AnyBox\n",
        "let linear = 1\nlet affine = 2\nlet f linear affine = linear + affine\n",
    ] {
        assert_eq!(
            errors(ok),
            Vec::<String>::new(),
            "unexpected errors for {ok}"
        );
    }
    for bad in [
        "linear type alias Bad = Int\n",
        "affine type alias Bad = Int\n",
        "linear type error Bad = Bad\n",
        "affine type module Bad =\n  type T\n",
        "linear kind Phase = Open | Closed\n",
        "linear type let F x = x\n",
        "affine type F : Type -> Type\n",
        "type Bad (linear a) = Bad a\n",
    ] {
        assert!(!errors(bad).is_empty(), "expected error for {bad}");
    }
}
