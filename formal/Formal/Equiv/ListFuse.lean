import Formal.Equiv.ListFuse.Equiv
import Formal.Equiv.ListFuse.Zip

/-!
# Contextual equivalence: fusing `List.map`, `List.filter`, and `List.fold_left`

Umbrella module re-exporting the contextual-equivalence (`CtxEquiv`) fusion laws
for pure, non-throwing `List.map`, `List.filter`, and `List.fold_left` pipelines:
- `map_fold_ctxEquiv`: `fold_left g init (map f xs)` ≡ `fold_left (fun acc x -> g acc (f x)) init xs`
- `filter_fold_ctxEquiv`: `fold_left g init (filter p xs)` ≡ `fold_left (fun acc x -> if p x then g acc x else acc) init xs`
- `map_filter_fold_ctxEquiv`: `fold_left g init (filter p (map f xs))` ≡
    `fold_left (fun acc x -> let y = f x in if p y then g acc y else acc) init xs`
-/
