-- Bags over three letters, where many lists stand for one bag: the quotient of
-- lists, and how many there are of each letter.
module Flick.Bags where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.List using (List; []; _∷_; _++_)
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.SetQuotients as Quotient

data Letter : Type where
  a b c : Letter

Counts : Type
Counts = ℕ × ℕ × ℕ

-- What a bag can do. Its order is nobody's business, so nothing here shows it.

record Bag (S : Type) : Type where
  field
    nothing : S
    insert : Letter → S → S
    union : S → S → S
    count : Letter → S → ℕ

open Bag public

-- How many of each

add : Letter → Counts → Counts
add a (x , y , z) = suc x , y , z
add b (x , y , z) = x , suc y , z
add c (x , y , z) = x , y , suc z

plus : Counts → Counts → Counts
plus (x , y , z) (x′ , y′ , z′) = x + x′ , y + y′ , z + z′

of : Letter → Counts → ℕ
of a (x , _ , _) = x
of b (_ , y , _) = y
of c (_ , _ , z) = z

counted : Bag Counts
nothing counted = 0 , 0 , 0
insert counted = add
union counted = plus
count counted = of

-- Lists, where two with the same letters are one

tally : List Letter → Counts
tally [] = 0 , 0 , 0
tally (x ∷ xs) = add x (tally xs)

Same : List Letter → List Letter → Type
Same xs ys = tally xs ≡ tally ys

Mixed : Type
Mixed = List Letter / Same

isSetCounts : isSet Counts
isSetCounts = isSet× isSetℕ (isSet× isSetℕ isSetℕ)

-- An operation is one of bags only if it takes lists that are the same to
-- lists that are the same. That is the work here.

add-plus : (x : Letter) (v w : Counts) → add x (plus v w) ≡ plus (add x v) w
add-plus a v w = refl
add-plus b v w = refl
add-plus c v w = refl

tally-++ : (xs ys : List Letter) → tally (xs ++ ys) ≡ plus (tally xs) (tally ys)
tally-++ [] ys = refl
tally-++ (x ∷ xs) ys = cong (add x) (tally-++ xs ys) ∙ add-plus x (tally xs) (tally ys)

join : Mixed → Mixed → Mixed
join = Quotient.rec2 squash/ (λ xs ys → [ xs ++ ys ])
  (λ xs xs′ ys e → eq/ _ _ (tally-++ xs ys ∙ cong (λ v → plus v (tally ys)) e ∙ sym (tally-++ xs′ ys)))
  (λ xs ys ys′ e → eq/ _ _ (tally-++ xs ys ∙ cong (plus (tally xs)) e ∙ sym (tally-++ xs ys′)))

mixed : Bag Mixed
nothing mixed = [ [] ]
insert mixed x = Quotient.rec squash/ (λ xs → [ x ∷ xs ]) (λ xs ys e → eq/ _ _ (cong (add x) e))
union mixed = join
count mixed x = Quotient.rec isSetℕ (λ xs → of x (tally xs)) (λ xs ys e → cong (of x) e)

-- The two are one type up to an equivalence. Back goes a sorted list.

many : Letter → ℕ → List Letter → List Letter
many x zero xs = xs
many x (suc n) xs = x ∷ many x n xs

sorted : Counts → List Letter
sorted (x , y , z) = many a x (many b y (many c z []))

tally-sorted : (v : Counts) → tally (sorted v) ≡ v
tally-sorted (suc x , y , z) = cong (add a) (tally-sorted (x , y , z))
tally-sorted (zero , suc y , z) = cong (add b) (tally-sorted (zero , y , z))
tally-sorted (zero , zero , suc z) = cong (add c) (tally-sorted (zero , zero , z))
tally-sorted (zero , zero , zero) = refl

counts : Mixed ≃ Counts
counts = isoToEquiv (iso
  (Quotient.rec isSetCounts tally (λ _ _ e → e))
  (λ v → [ sorted v ])
  tally-sorted
  (Quotient.elimProp (λ _ → squash/ _ _) (λ xs → eq/ _ _ (tally-sorted (tally xs)))))

-- As for a protocol: a square for each operation gives a path.

record Preserves {S T : Type} (f : S → T) (A : Bag S) (B : Bag T) : Type where
  field
    on-nothing : f (nothing A) ≡ nothing B
    on-insert : (x : Letter) (s : S) → f (insert A x s) ≡ insert B x (f s)
    on-union : (s t : S) → f (union A s t) ≡ union B (f s) (f t)
    on-count : (x : Letter) (s : S) → count A x s ≡ count B x (f s)

open Preserves public

module _ {S T : Type} (e : S ≃ T) (A : Bag S) (B : Bag T) (keeps : Preserves (equivFun e) A B) where

  over : {s : S} {t : T} → equivFun e s ≡ t → PathP (λ i → ua e i) s t
  over = ua-gluePath e

  same : Path (Σ[ S ∈ Type ] Bag S) (S , A) (T , B)
  same i = ua e i , bag
    where
    bag : Bag (ua e i)
    nothing bag = over (on-nothing keeps) i
    insert bag x = ua→ {e = e} {B = λ i → ua e i} {f₁ = insert B x} (λ s → over (on-insert keeps x s)) i
    union bag = ua→ {e = e} {B = λ i → ua e i → ua e i} {f₁ = union B}
      (λ s → ua→ {e = e} {B = λ i → ua e i} {f₁ = union B (equivFun e s)} (λ t → over (on-union keeps s t))) i
    count bag x = ua→ {e = e} {B = λ _ → ℕ} {f₁ = count B x} (on-count keeps x) i

counts-keep : Preserves (equivFun counts) mixed counted
on-nothing counts-keep = refl
on-insert counts-keep x = Quotient.elimProp (λ _ → isSetCounts _ _) (λ xs → refl)
on-union counts-keep = Quotient.elimProp2 (λ _ _ → isSetCounts _ _) tally-++
on-count counts-keep x = Quotient.elimProp (λ _ → isSetℕ _ _) (λ xs → refl)

-- Laws, proved of numbers and moved to the lists

Law : Type₁
Law = {S : Type} → Bag S → Type

UnionCommutes UnionIsOneByOne CountAdds : Law
UnionCommutes {S} A = (s t : S) → union A s t ≡ union A t s
UnionIsOneByOne {S} A = (x : Letter) (s t : S) → insert A x (union A s t) ≡ union A (insert A x s) t
CountAdds {S} A = (x : Letter) (s t : S) → count A x (union A s t) ≡ count A x s + count A x t

union-commutes : UnionCommutes counted
union-commutes (x , y , z) (x′ , y′ , z′) i = +-comm x x′ i , +-comm y y′ i , +-comm z z′ i

union-is-one-by-one : UnionIsOneByOne counted
union-is-one-by-one = add-plus

count-adds : CountAdds counted
count-adds a v w = refl
count-adds b v w = refl
count-adds c v w = refl

to-lists : (L : Law) → L counted → L mixed
to-lists L = subst (λ A → L (snd A)) (sym (same counts mixed counted counts-keep))

union-commutes-mixed : UnionCommutes mixed
union-commutes-mixed = to-lists UnionCommutes union-commutes

union-is-one-by-one-mixed : UnionIsOneByOne mixed
union-is-one-by-one-mixed = to-lists UnionIsOneByOne union-is-one-by-one

count-adds-mixed : CountAdds mixed
count-adds-mixed = to-lists CountAdds count-adds

-- The same by the definition of the quotient, without a path

union-commutes-direct : UnionCommutes mixed
union-commutes-direct = Quotient.elimProp2 (λ _ _ → squash/ _ _)
  (λ xs ys → eq/ _ _ (tally-++ xs ys ∙ union-commutes (tally xs) (tally ys) ∙ sym (tally-++ ys xs)))

union-is-one-by-one-direct : UnionIsOneByOne mixed
union-is-one-by-one-direct x = Quotient.elimProp2 (λ _ _ → squash/ _ _) (λ xs ys → refl)

count-adds-direct : CountAdds mixed
count-adds-direct x = Quotient.elimProp2 (λ _ _ → isSetℕ _ _)
  (λ xs ys → cong (of x) (tally-++ xs ys) ∙ count-adds x (tally xs) (tally ys))
