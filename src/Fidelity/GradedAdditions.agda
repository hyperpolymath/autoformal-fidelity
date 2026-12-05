{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0 AND CC-BY-SA-4.0
-- MPL-2.0 (code) and CC-BY-SA-4.0 (prose)
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Ladder E, rung F2b: graded additions, the coverage direction of E-6,
-- in the cut-relative reading of the owner ruling of 2026-12-04.
-- Graded.agda (E-8) is the loss direction.
--
-- A loss is charged to a source element; an addition is charged to a
-- target element.  So the grades here are per TARGET element u, values
-- of resource-algebra's Loss grade, each fin 0 (keep) or fin 1:
--
--   addition  u  the whole pipeline adds u: nothing in S reaches it;
--   addition₂ u  stage two adds u: nothing in T reaches it.  The last
--                stage is read on all of its source, as E-6 reads it
--                (Covered d);
--   addition₁ u  stage one adds u, read up to what stage two tells
--                apart: stage two reaches u, but from nothing stage one
--                reaches.  This is E-6's CoveredUpTo failing at u.
--
--   additions-add   for every target element u,
--                   addition u ≡ addition₁ u +g addition₂ u;
--   totals-add      the same for the counts over the whole target;
--   keep→ …         fin 0 everywhere is E-6's zero case: Covered (c ⨾ d),
--                   CoveredUpTo c d, Covered d (both directions each);
--   graded-covered-join / -split   E-6 recovered from additions-add.
--
-- Deficiency (H2), one stage-level theorem with the same counts, not a
-- second grade: |S| − |image| for the whole is stage one's deficiency
-- plus stage two's, read on the image of stage one (deficiency-add).
-- The image is then counted from both sides: |S| = image + deficiency
-- and |U| = image + additions.
--
-- The grade inf (forget) is never produced: a count on a finite type is
-- finite.  The whole-type reading of stage one does not add
-- (whole-type-additions-false; tests/reject/WholeTypeAdditionsAdd).
module Fidelity.GradedAdditions where

open import Agda.Builtin.Nat using (_-_)
open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Instances.Loss using (Grade; fin; _+g_; fin-injective)
open import Fidelity.Crossing
open import Fidelity.Pipeline using (_⨾_; forgetful)
open import Fidelity.Cut using (CoveredUpTo)
open import Fidelity.Graded
open import Fidelity.GradedExamples using (module Injective; module Cancelling; module NonUniform)

----------------------------------------------------------------------
-- Searching a finite type, from Graded's count.

-- An element satisfying P is found, or P counts zero.
find : {A : Set} {P : A → Set} (p : ∀ a → Dec (P a)) (xs : List A)
     → Σ A P ⊎ (count p xs ≡ 0)
find p []       = inj₂ refl
find p (x ∷ xs) with p x
... | yes px = inj₁ (x , px)
... | no _   = find p xs

dec-Σ : {A : Set} {P : A → Set} → Finite A → (∀ a → Dec (P a)) → Dec (Σ A P)
dec-Σ F p with find p (Finite.elems F)
... | inj₁ w = yes w
... | inj₂ z = no (λ w → counted F p (fst w) (snd w) z)

ind-zero : {A : Set} (p : Dec A) → ind p ≡ 0 → ¬ A
ind-zero (yes _) ()
ind-zero (no na) _ = na

ind-none : {A : Set} (p : Dec A) → ¬ A → ind p ≡ 0
ind-none (yes a) na = ⊥-elim (na a)
ind-none (no _)  _  = refl

ind-compl : {A : Set} (p : Dec A) → 1 ≡ ind p + ind (dec-¬ p)
ind-compl (yes _) = refl
ind-compl (no _)  = refl

dec-stable : {A : Set} → Dec A → ¬ ¬ A → A
dec-stable (yes a) _  = a
dec-stable (no na) nn = ⊥-elim (nn na)

-- The number of elements of a finite type.
size : {A : Set} → Finite A → Nat
size F = count {P = λ _ → ⊤} (λ _ → yes tt) (Finite.elems F)

----------------------------------------------------------------------
-- F2b.  The grades of the additions, per target element.
module AdditionGrades {S T U : Set} (FS : Finite S) (FT : Finite T) (FU : Finite U)
                 (c : Crossing S T) (d : Crossing T U) where
  open Finite FU renaming (_≟_ to _≟U_; elems to elemsU)

  reach? : ∀ u → Dec (Fibre (c ⨾ d) u)
  reach? u = dec-Σ FS (λ s → fwd d (fwd c s) ≟U u)

  reach₂? : ∀ u → Dec (Fibre d u)
  reach₂? u = dec-Σ FT (λ t → fwd d t ≟U u)

  -- The whole pipeline adds u.
  Added : U → Set
  Added u = SansFibre (c ⨾ d) u

  -- Stage one adds u, read up to stage two: stage two reaches u, the
  -- whole does not.
  Added₁ : U → Set
  Added₁ u = Fibre d u × SansFibre (c ⨾ d) u

  -- Stage two adds u, read on all of T.
  Added₂ : U → Set
  Added₂ u = SansFibre d u

  added? : ∀ u → Dec (Added u)
  added? u = dec-¬ (reach? u)

  added₁? : ∀ u → Dec (Added₁ u)
  added₁? u = dec-× (reach₂? u) (dec-¬ (reach? u))

  added₂? : ∀ u → Dec (Added₂ u)
  added₂? u = dec-¬ (reach₂? u)

  addition addition₁ addition₂ : U → Grade
  addition  u = fin (ind (added?  u))
  addition₁ u = fin (ind (added₁? u))
  addition₂ u = fin (ind (added₂? u))

  -- Pointwise: the whole adds u exactly when stage one adds it up to
  -- stage two or stage two adds it, and never both.
  split-point : ∀ u → ind (added? u) ≡ ind (added₁? u) + ind (added₂? u)
  split-point u =
    ind-split (added? u) (added₁? u) (added₂? u)
      to
      snd
      (λ a₂ r → a₂ (fwd c (fst r) , snd r))
      (λ a₁ a₂ → a₂ (fst a₁))
    where
    to : Added u → Added₁ u ⊎ Added₂ u
    to a with reach₂? u
    ... | yes r  = inj₁ (r , a)
    ... | no nr = inj₂ nr

  additions-add : ∀ u → addition u ≡ addition₁ u +g addition₂ u
  additions-add u = cong fin (split-point u)

  -- The same, counted over the whole target.
  additions additions₁ additions₂ : Grade
  additions  = fin (count added?  elemsU)
  additions₁ = fin (count added₁? elemsU)
  additions₂ = fin (count added₂? elemsU)

  totals-add : additions ≡ additions₁ +g additions₂
  totals-add = cong fin (count-split added? added₁? added₂? split-point elemsU)

  --------------------------------------------------------------------
  -- Grade fin 0 everywhere is the zero-addition case of E-6.

  keep→ : (∀ u → addition u ≡ fin 0) → Covered (c ⨾ d)
  keep→ k u = dec-stable (reach? u) (ind-zero (added? u) (fin-injective (k u)))

  →keep : Covered (c ⨾ d) → ∀ u → addition u ≡ fin 0
  →keep cov u = cong fin (ind-none (added? u) (λ a → a (cov u)))

  keep₁→ : (∀ u → addition₁ u ≡ fin 0) → CoveredUpTo c d
  keep₁→ k t = dec-stable (reach? (fwd d t))
    (λ nr → ind-zero (added₁? (fwd d t)) (fin-injective (k (fwd d t))) ((t , refl) , nr))

  →keep₁ : CoveredUpTo c d → ∀ u → addition₁ u ≡ fin 0
  →keep₁ cu u = cong fin (ind-none (added₁? u) (λ a →
    snd a (fst (cu (fst (fst a))) , trans (snd (cu (fst (fst a)))) (snd (fst a)))))

  keep₂→ : (∀ u → addition₂ u ≡ fin 0) → Covered d
  keep₂→ k u = dec-stable (reach₂? u) (ind-zero (added₂? u) (fin-injective (k u)))

  →keep₂ : Covered d → ∀ u → addition₂ u ≡ fin 0
  →keep₂ cd u = cong fin (ind-none (added₂? u) (λ a → a (cd u)))

  -- The whole keeps u exactly when both stages keep u.
  keep-join : ∀ u → addition₁ u ≡ fin 0 → addition₂ u ≡ fin 0 → addition u ≡ fin 0
  keep-join u k₁ k₂ = trans (additions-add u) (cong₂ _+g_ k₁ k₂)

  keep-split : ∀ u → addition u ≡ fin 0 → (addition₁ u ≡ fin 0) × (addition₂ u ≡ fin 0)
  keep-split u k = cong fin (fst z) , cong fin (snd z)
    where
    z = +-zero (ind (added₁? u)) (ind (added₂? u))
               (fin-injective (trans (sym (additions-add u)) k))

  -- E-6 again, as the fin 0 case of the graded theorem (Cut.agda:
  -- covered-join, covered-split).
  graded-covered-join : Covered d → CoveredUpTo c d → Covered (c ⨾ d)
  graded-covered-join cd cu = keep→ (λ u → keep-join u (→keep₁ cu u) (→keep₂ cd u))

  graded-covered-split : Covered (c ⨾ d) → Covered d × CoveredUpTo c d
  graded-covered-split cov =
    keep₂→ (λ u → snd (keep-split u (→keep cov u))) ,
    keep₁→ (λ u → fst (keep-split u (→keep cov u)))

----------------------------------------------------------------------
-- The whole-type reading of stage one, for contrast: count every element
-- of T that stage one does not reach, whether or not stage two tells it
-- apart from one it does.
module WholeTypeAdditions {S T : Set} (FS : Finite S) (FT : Finite T)
                          (c : Crossing S T) where
  addedT₁? : ∀ t → Dec (SansFibre c t)
  addedT₁? t = dec-¬ (dec-Σ FS (λ s → Finite._≟_ FT (fwd c s) t))

  additionsT₁ : Grade
  additionsT₁ = fin (count addedT₁? (Finite.elems FT))

----------------------------------------------------------------------
-- H2.  Deficiency, |S| − |image|, with the counts above.

sum : {A : Set} → (A → Nat) → List A → Nat
sum f []       = 0
sum f (x ∷ xs) = f x + sum f xs

sum-0 : {A : Set} (xs : List A) → sum (λ _ → 0) xs ≡ 0
sum-0 []       = refl
sum-0 (x ∷ xs) = sum-0 xs

sum-cong : {A : Set} {f g : A → Nat} → (∀ a → f a ≡ g a) → ∀ xs → sum f xs ≡ sum g xs
sum-cong h []       = refl
sum-cong h (x ∷ xs) = cong₂ _+_ (h x) (sum-cong h xs)

sum-mono : {A : Set} {f g : A → Nat} → (∀ a → f a ≤ g a) → ∀ xs → sum f xs ≤ sum g xs
sum-mono h []       = z≤n
sum-mono h (x ∷ xs) = +-mono-≤ (h x) (sum-mono h xs)

sum-+ : {A : Set} (f g : A → Nat) → ∀ xs
      → sum (λ a → f a + g a) xs ≡ sum f xs + sum g xs
sum-+ f g []       = refl
sum-+ f g (x ∷ xs) =
  trans (cong ((f x + g x) +_) (sum-+ f g xs))
        (+-interchange (f x) (g x) (sum f xs) (sum g xs))

count-sum : {A : Set} {P : A → Set} (p : ∀ a → Dec (P a)) → ∀ xs
          → count p xs ≡ sum (λ a → ind (p a)) xs
count-sum p []       = refl
count-sum p (x ∷ xs) = cong (ind (p x) +_) (count-sum p xs)

-- A double count can be taken in either order.
sum-swap : {A B : Set} {R : A → B → Set} (r : ∀ a b → Dec (R a b))
           (xs : List A) (ys : List B)
         → sum (λ b → count (λ a → r a b) xs) ys ≡ sum (λ a → count (λ b → r a b) ys) xs
sum-swap r []       ys = sum-0 ys
sum-swap r (x ∷ xs) ys =
  trans (sum-+ (λ b → ind (r x b)) (λ b → count (λ a → r a b) xs) ys)
        (cong₂ _+_ (sym (count-sum (r x) ys)) (sum-swap r xs ys))

ind-ext : {P Q : Set} (p : Dec P) (q : Dec Q) → (P → Q) → (Q → P) → ind p ≡ ind q
ind-ext (yes _)  (yes _)  _ _ = refl
ind-ext (yes x)  (no nq)  f _ = ⊥-elim (nq (f x))
ind-ext (no np)  (yes y)  _ g = ⊥-elim (np (g y))
ind-ext (no _)   (no _)   _ _ = refl

count-ext : {A : Set} {P Q : A → Set} (p : ∀ a → Dec (P a)) (q : ∀ a → Dec (Q a))
          → (∀ a → P a → Q a) → (∀ a → Q a → P a) → ∀ xs → count p xs ≡ count q xs
count-ext p q f g []       = refl
count-ext p q f g (x ∷ xs) = cong₂ _+_ (ind-ext (p x) (q x) (f x) (g x)) (count-ext p q f g xs)

ind-by : {P : Set} {n : Nat} (p : Dec P) → (P → n ≡ 1) → (¬ P → n ≡ 0) → n ≡ ind p
ind-by (yes x) h _ = h x
ind-by (no nx) _ g = g nx

≢0→1≤ : ∀ n → n ≢ 0 → 1 ≤ n
≢0→1≤ zero    nz = ⊥-elim (nz refl)
≢0→1≤ (suc n) _  = s≤s z≤n

-- A map reaches no more than it is given: if every b satisfying R is
-- f a for some a satisfying Q, then R counts no more than Q.
image-bound : {A B : Set} (FA : Finite A) (FB : Finite B) (f : A → B)
              {Q : A → Set} {R : B → Set}
              (q : ∀ a → Dec (Q a)) (r : ∀ b → Dec (R b))
            → (∀ b → R b → Σ A (λ a → Q a × (f a ≡ b)))
            → count r (Finite.elems FB) ≤ count q (Finite.elems FA)
image-bound FA FB f {Q} q r w =
  subst (count r ys ≤_) total
    (subst (_≤ sum (λ b → count (λ a → qf a b) xs) ys) (sym (count-sum r ys))
           (sum-mono each ys))
  where
  xs = Finite.elems FA
  ys = Finite.elems FB
  _≟B_ = Finite._≟_ FB

  qf : ∀ a b → Dec (Q a × (f a ≡ b))
  qf a b = dec-× (q a) (f a ≟B b)

  each : ∀ b → ind (r b) ≤ count (λ a → qf a b) xs
  each b with r b
  ... | yes rb = ≢0→1≤ _ (counted FA (λ a → qf a b) (fst (w b rb)) (snd (w b rb)))
  ... | no _   = z≤n

  per : ∀ a → count (qf a) ys ≡ ind (q a)
  per a = ind-by (q a)
    (λ qa → trans (count-ext (qf a) (λ b → b ≟B f a)
                     (λ b m → sym (snd m)) (λ b e → qa , sym e) ys)
                  (Finite.once FB (f a)))
    (λ nq → count-none (qf a) (λ b m → nq (fst m)) ys)

  total : sum (λ b → count (λ a → qf a b) xs) ys ≡ count q xs
  total = trans (sum-swap qf xs ys) (trans (sum-cong per xs) (sym (count-sum q xs)))

≤→plus : ∀ {m n} → m ≤ n → n ≡ m + (n - m)
≤→plus {zero}            _      = refl
≤→plus {suc _} {zero}    (le ())
≤→plus {suc _} {suc _}   p      = cong suc (≤→plus (≤-pred p))

plus-minus : ∀ m k → (m + k) - m ≡ k
plus-minus zero    k = refl
plus-minus (suc m) k = plus-minus m k

monus-chain : ∀ {a b n} → a ≤ b → b ≤ n → n - a ≡ (n - b) + (b - a)
monus-chain {a} {b} {n} p q =
  trans (cong (_- a) e)
  (trans (plus-minus a ((b - a) + (n - b))) (+-comm (b - a) (n - b)))
  where
  e : n ≡ a + ((b - a) + (n - b))
  e = trans (≤→plus q) (trans (cong (_+ (n - b)) (≤→plus p)) (+-assoc a (b - a) (n - b)))

module Deficiency {S T U : Set} (FS : Finite S) (FT : Finite T) (FU : Finite U)
                  (c : Crossing S T) (d : Crossing T U) where
  open AdditionGrades FS FT FU c d using (reach?; added?)

  reach₁? : ∀ t → Dec (Fibre c t)
  reach₁? t = dec-Σ FS (λ s → Finite._≟_ FT (fwd c s) t)

  image₁ image : Nat
  image₁ = count reach₁? (Finite.elems FT)   -- |image of stage one|
  image  = count reach?  (Finite.elems FU)   -- |image of the whole|

  image₁≤size : image₁ ≤ size FS
  image₁≤size = image-bound FS FT (fwd c) {Q = λ _ → ⊤} (λ _ → yes tt) reach₁?
                  (λ t r → fst r , tt , snd r)

  -- Stage two read on the image of stage one: the cut-relative reading.
  image≤image₁ : image ≤ image₁
  image≤image₁ = image-bound FT FU (fwd d) reach₁? reach?
                   (λ u r → fwd c (fst r) , (fst r , refl) , snd r)

  deficiency deficiency₁ deficiency₂ : Nat
  deficiency  = size FS - image
  deficiency₁ = size FS - image₁
  deficiency₂ = image₁ - image

  deficiency-add : deficiency ≡ deficiency₁ + deficiency₂
  deficiency-add = monus-chain image≤image₁ image₁≤size

  -- The image counted from both sides.
  size-source : size FS ≡ image + deficiency
  size-source = ≤→plus (≤-trans image≤image₁ image₁≤size)

  size-target : size FU ≡ image + count added? (Finite.elems FU)
  size-target = count-split {P = λ _ → ⊤} (λ _ → yes tt) reach? added?
                  (λ u → ind-compl (reach? u)) (Finite.elems FU)

----------------------------------------------------------------------
-- Computed examples.  Every grade below is evaluated by Agda.

-- The cancelling pipeline of E-4: no cut-relative addition at either
-- stage, none in the whole, no deficiency.  The whole-type reading of
-- stage one charges it for the phantom, and the sum then exceeds the
-- whole.
module CancellingAdditions where
  open Injective using (F₂)
  open Cancelling using (F⊤)
  open AdditionGrades F⊤ F₂ F⊤ blindspot forgetful
  open WholeTypeAdditions F⊤ F₂ blindspot
  open Deficiency F⊤ F₂ F⊤ blindspot forgetful

  all-keep : (addition tt ≡ fin 0) × (addition₁ tt ≡ fin 0) × (addition₂ tt ≡ fin 0)
  all-keep = refl , refl , refl

  no-deficiency : (deficiency ≡ 0) × (deficiency₁ ≡ 0) × (deficiency₂ ≡ 0)
  no-deficiency = refl , refl , refl

  whole-type-charges : additionsT₁ ≡ fin 1
  whole-type-charges = refl

  whole-type-misses : additions ≢ additionsT₁ +g additions₂
  whole-type-misses ()

-- Both stages add.  Stage one sends a to x; stage two sends x, y to u
-- and z to v; w is reached by nothing.  v: stage one adds it up to
-- stage two (z reaches it, nothing from stage one does).  w: stage two
-- adds it.
module BothAdd where
  data S : Set where a : S
  data T : Set where x y z : T
  data U : Set where u v w : U

  _≟S_ : DecEq S
  a ≟S a = yes refl

  _≟T_ : DecEq T
  x ≟T x = yes refl
  x ≟T y = no (λ ())
  x ≟T z = no (λ ())
  y ≟T x = no (λ ())
  y ≟T y = yes refl
  y ≟T z = no (λ ())
  z ≟T x = no (λ ())
  z ≟T y = no (λ ())
  z ≟T z = yes refl

  _≟U_ : DecEq U
  u ≟U u = yes refl
  u ≟U v = no (λ ())
  u ≟U w = no (λ ())
  v ≟U u = no (λ ())
  v ≟U v = yes refl
  v ≟U w = no (λ ())
  w ≟U u = no (λ ())
  w ≟U v = no (λ ())
  w ≟U w = yes refl

  FS : Finite S
  FS = record { _≟_ = _≟S_ ; elems = a ∷ [] ; once = λ { a → refl } }

  FT : Finite T
  FT = record { _≟_ = _≟T_ ; elems = x ∷ y ∷ z ∷ []
              ; once = λ { x → refl ; y → refl ; z → refl } }

  FU : Finite U
  FU = record { _≟_ = _≟U_ ; elems = u ∷ v ∷ w ∷ []
              ; once = λ { u → refl ; v → refl ; w → refl } }

  one : Crossing S T
  one = record { fwd = λ _ → x ; back = λ _ → a }

  two : Crossing T U
  two = record { fwd = λ { x → u ; y → u ; z → v } ; back = λ { u → x ; v → z ; w → x } }

  open AdditionGrades FS FT FU one two

  profile-u : (addition u ≡ fin 0) × (addition₁ u ≡ fin 0) × (addition₂ u ≡ fin 0)
  profile-u = refl , refl , refl

  profile-v : (addition v ≡ fin 1) × (addition₁ v ≡ fin 1) × (addition₂ v ≡ fin 0)
  profile-v = refl , refl , refl

  profile-w : (addition w ≡ fin 1) × (addition₁ w ≡ fin 0) × (addition₂ w ≡ fin 1)
  profile-w = refl , refl , refl

  totals : (additions ≡ fin 2) × (additions₁ ≡ fin 1) × (additions₂ ≡ fin 1)
  totals = refl , refl , refl

-- Deficiency on the non-uniform pipeline of GradedExamples (G0-4):
-- four sources, three reached by stage one, two by the whole.
module NonUniformDeficiency where
  open NonUniform using (S; T; U; x; y; z; u; v; _≟T_; _≟U_; FS; one; two)

  FT : Finite T
  FT = record { _≟_ = _≟T_ ; elems = x ∷ y ∷ z ∷ []
              ; once = λ { x → refl ; y → refl ; z → refl } }

  FU : Finite U
  FU = record { _≟_ = _≟U_ ; elems = u ∷ v ∷ []
              ; once = λ { u → refl ; v → refl } }

  open Deficiency FS FT FU one two

  counts : (size FS ≡ 4) × (image₁ ≡ 3) × (image ≡ 2)
  counts = refl , refl , refl

  deficiencies : (deficiency₁ ≡ 1) × (deficiency₂ ≡ 1) × (deficiency ≡ 2)
  deficiencies = refl , refl , refl

----------------------------------------------------------------------
-- The whole-type sum claim for additions is false, not merely unproven.
-- Refuted by the cancelling pipeline; the proof attempt is kept as an
-- expected rejection (tests/reject/WholeTypeAdditionsAdd).
whole-type-additions-false :
  (∀ {S T U : Set} (FS : Finite S) (FT : Finite T) (FU : Finite U)
       (c : Crossing S T) (d : Crossing T U)
     → AdditionGrades.additions FS FT FU c d
     ≡ WholeTypeAdditions.additionsT₁ FS FT c +g AdditionGrades.additions₂ FS FT FU c d)
  → ⊥
whole-type-additions-false claim =
  CancellingAdditions.whole-type-misses
    (claim Cancelling.F⊤ Injective.F₂ Cancelling.F⊤ blindspot forgetful)
