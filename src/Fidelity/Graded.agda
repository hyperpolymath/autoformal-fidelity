{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0 AND CC-BY-SA-4.0
-- MPL-2.0 (code) and CC-BY-SA-4.0 (prose)
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Ladder E, the graded case of pre-registered statement 2 (stage
-- accounting).  The zero-loss case is Cut.agda (E-5 to E-7).
--
-- The grade of a stage at a source element is a COUNT, read relative to
-- the cut as E-5 reads collapses (owner ruling, 2026-12-04, "cut-relative
-- count"):
--
--   grade₁ s  the other source elements stage one sends where it sends s;
--   grade₂ s  the source elements stage two newly sends where s goes:
--             stage one kept them apart from s, stage two does not;
--   grade  s  the other source elements the whole pipeline sends where it
--             sends s.
--
-- All three are values of resource-algebra's Loss grade.  A count is
-- always `fin n`: keep is `fin 0`, residue is `fin n` with n ≥ 1.  The
-- grade `inf` (forget) is never produced here, because a crossing is a
-- total function on a finite source.
--
-- The count needs a finite source with decidable equality, and decidable
-- equality on the later types; nothing else.  No standard library: the
-- list type is Agda's builtin.
--
--   stages-add   for every source element s,
--                grade s ≡ grade₁ s +g grade₂ s.
--   keep₁→ …     grade fin 0 everywhere is the zero-loss case: grade₁
--                is no Collapse of stage one, grade₂ no ReachCollapse,
--                grade no Collapse of the whole (both directions each).
--   graded-no-collapse-join / -split   E-5 recovered from stages-add.
--
-- What this proves: these grades ARE the counts and the counts add.  It
-- does not prove that a whole-type audit adds (it does not:
-- GradedExamples, whole-type-sum-false).
module Fidelity.Graded where

open import Agda.Builtin.List public using (List; []; _∷_)
open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Instances.Loss using (Grade; fin; inf; _+g_; fin-injective)
open import Fidelity.Crossing
open import Fidelity.Pipeline using (_⨾_)
open import Fidelity.Cut using (ReachCollapse)

----------------------------------------------------------------------
-- Decisions and counting.
data Dec (A : Set) : Set where
  yes : A → Dec A
  no  : ¬ A → Dec A

DecEq : Set → Set
DecEq A = (a b : A) → Dec (a ≡ b)

dec-× : {A B : Set} → Dec A → Dec B → Dec (A × B)
dec-× (yes a) (yes b) = yes (a , b)
dec-× (yes _) (no nb) = no (λ p → nb (snd p))
dec-× (no na) _       = no (λ p → na (fst p))

dec-¬ : {A : Set} → Dec A → Dec (¬ A)
dec-¬ (yes a) = no (λ na → na a)
dec-¬ (no na) = yes na

-- 1 when the decision says yes, 0 when it says no.
ind : {A : Set} → Dec A → Nat
ind (yes _) = 1
ind (no _)  = 0

-- How many entries of the list satisfy P.
count : {A : Set} {P : A → Set} → ((a : A) → Dec (P a)) → List A → Nat
count p []       = 0
count p (x ∷ xs) = ind (p x) + count p xs

-- A finite type: decidable equality and a list holding every element
-- exactly once, so that a count over the list is a number of elements.
record Finite (A : Set) : Set where
  field
    _≟_   : DecEq A
    elems : List A
    once  : ∀ a → count (λ x → x ≟ a) elems ≡ 1

----------------------------------------------------------------------
-- Counting lemmas.
⊥-elim : {A : Set} → ⊥ → A
⊥-elim ()

+-interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
+-interchange a b c d =
  trans (+-assoc a b (c + d))
  (trans (cong (a +_) (trans (sym (+-assoc b c d))
                      (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
         (sym (+-assoc a c (b + d))))

+-zero : ∀ m n → m + n ≡ 0 → (m ≡ 0) × (n ≡ 0)
+-zero zero    n e = refl , e
+-zero (suc m) n ()

+-mono-≤ : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono-≤ {b = b} {c = c} p q = ≤-trans (+-monoˡ-≤ c p) (+-monoʳ-≤ b q)

-- When P is exactly Q or R, and never both, the indicators add.
ind-split : {P Q R : Set} (p : Dec P) (q : Dec Q) (r : Dec R)
          → (P → Q ⊎ R) → (Q → P) → (R → P) → (Q → ¬ R)
          → ind p ≡ ind q + ind r
ind-split (yes _)  (yes x)  (yes y)  _   _  _  qr = ⊥-elim (qr x y)
ind-split (yes _)  (yes _)  (no _)   _   _  _  _  = refl
ind-split (yes _)  (no _)   (yes _)  _   _  _  _  = refl
ind-split (yes w)  (no nq)  (no nr)  pqr _  _  _  with pqr w
... | inj₁ x = ⊥-elim (nq x)
... | inj₂ y = ⊥-elim (nr y)
ind-split (no np)  (yes x)  _        _   qp _  _  = ⊥-elim (np (qp x))
ind-split (no np)  (no _)   (yes y)  _   _  rp _  = ⊥-elim (np (rp y))
ind-split (no _)   (no _)   (no _)   _   _  _  _  = refl

-- Pointwise addition of indicators is addition of counts.
count-split : {A : Set} {P Q R : A → Set}
              (p : ∀ a → Dec (P a)) (q : ∀ a → Dec (Q a)) (r : ∀ a → Dec (R a))
            → (∀ a → ind (p a) ≡ ind (q a) + ind (r a))
            → ∀ xs → count p xs ≡ count q xs + count r xs
count-split p q r h []       = refl
count-split p q r h (x ∷ xs) =
  trans (cong₂ _+_ (h x) (count-split p q r h xs))
        (+-interchange (ind (q x)) (ind (r x)) (count q xs) (count r xs))

-- Nothing satisfies P: the count is zero.
count-none : {A : Set} {P : A → Set} (p : ∀ a → Dec (P a))
           → (∀ a → ¬ P a) → ∀ xs → count p xs ≡ 0
count-none p h []       = refl
count-none p h (x ∷ xs) with p x
... | yes px = ⊥-elim (h x px)
... | no _   = count-none p h xs

ind-mono : {P Q : Set} (q : Dec Q) (p : Dec P) → (Q → P) → ind q ≤ ind p
ind-mono (yes _) (yes _) _ = ≤-refl 1
ind-mono (yes x) (no np) f = ⊥-elim (np (f x))
ind-mono (no _)  _       _ = z≤n

-- A weaker predicate never counts more.
count-mono : {A : Set} {P Q : A → Set}
             (q : ∀ a → Dec (Q a)) (p : ∀ a → Dec (P a))
           → (∀ a → Q a → P a) → ∀ xs → count q xs ≤ count p xs
count-mono q p f []       = z≤n
count-mono q p f (x ∷ xs) = +-mono-≤ (ind-mono (q x) (p x) (f x)) (count-mono q p f xs)

-- Over a finite type, an element that satisfies P is counted: a zero
-- count means nothing satisfies P.
module _ {A : Set} (F : Finite A) where
  open Finite F

  counted : {P : A → Set} (p : ∀ a → Dec (P a)) (a : A) → P a → count p elems ≢ 0
  counted {P} p a pa e = _≤_.unle (subst (1 ≤_) e one≤)
    where
    one≤ : 1 ≤ count p elems
    one≤ = subst (_≤ count p elems) (once a)
                 (count-mono (λ x → x ≟ a) p (λ x eq → subst P (sym eq) pa) elems)

----------------------------------------------------------------------
-- The grades of a two-stage pipeline, per source element.
module Grades {S T U : Set} (FS : Finite S) (_≟T_ : DecEq T) (_≟U_ : DecEq U)
              (c : Crossing S T) (d : Crossing T U) where
  open Finite FS renaming (_≟_ to _≟S_)

  -- Stage one merges s' with s: another element, sent to the same place.
  Merged₁ : S → S → Set
  Merged₁ s s' = (s' ≢ s) × (fwd c s' ≡ fwd c s)

  -- Stage two merges s' with s anew, read after stage one: stage one
  -- kept them apart, stage two sends them to the same place.  This is
  -- E-5's ReachCollapse, at a fixed s.
  Merged₂ : S → S → Set
  Merged₂ s s' = (fwd c s' ≢ fwd c s) × (fwd d (fwd c s') ≡ fwd d (fwd c s))

  -- The whole pipeline merges s' with s.
  Merged : S → S → Set
  Merged s s' = (s' ≢ s) × (fwd d (fwd c s') ≡ fwd d (fwd c s))

  merged₁? : ∀ s s' → Dec (Merged₁ s s')
  merged₁? s s' = dec-× (dec-¬ (s' ≟S s)) (fwd c s' ≟T fwd c s)

  merged₂? : ∀ s s' → Dec (Merged₂ s s')
  merged₂? s s' =
    dec-× (dec-¬ (fwd c s' ≟T fwd c s)) (fwd d (fwd c s') ≟U fwd d (fwd c s))

  merged? : ∀ s s' → Dec (Merged s s')
  merged? s s' = dec-× (dec-¬ (s' ≟S s)) (fwd d (fwd c s') ≟U fwd d (fwd c s))

  grade₁ grade₂ grade : S → Grade
  grade₁ s = fin (count (merged₁? s) elems)
  grade₂ s = fin (count (merged₂? s) elems)
  grade  s = fin (count (merged?  s) elems)

  --------------------------------------------------------------------
  -- G2.  Stage accounting, graded: for every source element, the whole
  -- grade is the stage-one grade followed (+g) by the cut-relative
  -- stage-two grade.

  -- Pointwise: a whole-pipeline merge is a stage-one merge or a new
  -- stage-two merge, and never both.
  split-point : ∀ s s' → ind (merged? s s') ≡ ind (merged₁? s s') + ind (merged₂? s s')
  split-point s s' =
    ind-split (merged? s s') (merged₁? s s') (merged₂? s s')
      to
      (λ m → fst m , cong (fwd d) (snd m))
      (λ m → (λ e → fst m (cong (fwd c) e)) , snd m)
      (λ m₁ m₂ → fst m₂ (snd m₁))
    where
    to : Merged s s' → Merged₁ s s' ⊎ Merged₂ s s'
    to m with fwd c s' ≟T fwd c s
    ... | yes e₁ = inj₁ (fst m , e₁)
    ... | no ne₁ = inj₂ (ne₁ , snd m)

  stages-add : ∀ s → grade s ≡ grade₁ s +g grade₂ s
  stages-add s =
    cong fin (count-split (merged? s) (merged₁? s) (merged₂? s) (split-point s) elems)

  --------------------------------------------------------------------
  -- G2.  Grade fin 0 everywhere is the zero-loss case: no Collapse of
  -- stage one, no ReachCollapse of stage two, no Collapse of the whole.

  keep₁→ : (∀ s → grade₁ s ≡ fin 0) → ¬ Collapse c
  keep₁→ k (s , s' , e , ne) =
    counted FS (merged₁? s) s' ((λ p → ne (sym p)) , sym e) (fin-injective (k s))

  →keep₁ : ¬ Collapse c → ∀ s → grade₁ s ≡ fin 0
  →keep₁ nc s = cong fin (count-none (merged₁? s)
    (λ s' m → nc (s , s' , sym (snd m) , (λ p → fst m (sym p)))) elems)

  keep₂→ : (∀ s → grade₂ s ≡ fin 0) → ¬ ReachCollapse c d
  keep₂→ k (s , s' , e , ne) =
    counted FS (merged₂? s) s' ((λ p → ne (sym p)) , sym e) (fin-injective (k s))

  →keep₂ : ¬ ReachCollapse c d → ∀ s → grade₂ s ≡ fin 0
  →keep₂ nr s = cong fin (count-none (merged₂? s)
    (λ s' m → nr (s , s' , sym (snd m) , (λ p → fst m (sym p)))) elems)

  keep→ : (∀ s → grade s ≡ fin 0) → ¬ Collapse (c ⨾ d)
  keep→ k (s , s' , e , ne) =
    counted FS (merged? s) s' ((λ p → ne (sym p)) , sym e) (fin-injective (k s))

  →keep : ¬ Collapse (c ⨾ d) → ∀ s → grade s ≡ fin 0
  →keep n s = cong fin (count-none (merged? s)
    (λ s' m → n (s , s' , sym (snd m) , (λ p → fst m (sym p)))) elems)

  -- The whole keeps s exactly when both stages keep s.
  keep-join : ∀ s → grade₁ s ≡ fin 0 → grade₂ s ≡ fin 0 → grade s ≡ fin 0
  keep-join s k₁ k₂ = trans (stages-add s) (cong₂ _+g_ k₁ k₂)

  keep-split : ∀ s → grade s ≡ fin 0 → (grade₁ s ≡ fin 0) × (grade₂ s ≡ fin 0)
  keep-split s k = cong fin (fst z) , cong fin (snd z)
    where
    z = +-zero (count (merged₁? s) elems) (count (merged₂? s) elems)
               (fin-injective (trans (sym (stages-add s)) k))

  -- E-5 again, now as the fin 0 case of the graded theorem: the graded
  -- case extends the zero-loss case (Cut.agda: no-collapse-join,
  -- no-collapse-split).
  graded-no-collapse-join : ¬ Collapse c → ¬ ReachCollapse c d → ¬ Collapse (c ⨾ d)
  graded-no-collapse-join nc nr =
    keep→ (λ s → keep-join s (→keep₁ nc s) (→keep₂ nr s))

  graded-no-collapse-split : ¬ Collapse (c ⨾ d) → (¬ Collapse c) × (¬ ReachCollapse c d)
  graded-no-collapse-split n =
    keep₁→ (λ s → fst (keep-split s (→keep n s))) ,
    keep₂→ (λ s → snd (keep-split s (→keep n s)))

----------------------------------------------------------------------
-- The whole-type reading of stage two, for contrast: count every other
-- element of T that stage two sends where it sends fwd c s, whether or
-- not stage one reaches it.  This is the per-stage audit that E-4 and
-- the fibre-count example show does not add up.
module WholeType {S T U : Set} (FT : Finite T) (_≟U_ : DecEq U)
                 (c : Crossing S T) (d : Crossing T U) where
  open Finite FT renaming (_≟_ to _≟T_; elems to elemsT)

  MergedT₂ : S → T → Set
  MergedT₂ s t = (t ≢ fwd c s) × (fwd d t ≡ fwd d (fwd c s))

  mergedT₂? : ∀ s t → Dec (MergedT₂ s t)
  mergedT₂? s t = dec-× (dec-¬ (t ≟T fwd c s)) (fwd d t ≟U fwd d (fwd c s))

  gradeT₂ : S → Grade
  gradeT₂ s = fin (count (mergedT₂? s) elemsT)
