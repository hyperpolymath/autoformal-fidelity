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
module Fidelity.Graded where

open import Agda.Builtin.List public using (List; []; _∷_)
open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Instances.Loss using (Grade; fin; inf; _+g_)
open import Fidelity.Crossing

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
