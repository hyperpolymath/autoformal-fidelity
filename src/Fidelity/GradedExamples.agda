{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0 AND CC-BY-SA-4.0
-- MPL-2.0 (code) and CC-BY-SA-4.0 (prose)
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Ladder E, the graded case: the falsification tests, computed by refl.
-- Every grade below is evaluated by Agda, not asserted.
--
--   G0-1  the fibre-count example of PROOF-LADDERS (former open rung 1):
--         stage one sends a, b to x and c to y; stage two sends x, y to u.
--         a: 1 then 1, whole 2.  c: 0 then 2, whole 2.  The stages add.
--         The whole-type reading of stage two does not: at c it is 1, and
--         0 + 1 is not 2.
--   G0-2  an injective pipeline: every grade is fin 0.
--   G0-3  the cancelling pipeline of E-4 (blindspot ⨾ forgetful): every
--         cut-relative grade is fin 0, as E-7 says; the whole-type grade of
--         stage two is fin 1 and does not add.
--   G0-4  a non-uniform case with three grade profiles:
--         stage one a, b ↦ x; c ↦ y; d ↦ z.  stage two x, y ↦ u; z ↦ v.
--         a, b: 1 then 1, whole 2.  c: 0 then 2, whole 2.  d: 0, 0, 0.
module Fidelity.GradedExamples where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Instances.Loss using (Grade; fin; inf; _+g_)
open import Fidelity.Crossing
open import Fidelity.Pipeline
open import Fidelity.Graded

----------------------------------------------------------------------
-- G0-1.  The fibre-count example.
module Ladder where
  data S : Set where a b c : S
  data T : Set where x y : T
  data U : Set where u : U

  _≟S_ : DecEq S
  a ≟S a = yes refl
  a ≟S b = no (λ ())
  a ≟S c = no (λ ())
  b ≟S a = no (λ ())
  b ≟S b = yes refl
  b ≟S c = no (λ ())
  c ≟S a = no (λ ())
  c ≟S b = no (λ ())
  c ≟S c = yes refl

  _≟T_ : DecEq T
  x ≟T x = yes refl
  x ≟T y = no (λ ())
  y ≟T x = no (λ ())
  y ≟T y = yes refl

  _≟U_ : DecEq U
  u ≟U u = yes refl

  FS : Finite S
  FS = record { _≟_ = _≟S_ ; elems = a ∷ b ∷ c ∷ []
              ; once = λ { a → refl ; b → refl ; c → refl } }

  FT : Finite T
  FT = record { _≟_ = _≟T_ ; elems = x ∷ y ∷ []
              ; once = λ { x → refl ; y → refl } }

  one : Crossing S T
  one = record { fwd = λ { a → x ; b → x ; c → y } ; back = λ { x → a ; y → c } }

  two : Crossing T U
  two = record { fwd = λ _ → u ; back = λ _ → x }

  open Grades FS _≟T_ _≟U_ one two
  open WholeType FT _≟U_ one two

  a₁ : grade₁ a ≡ fin 1
  a₁ = refl
  a₂ : grade₂ a ≡ fin 1
  a₂ = refl
  a-whole : grade a ≡ fin 2
  a-whole = refl

  c₁ : grade₁ c ≡ fin 0
  c₁ = refl
  c₂ : grade₂ c ≡ fin 2
  c₂ = refl
  c-whole : grade c ≡ fin 2
  c-whole = refl

  -- The stages add, element by element.
  adds : (grade a ≡ grade₁ a +g grade₂ a)
       × (grade b ≡ grade₁ b +g grade₂ b)
       × (grade c ≡ grade₁ c +g grade₂ c)
  adds = refl , refl , refl

  -- The whole-type reading of stage two does not add at c.
  cT₂ : gradeT₂ c ≡ fin 1
  cT₂ = refl

  whole-type-misses : grade c ≢ grade₁ c +g gradeT₂ c
  whole-type-misses ()

----------------------------------------------------------------------
-- G0-2.  An injective pipeline: identity, then a swap.
module Injective where
  _≟₂_ : DecEq Two
  real    ≟₂ real    = yes refl
  real    ≟₂ phantom = no (λ ())
  phantom ≟₂ real    = no (λ ())
  phantom ≟₂ phantom = yes refl

  F₂ : Finite Two
  F₂ = record { _≟_ = _≟₂_ ; elems = real ∷ phantom ∷ []
              ; once = λ { real → refl ; phantom → refl } }

  idc : Crossing Two Two
  idc = record { fwd = λ t → t ; back = λ t → t }

  swap : Two → Two
  swap real    = phantom
  swap phantom = real

  swapc : Crossing Two Two
  swapc = record { fwd = swap ; back = swap }

  open Grades F₂ _≟₂_ _≟₂_ idc swapc

  all-keep : (grade₁ real ≡ fin 0) × (grade₂ real ≡ fin 0) × (grade real ≡ fin 0)
           × (grade₁ phantom ≡ fin 0) × (grade₂ phantom ≡ fin 0) × (grade phantom ≡ fin 0)
  all-keep = refl , refl , refl , refl , refl , refl

----------------------------------------------------------------------
-- G0-3.  The cancelling pipeline of E-4.
module Cancelling where
  open Injective using (_≟₂_; F₂)

  _≟⊤_ : DecEq ⊤
  _ ≟⊤ _ = yes refl

  F⊤ : Finite ⊤
  F⊤ = record { _≟_ = _≟⊤_ ; elems = tt ∷ [] ; once = λ _ → refl }

  open Grades F⊤ _≟₂_ _≟⊤_ blindspot forgetful
  open WholeType F₂ _≟⊤_ blindspot forgetful

  -- E-7, graded: no cut-relative loss at either stage, none in the whole.
  all-keep : (grade₁ tt ≡ fin 0) × (grade₂ tt ≡ fin 0) × (grade tt ≡ fin 0)
  all-keep = refl , refl , refl

  -- The whole-type reading charges stage two for the phantom it collapses,
  -- and the sum then exceeds the whole.
  whole-type-charges : gradeT₂ tt ≡ fin 1
  whole-type-charges = refl

  whole-type-misses : grade tt ≢ grade₁ tt +g gradeT₂ tt
  whole-type-misses ()

----------------------------------------------------------------------
-- G0-4.  A non-uniform case with a second target.
module NonUniform where
  data S : Set where a b c d : S
  data T : Set where x y z : T
  data U : Set where u v : U

  _≟S_ : DecEq S
  a ≟S a = yes refl
  a ≟S b = no (λ ())
  a ≟S c = no (λ ())
  a ≟S d = no (λ ())
  b ≟S a = no (λ ())
  b ≟S b = yes refl
  b ≟S c = no (λ ())
  b ≟S d = no (λ ())
  c ≟S a = no (λ ())
  c ≟S b = no (λ ())
  c ≟S c = yes refl
  c ≟S d = no (λ ())
  d ≟S a = no (λ ())
  d ≟S b = no (λ ())
  d ≟S c = no (λ ())
  d ≟S d = yes refl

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
  v ≟U u = no (λ ())
  v ≟U v = yes refl

  FS : Finite S
  FS = record { _≟_ = _≟S_ ; elems = a ∷ b ∷ c ∷ d ∷ []
              ; once = λ { a → refl ; b → refl ; c → refl ; d → refl } }

  one : Crossing S T
  one = record { fwd = λ { a → x ; b → x ; c → y ; d → z }
               ; back = λ { x → a ; y → c ; z → d } }

  two : Crossing T U
  two = record { fwd = λ { x → u ; y → u ; z → v } ; back = λ { u → x ; v → z } }

  open Grades FS _≟T_ _≟U_ one two

  profile-a : (grade₁ a ≡ fin 1) × (grade₂ a ≡ fin 1) × (grade a ≡ fin 2)
  profile-a = refl , refl , refl

  profile-b : (grade₁ b ≡ fin 1) × (grade₂ b ≡ fin 1) × (grade b ≡ fin 2)
  profile-b = refl , refl , refl

  profile-c : (grade₁ c ≡ fin 0) × (grade₂ c ≡ fin 2) × (grade c ≡ fin 2)
  profile-c = refl , refl , refl

  profile-d : (grade₁ d ≡ fin 0) × (grade₂ d ≡ fin 0) × (grade d ≡ fin 0)
  profile-d = refl , refl , refl

----------------------------------------------------------------------
-- G2.  The whole-type sum claim is false, not merely unproven: per-stage
-- audits that read stage two on all of its source do not add up to the
-- whole.  Refuted by the cancelling pipeline of E-4.  The proof attempt
-- is kept as an expected rejection (tests/reject/WholeTypeStagesAdd).
whole-type-sum-false :
  (∀ {S T U : Set} (FS : Finite S) (FT : Finite T) (_≟U_ : DecEq U)
       (c : Crossing S T) (d : Crossing T U) (s : S)
     → Grades.grade  FS (Finite._≟_ FT) _≟U_ c d s
     ≡ Grades.grade₁ FS (Finite._≟_ FT) _≟U_ c d s +g WholeType.gradeT₂ FT _≟U_ c d s)
  → ⊥
whole-type-sum-false claim =
  Cancelling.whole-type-misses
    (claim Cancelling.F⊤ Injective.F₂ Cancelling._≟⊤_ blindspot forgetful tt)
