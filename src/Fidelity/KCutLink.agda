{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0 AND CC-BY-SA-4.0
-- MPL-2.0 (code) and CC-BY-SA-4.0 (prose)
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Ladder E, the graded case linked to K-CUT-LOSS: pre-registered
-- statement 2 as an instance of choreographic-types' `kcut-loss` with
-- the resource algebra R = Loss.
--
-- Encoding (owner ruling, 2026-12-04, "3 standpoints chain"): one global
-- type per source element s, over three standpoints,
--
--   source (0) --grade₁ s--> intermediate (1) --grade₂ s--> target (2)
--
-- so stage k is the interaction between consecutive standpoints.
--
-- What each part proves, exactly:
--   * kcut-loss (upstream) proves that the ACCOUNTS AGREE: for any
--     grades written on the interactions, the global accumulation cut at
--     any consistent frontier and restricted to a standpoint equals that
--     standpoint's local reading up to the projected cut.  It does not
--     say where the grades come from.
--   * Fidelity.Graded (G2) proves that the grades written here ARE the
--     cut-relative counts, and that they add to the whole count.
--   * Together (statement-2, whole-is-local): the whole-pipeline count
--     at s is the intermediate standpoint's local reading, and each
--     successive cut reads the stages accumulated so far.
module Fidelity.KCutLink where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Instances.Loss
open import Choreographic.Party using (Party)
open import Choreographic.Global Loss
open import Choreographic.Local Loss
open import Choreographic.Projection Loss
open import Choreographic.KCut Loss using (kcut-loss)
open import Fidelity.Crossing
open import Fidelity.Graded using (DecEq; Finite; module Grades)

source intermediate target : Party
source       = 0
intermediate = 1
target       = 2

-- A global type without choices: every cut of it is consistent for
-- every party.  Recursion on the index, so no case split needs
-- constructor injectivity (--cubical-compatible).
ChoiceFree : Global → Set
ChoiceFree end                = ⊤
ChoiceFree (msg _ _ _ G)      = ChoiceFree G
ChoiceFree (choice _ _ _ _ _) = ⊥

choice-free-consistent : ∀ p {G} → ChoiceFree G → (κ : Cut G) → Consistent p κ
choice-free-consistent p cf stop                 = stop
choice-free-consistent p cf (cont-msg κ)         = cont-msg (choice-free-consistent p cf κ)
choice-free-consistent p () (cont-choice κ₁ κ₂)

module Link {S T U : Set} (FS : Finite S) (_≟T_ : DecEq T) (_≟U_ : DecEq U)
            (c : Crossing S T) (d : Crossing T U) where
  open Grades FS _≟T_ _≟U_ c d renaming (grade to whole)

  pipeline : S → Global
  pipeline s = msg source intermediate (grade₁ s) (msg intermediate target (grade₂ s) end)

  well-formed : ∀ s → WellFormed (pipeline s)
  well-formed s = msg (λ ()) (msg (λ e → zero≢one (cong pred e)) end)
    where
    zero≢one : 0 ≢ 1
    zero≢one ()

  consistent : ∀ p s (κ : Cut (pipeline s)) → Consistent p κ
  consistent p s = choice-free-consistent p tt

  -- The cuts at successive points: before the pipeline, after stage
  -- one, after stage two.
  before after-one after-two : ∀ s → Cut (pipeline s)
  before    s = stop
  after-one s = cont-msg stop
  after-two s = cont-msg (cont-msg stop)

  --------------------------------------------------------------------
  -- Statement 2, as an instance of kcut-loss with R = Loss: for every
  -- source element, standpoint and cut, the global accounting restricted
  -- to the standpoint equals the standpoint's local reading up to the
  -- projected cut.
  statement-2 : ∀ s p (κ : Cut (pipeline s))
              → grade↾ p (pipeline s ↾ κ) ≡ lgrade (proj p (pipeline s) ↾ₗ cutproj p κ)
  statement-2 s p κ = kcut-loss p (pipeline s) κ (consistent p s κ)

  --------------------------------------------------------------------
  -- What the global accounting is, at each standpoint and cut: the
  -- grades of G2, so the counts.
  global-is-whole : ∀ s → grade (pipeline s) ≡ whole s
  global-is-whole s = trans (cong (grade₁ s +g_) (+g-unitʳ (grade₂ s))) (sym (stages-add s))

  intermediate-is-whole : ∀ s → grade↾ intermediate (pipeline s ↾ after-two s) ≡ whole s
  intermediate-is-whole = global-is-whole

  intermediate-after-one : ∀ s → grade↾ intermediate (pipeline s ↾ after-one s) ≡ grade₁ s
  intermediate-after-one s = +g-unitʳ (grade₁ s)

  source-reads-stage-one : ∀ s → grade↾ source (pipeline s) ≡ grade₁ s
  source-reads-stage-one s = +g-unitʳ (grade₁ s)

  target-reads-stage-two : ∀ s → grade↾ target (pipeline s) ≡ grade₂ s
  target-reads-stage-two s = +g-unitʳ (grade₂ s)

  -- The whole-pipeline count at s is the intermediate standpoint's local
  -- reading of the whole pipeline; cut after stage one, it is grade₁.
  whole-is-local : ∀ s
    → whole s ≡ lgrade (proj intermediate (pipeline s) ↾ₗ cutproj intermediate (after-two s))
  whole-is-local s = trans (sym (intermediate-is-whole s)) (statement-2 s intermediate (after-two s))

  stage-one-is-local : ∀ s
    → grade₁ s ≡ lgrade (proj intermediate (pipeline s) ↾ₗ cutproj intermediate (after-one s))
  stage-one-is-local s =
    trans (sym (intermediate-after-one s)) (statement-2 s intermediate (after-one s))
