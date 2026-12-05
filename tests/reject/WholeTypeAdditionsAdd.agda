{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0 AND CC-BY-SA-4.0
-- MPL-2.0 (code) and CC-BY-SA-4.0 (prose)
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
module WholeTypeAdditionsAdd where
open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Instances.Loss using (_+g_)
open import Fidelity.Crossing
open import Fidelity.Pipeline
open import Fidelity.GradedExamples using (module Injective; module Cancelling)
open import Fidelity.GradedAdditions

open Injective using (F₂)
open Cancelling using (F⊤)
open AdditionGrades F⊤ F₂ F⊤ blindspot forgetful
open WholeTypeAdditions F⊤ F₂ blindspot

-- Must fail: stage one read on all of its target (whole-type) does not
-- add to stage two to give the whole.  In the cancelling pipeline of E-4
-- the whole adds nothing and stage two adds nothing, while the
-- whole-type reading charges stage one for the phantom (GradedAdditions,
-- CancellingAdditions).
invalid : additions ≡ additionsT₁ +g additions₂
invalid = refl
