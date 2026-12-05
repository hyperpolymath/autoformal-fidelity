{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0 AND CC-BY-SA-4.0
-- MPL-2.0 (code) and CC-BY-SA-4.0 (prose)
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
module WholeTypeStagesAdd where
open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Instances.Loss using (_+g_)
open import Fidelity.Graded
open import Fidelity.GradedExamples

open Ladder using (c; FS; FT; _≟T_; _≟U_; one; two)
open Grades FS _≟T_ _≟U_ one two
open WholeType FT _≟U_ one two

-- Must fail: stage two read on all of its source (whole-type) does not
-- add to stage one to give the whole.  In the fibre-count example the
-- element c has whole grade fin 2, stage-one grade fin 0 and whole-type
-- stage-two grade fin 1 (GradedExamples, G0-1; PROOF-LADDERS open rung 1).
invalid : grade c ≡ grade₁ c +g gradeT₂ c
invalid = refl
