/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Eb/N0, finite exact cases

Langlands joint (Daniel, 2026-12-28). Ratio form stated;
unit, halving and extraction cases exact. Information prose only.
-/

noncomputable section

namespace GppEbN0

def ratio (S R N0 : ℝ) : ℝ := S / (R * N0)

theorem unit (R N0 : ℝ) (hR : R ≠ 0) (hN : N0 ≠ 0) :
    ratio (R * N0) R N0 = 1 := by
  unfold ratio
  field_simp

theorem double_R (S R N0 : ℝ) : ratio S (2 * R) N0 = ratio S R N0 / 2 := by
  unfold ratio
  ring

theorem extract (S R N0 : ℝ) (hR : R ≠ 0) (hN : N0 ≠ 0) :
    ratio S R N0 * (R * N0) = S := by
  unfold ratio
  field_simp

end GppEbN0

end

#print axioms GppEbN0.unit
#print axioms GppEbN0.double_R
#print axioms GppEbN0.extract
