/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SewingAdditivityConjectureFinite
import Mathlib.Tactic

/-!
# Centre uniqueness conjecture, finite layer

Touchstone question, BamBam turn, Daniel 2026-12-24:
does negative slope force uniqueness of centre zero for
D sigma - D (1-sigma) finite, or multiple crossings?
Finite answer: strict antitonicity forces unique zero.
Negative slope at centre alone does not: cubic
F sigma = -(sigma-1/2) + 4 (sigma-1/2)^3 has centre
zero and crossings at sigma = 0 and sigma = 1.
Failure log: slope-at-a-point is local, uniqueness is
global monotonicity. `s = Δ` regardless; finite form.
-/

noncomputable section

namespace GppCentreUniquenessConjectureFinite

theorem unique_zero_of_strictAnti {F : ℝ → ℝ}
    (hF : StrictAnti F) (hcentre : F (1 / 2) = 0)
    {σ : ℝ} (hσ : F σ = 0) :
    σ = 1 / 2 := by
  have h := hF.injective (a₁ := σ) (a₂ := 1 / 2)
  apply h
  rw [hσ, hcentre]

/-- Cubic crossing counterexample datum. -/
def cubicCross (σ : ℝ) : ℝ :=
  -(σ - 1 / 2) + 4 * (σ - 1 / 2) ^ 3

theorem cubicCross_centre :
    cubicCross (1 / 2) = 0 := by
  norm_num [cubicCross]

theorem cubicCross_zero :
    cubicCross 0 = 0 := by
  norm_num [cubicCross]

theorem cubicCross_one :
    cubicCross 1 = 0 := by
  norm_num [cubicCross]

end GppCentreUniquenessConjectureFinite

end

#print axioms GppCentreUniquenessConjectureFinite.unique_zero_of_strictAnti
