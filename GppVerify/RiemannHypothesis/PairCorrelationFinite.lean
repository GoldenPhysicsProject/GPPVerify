/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SpacingFinite
import Mathlib.Tactic

/-!
# Pair correlation, finite layer

`s = Δ` regardless; mechanism layer. Unfolded pair differences
measure zero repulsion against Poisson. Finite form: unfolded
difference is density times raw difference, symmetric in
absolute value, zero exactly on the diagonal, and scaling
linearly with density. The GUE sine-kernel limit is the
statement about these unfolded differences in the full theory.
-/

noncomputable section

namespace GppPairCorrelationFinite

open GppArchimedeanDensity

/-- Unfolded difference of two ordinates at height `T`. -/
def unfoldedDiff (T γ₁ γ₂ : ℝ) : ℝ :=
  archDensity T * (γ₁ - γ₂)

theorem unfoldedDiff_self (T γ : ℝ) :
    unfoldedDiff T γ γ = 0 := by
  simp [unfoldedDiff]

theorem unfoldedDiff_antisymm (T γ₁ γ₂ : ℝ) :
    unfoldedDiff T γ₂ γ₁ = -unfoldedDiff T γ₁ γ₂ := by
  unfold unfoldedDiff
  ring

/-- Repulsion scale: distinct ordinates above `2π` have
nonzero unfolded difference. -/
theorem unfoldedDiff_ne_zero {T γ₁ γ₂ : ℝ}
    (hT : 2 * Real.pi < T) (h : γ₁ ≠ γ₂) :
    unfoldedDiff T γ₁ γ₂ ≠ 0 := by
  unfold unfoldedDiff
  exact mul_ne_zero (ne_of_gt (archDensity_pos hT))
    (sub_ne_zero.mpr h)

/-- Unfolding is linear in the raw difference. -/
theorem unfoldedDiff_add (T γ₁ γ₂ γ₃ : ℝ) :
    unfoldedDiff T γ₁ γ₃ =
      unfoldedDiff T γ₁ γ₂ + unfoldedDiff T γ₂ γ₃ := by
  unfold unfoldedDiff
  ring

end GppPairCorrelationFinite

end

#print axioms GppPairCorrelationFinite.unfoldedDiff_ne_zero
