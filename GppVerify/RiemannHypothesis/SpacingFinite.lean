/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ArchimedeanDensity
import Mathlib.Tactic

/-!
# Spacing, finite layer

`s = Δ` regardless; mechanism layer. Mean zero spacing at
height `T` is inverse archimedean density. Finite form:
spacing positive above `2π`, decreasing in height, and
density times spacing is one — the unfolding normalization
that pair correlation measures fluctuations against.
-/

noncomputable section

namespace GppSpacingFinite

open GppArchimedeanDensity

/-- Mean spacing at height `T`. -/
def meanSpacing (T : ℝ) : ℝ :=
  (archDensity T)⁻¹

theorem meanSpacing_pos {T : ℝ} (hT : 2 * Real.pi < T) :
    0 < meanSpacing T :=
  inv_pos.mpr (archDensity_pos hT)

/-- Density times spacing is one: unfolding normalization. -/
theorem density_mul_spacing {T : ℝ} (hT : 2 * Real.pi < T) :
    archDensity T * meanSpacing T = 1 :=
  mul_inv_cancel₀ (ne_of_gt (archDensity_pos hT))

/-- Spacing decreases with height: zeros crowd. -/
theorem meanSpacing_anti {T₁ T₂ : ℝ}
    (h₁ : 2 * Real.pi < T₁) (h : T₁ ≤ T₂) :
    meanSpacing T₂ ≤ meanSpacing T₁ := by
  unfold meanSpacing
  have hpos₂ : 0 < archDensity T₂ :=
    archDensity_pos (by linarith)
  exact (inv_le_inv₀ hpos₂ (archDensity_pos h₁)).mpr
    (archDensity_mono (by linarith [Real.pi_pos]) h)

end GppSpacingFinite

end

#print axioms GppSpacingFinite.meanSpacing_anti
