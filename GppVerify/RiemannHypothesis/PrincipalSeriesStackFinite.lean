/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ZeroOrbitalStackFinite
import Mathlib.Tactic

/-!
# Principal series stack, finite layer

`s = Δ` regardless; mechanism layer. Principal series
weight 1/4+γ², complementary at half equal. Finite form.
-/

noncomputable section

namespace GppPrincipalSeriesStackFinite

/-- Principal weight datum. -/
def principalWeight (γ : ℝ) : ℝ :=
  1 / 4 + γ ^ 2

theorem principalWeight_ge (γ : ℝ) :
    1 / 4 ≤ principalWeight γ := by
  unfold principalWeight
  have h : 0 ≤ γ ^ 2 := by positivity
  linarith

theorem principalWeight_shadow (γ : ℝ) :
    principalWeight (-γ) = principalWeight γ := by
  simp [principalWeight]

end GppPrincipalSeriesStackFinite

end

#print axioms GppPrincipalSeriesStackFinite.principalWeight_ge
