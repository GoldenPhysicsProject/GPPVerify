/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ZeroOrbitalDeepFinite
import Mathlib.Tactic

/-!
# Principal series deep, finite layer

`s = Δ` regardless; mechanism layer. Principal weight
at least quarter shadow. Finite form.
-/

noncomputable section

namespace GppPrincipalSeriesDeepFinite

/-- Principal weight datum. -/
def principalWeight (γ : ℝ) : ℝ :=
  1 / 4 + γ ^ 2

theorem principalWeight_ge (γ : ℝ) :
    (1 : ℝ) / 4 ≤ principalWeight γ := by
  unfold principalWeight
  have h : 0 ≤ γ ^ 2 := sq_nonneg γ
  linarith

theorem principalWeight_shadow (γ : ℝ) :
    principalWeight (-γ) = principalWeight γ := by
  simp [principalWeight]

end GppPrincipalSeriesDeepFinite

end

#print axioms GppPrincipalSeriesDeepFinite.principalWeight_ge
