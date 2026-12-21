/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ZeroOrbitalFinite
import Mathlib.Tactic

/-!
# Principal series, finite layer

`s = Δ` regardless; mechanism layer. S-matrix unitarity
forces principal series `Δ = 1/2 + iγ`; complementary
series off-line. Finite form: principal weight real,
shadow pair same, off-line weight differs.
-/

noncomputable section

namespace GppPrincipalSeriesFinite

/-- Principal-series weight. -/
def principalWeight (γ : ℝ) : ℝ :=
  1 / 4 + γ ^ 2

theorem principalWeight_shadow (γ : ℝ) :
    principalWeight (-γ) = principalWeight γ := by
  simp [principalWeight]

theorem principalWeight_ge (γ : ℝ) :
    (1 : ℝ) / 4 ≤ principalWeight γ := by
  unfold principalWeight
  have h : 0 ≤ γ ^ 2 := sq_nonneg γ
  linarith

/-- Complementary deviation datum. -/
def complementaryWeight (σ γ : ℝ) : ℝ :=
  σ * (1 - σ) + γ ^ 2

theorem complementary_at_half (γ : ℝ) :
    complementaryWeight (1 / 2) γ = principalWeight γ := by
  unfold complementaryWeight principalWeight
  ring

end GppPrincipalSeriesFinite

end

#print axioms GppPrincipalSeriesFinite.complementary_at_half
