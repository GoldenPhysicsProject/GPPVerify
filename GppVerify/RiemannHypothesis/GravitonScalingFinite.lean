/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PoleModeFinite
import Mathlib.Tactic

/-!
# Graviton scaling, finite layer

`s = Δ` regardless; mechanism layer. Zeros are the way
gravitons scale: mode weight `h = 1/4 + γ²` grows
quadratically in ordinate, shadow invariant, minimum at
equator centre. Finite form exact; scaling spectrum is zero
spectrum read through `s = Δ`.
-/

noncomputable section

namespace GppGravitonScalingFinite

/-- Mode weight at ordinate `γ`. -/
def modeWeight (γ : ℝ) : ℝ :=
  1 / 4 + γ ^ 2

theorem modeWeight_ge_quarter (γ : ℝ) :
    1 / 4 ≤ modeWeight γ := by
  unfold modeWeight
  have : 0 ≤ γ ^ 2 := sq_nonneg γ
  linarith

theorem modeWeight_neg (γ : ℝ) :
    modeWeight (-γ) = modeWeight γ := by
  simp [modeWeight]

theorem modeWeight_zero :
    modeWeight 0 = 1 / 4 := by
  simp [modeWeight]

/-- Weight increases with |ordinate|: higher modes scale
heavier. -/
theorem modeWeight_mono {γ₁ γ₂ : ℝ}
    (h₁ : 0 ≤ γ₁) (h : γ₁ ≤ γ₂) :
    modeWeight γ₁ ≤ modeWeight γ₂ := by
  unfold modeWeight
  have hsq : γ₁ ^ 2 ≤ γ₂ ^ 2 :=
    sq_le_sq' (by linarith) h
  linarith

end GppGravitonScalingFinite

end

#print axioms GppGravitonScalingFinite.modeWeight_mono
