/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Partial-wave Argand circle, finite exact form

Dynamics joint (Daniel, 2026-12-28). Amplitude
`a = sinδ cosδ + i sin²δ` stated: modulus, imaginary part,
resonance, zero control. Derivation prose only.
-/

noncomputable section

namespace GppArgand

def amplitude (δ : ℝ) : ℂ :=
  ⟨Real.sin δ * Real.cos δ, Real.sin δ ^ 2⟩

theorem normSq_amplitude (δ : ℝ) :
    Complex.normSq (amplitude δ) = Real.sin δ ^ 2 := by
  unfold amplitude
  rw [Complex.normSq_apply]
  have h := Real.sin_sq_add_cos_sq δ
  nlinarith

theorem im_amplitude (δ : ℝ) :
    (amplitude δ).im = Real.sin δ ^ 2 := rfl

theorem resonance : amplitude (Real.pi / 2) = Complex.I := by
  unfold amplitude
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
  ext <;> simp

theorem control_zero : amplitude 0 = 0 := by
  unfold amplitude
  simp

end GppArgand

end

#print axioms GppArgand.normSq_amplitude
#print axioms GppArgand.im_amplitude
#print axioms GppArgand.resonance
#print axioms GppArgand.control_zero
