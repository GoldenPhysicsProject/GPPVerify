/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Rabi amplitude, finite exact form

Dynamics joint (Daniel, 2026-12-28). Amplitude form
`Ω²/(Ω²+δ²)` stated: resonance, equal detuning, frequency square,
zero-drive control. Derivation prose only.
-/

noncomputable section

namespace GppRabi

def amplitude (Ω δ : ℝ) : ℝ := Ω ^ 2 / (Ω ^ 2 + δ ^ 2)

theorem resonance {Ω : ℝ} (hΩ : Ω ≠ 0) :
    amplitude Ω 0 = 1 := by
  unfold amplitude
  simp [hΩ]

theorem equal_detuning {Ω : ℝ} (hΩ : Ω ≠ 0) :
    amplitude Ω Ω = 1 / 2 := by
  unfold amplitude
  field_simp
  ring

theorem frequency_sq (Ω δ : ℝ) :
    (Real.sqrt (Ω ^ 2 + δ ^ 2)) ^ 2 = Ω ^ 2 + δ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem control_zero_drive {δ : ℝ} (hδ : δ ≠ 0) :
    amplitude 0 δ = 0 := by
  unfold amplitude
  simp

end GppRabi

end

#print axioms GppRabi.resonance
#print axioms GppRabi.equal_detuning
#print axioms GppRabi.frequency_sq
#print axioms GppRabi.control_zero_drive
