/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Aharonov-Bohm phase, finite exact form

Dynamics joint (Daniel, 2026-12-28). Phase form `φ = eΦ/ħ` with
`h = 2πħ` stated: full flux quantum, half flux, sign, zero control.
Derivation prose only.
-/

noncomputable section

namespace GppAharonovBohm

def phase (e Φ hbar : ℝ) : ℝ := e * Φ / hbar

theorem full_flux {e hbar : ℝ} (he : e ≠ 0) (hh : hbar ≠ 0) :
    phase e (2 * Real.pi * hbar / e) hbar = 2 * Real.pi := by
  unfold phase
  field_simp
  ring

theorem half_flux {e hbar : ℝ} (he : e ≠ 0) (hh : hbar ≠ 0) :
    phase e (Real.pi * hbar / e) hbar = Real.pi := by
  unfold phase
  field_simp
  ring

theorem sign_flip (e Φ hbar : ℝ) :
    phase e (-Φ) hbar = -phase e Φ hbar := by
  unfold phase
  ring

theorem control_zero (e hbar : ℝ) : phase e 0 hbar = 0 := by
  unfold phase
  simp

end GppAharonovBohm

end

#print axioms GppAharonovBohm.full_flux
#print axioms GppAharonovBohm.half_flux
#print axioms GppAharonovBohm.sign_flip
#print axioms GppAharonovBohm.control_zero
