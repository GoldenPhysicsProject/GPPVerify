/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Acoustic impedance, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Product form stated;
doubling and extraction cases exact. Wave prose only.
-/

noncomputable section

namespace GppAcousticImpedance

def impedance (rho c : ℝ) : ℝ := rho * c

theorem double_rho (rho c : ℝ) : impedance (2 * rho) c = 2 * impedance rho c := by
  unfold impedance
  ring

theorem double_c (rho c : ℝ) : impedance rho (2 * c) = 2 * impedance rho c := by
  unfold impedance
  ring

theorem extract (rho c : ℝ) (h : c ≠ 0) : impedance rho c / c = rho := by
  unfold impedance
  field_simp

end GppAcousticImpedance

end

#print axioms GppAcousticImpedance.double_rho
#print axioms GppAcousticImpedance.double_c
#print axioms GppAcousticImpedance.extract
