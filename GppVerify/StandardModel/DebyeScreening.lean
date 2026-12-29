/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Debye screening, finite exact form

Dynamics joint (Daniel, 2026-12-28). Potential form
`φ(r) = Q exp(-m_D r) / r` stated; screening ratio exact, control
`m_D = 0` unscreened, factor bounded by `1`. Plasma derivation
prose only.
-/

noncomputable section

namespace GppDebye

def potential (Q m r : ℝ) : ℝ := Q * Real.exp (-m * r) / r

theorem ratio {Q m r : ℝ} (hQ : Q ≠ 0) (hr : r ≠ 0) :
    potential Q m r / (Q / r) = Real.exp (-m * r) := by
  unfold potential
  field_simp

theorem at_screening_length {m : ℝ} (hm : m ≠ 0) :
    Real.exp (-m * (1 / m)) = Real.exp (-1) := by
  rw [show -m * (1 / m) = -1 by field_simp]

theorem control (r : ℝ) : Real.exp (-(0 : ℝ) * r) = 1 := by simp

theorem factor_le_one {m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) :
    Real.exp (-m * r) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have : 0 ≤ m * r := mul_nonneg hm hr
  linarith

end GppDebye

end

#print axioms GppDebye.ratio
#print axioms GppDebye.at_screening_length
#print axioms GppDebye.control
#print axioms GppDebye.factor_le_one
