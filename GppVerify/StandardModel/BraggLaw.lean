/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Bragg law, finite order values

Dynamics joint (Daniel, 2026-12-28). Sine form stated; first and
second order, cutoff and zero-order control exact. Diffraction
prose only.
-/

noncomputable section

namespace GppBragg

def sinTheta (n lam d : ℝ) : ℝ := n * lam / (2 * d)

theorem first_order (lam d : ℝ) :
    sinTheta 1 lam d = lam / (2 * d) := by
  unfold sinTheta
  ring_nf

theorem second_order {lam d : ℝ} (hd : d ≠ 0) :
    sinTheta 2 lam d = lam / d := by
  unfold sinTheta
  field_simp
  ring

theorem cutoff {lam d : ℝ} (hd : 0 < d) (h : 2 * d < lam) :
    1 < sinTheta 1 lam d := by
  unfold sinTheta
  rw [one_lt_div (by positivity : (0:ℝ) < 2 * d)]
  simpa using h

theorem control_zero (lam d : ℝ) : sinTheta 0 lam d = 0 := by
  unfold sinTheta
  simp

end GppBragg

end

#print axioms GppBragg.first_order
#print axioms GppBragg.second_order
#print axioms GppBragg.cutoff
#print axioms GppBragg.control_zero
