/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Base-change parameters, finite algebra

Langlands joint (Daniel, 2026-12-28). Quadratic base change stated
at parameter level: split prime unchanged, inert prime Frobenius
squared. Trace/determinant/temperedness exact; shifted inert
exponent doubles. Automorphic base change prose only.
-/

noncomputable section

namespace GppBaseChange

theorem inert_trace (α β : ℂ) :
    α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * α * β := by ring

theorem inert_det (α β : ℂ) :
    α ^ 2 * β ^ 2 = (α * β) ^ 2 := by ring

theorem tempered_forward {α β : ℂ}
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    ‖α ^ 2‖ = 1 ∧ ‖β ^ 2‖ = 1 := by
  constructor <;> simp [norm_pow, hα, hβ]

/-- **Shifted control:** inert squaring doubles exponent. -/
theorem shifted_inert {p θ : ℝ} (hp : 0 < p) :
    ‖((p ^ θ : ℝ) : ℂ) ^ 2‖ = p ^ (2 * θ) := by
  rw [norm_pow]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp θ),
    ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  ring_nf

end GppBaseChange

end

#print axioms GppBaseChange.inert_trace
#print axioms GppBaseChange.inert_det
#print axioms GppBaseChange.tempered_forward
#print axioms GppBaseChange.shifted_inert
