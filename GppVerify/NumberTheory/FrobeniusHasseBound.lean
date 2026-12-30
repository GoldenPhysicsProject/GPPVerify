/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Frobenius eigenvalues and the Hasse bound, finite form

Langlands/Galois joint (Daniel, 2026-12-28). Eigenvalues `α, β` with
`|α| = |β| = √p` hypotheses: trace bound `|α + β| ≤ 2√p`, real-trace
point-count bounds, unequal-norm control violating the bound.
Modularity prose only.
-/

noncomputable section

namespace GppHasse

theorem trace_bound {α β : ℂ} {p : ℝ} (_hp : 0 ≤ p)
    (hα : ‖α‖ = Real.sqrt p) (hβ : ‖β‖ = Real.sqrt p) :
    ‖α + β‖ ≤ 2 * Real.sqrt p := by
  calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le α β
    _ = 2 * Real.sqrt p := by rw [hα, hβ]; ring

/-- Real trace `t` with `|t| ≤ 2√p`: point count bounds. -/
theorem point_count_bounds {p t : ℝ} (hp : 0 ≤ p)
    (ht : |t| ≤ 2 * Real.sqrt p) :
    (Real.sqrt p - 1) ^ 2 ≤ p + 1 - t ∧
      p + 1 - t ≤ (Real.sqrt p + 1) ^ 2 := by
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have h1 : -(2 * Real.sqrt p) ≤ t := neg_le_of_abs_le ht
  have h2 : t ≤ 2 * Real.sqrt p := le_of_abs_le ht
  constructor <;> nlinarith [hsq, h1, h2, Real.sqrt_nonneg p]

/-- **Control:** `α = p`, `β = 1`, product `p`, trace `p + 1`
violates `2√p` for `p > 1`. -/
theorem control_violates {p : ℝ} (hp : 1 < p) :
    2 * Real.sqrt p < p + 1 := by
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  nlinarith [hsq, sq_nonneg (Real.sqrt p - 1), Real.sqrt_nonneg p,
    Real.sqrt_pos.mpr (show (0:ℝ) < p by linarith)]

end GppHasse

end

#print axioms GppHasse.trace_bound
#print axioms GppHasse.point_count_bounds
#print axioms GppHasse.control_violates
