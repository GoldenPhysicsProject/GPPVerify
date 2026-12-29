/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Type-I seesaw eigenvalues, finite exact algebra

Dynamics joint (Daniel, 2026-12-28). Mass matrix `[[0, mD], [mD, M]]`
eigenvalues `(M ± √(M² + 4 mD²)) / 2`, sum `M`, product `-mD²`, light
eigenvalue suppressed by `mD² / M`. Majorana nature is open; only a
gauge-singlet neutral fermion can carry the bare term. Values input.
-/

noncomputable section

namespace GppSeesaw

/-- Light eigenvalue. -/
def light (mD M : ℝ) : ℝ := (M - Real.sqrt (M ^ 2 + 4 * mD ^ 2)) / 2

/-- Heavy eigenvalue. -/
def heavy (mD M : ℝ) : ℝ := (M + Real.sqrt (M ^ 2 + 4 * mD ^ 2)) / 2

theorem sum_eigen (mD M : ℝ) : light mD M + heavy mD M = M := by
  unfold light heavy
  ring

theorem product_eigen (mD M : ℝ) : light mD M * heavy mD M = -mD ^ 2 := by
  unfold light heavy
  have hsq : Real.sqrt (M ^ 2 + 4 * mD ^ 2) ^ 2 = M ^ 2 + 4 * mD ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith [hsq]

/-- Light eigenvalue is nonpositive, heavy nonnegative. -/
theorem signs (mD M : ℝ) (hM : 0 ≤ M) :
    light mD M ≤ 0 ∧ 0 ≤ heavy mD M := by
  unfold light heavy
  have hle : M ≤ Real.sqrt (M ^ 2 + 4 * mD ^ 2) := by
    rw [Real.le_sqrt hM (by positivity)]
    nlinarith [sq_nonneg mD]
  constructor <;> linarith [Real.sqrt_nonneg (M ^ 2 + 4 * mD ^ 2)]

/-- **Suppression bound:** `|light| ≤ mD² / M` for `M > 0`. -/
theorem light_bound {mD M : ℝ} (hM : 0 < M) :
    |light mD M| ≤ mD ^ 2 / M := by
  have hsign := (signs mD M hM.le).1
  rw [abs_of_nonpos hsign]
  unfold light
  have hsq : Real.sqrt (M ^ 2 + 4 * mD ^ 2) ^ 2 = M ^ 2 + 4 * mD ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hge : M ≤ Real.sqrt (M ^ 2 + 4 * mD ^ 2) := by
    rw [Real.le_sqrt hM.le (by positivity)]
    nlinarith [sq_nonneg mD]
  rw [le_div_iff₀ hM]
  nlinarith [hsq, hge, Real.sqrt_nonneg (M ^ 2 + 4 * mD ^ 2),
    sq_nonneg (Real.sqrt (M ^ 2 + 4 * mD ^ 2) - M), hM]

/-- **Control:** `M = 0` gives eigenvalues `∓|mD|`, no suppression. -/
theorem control_zero_M (mD : ℝ) :
    light mD 0 = -|mD| ∧ heavy mD 0 = |mD| := by
  unfold light heavy
  have h : Real.sqrt (0 ^ 2 + 4 * mD ^ 2) = 2 * |mD| := by
    rw [show (0:ℝ) ^ 2 + 4 * mD ^ 2 = (2 * |mD|) ^ 2 by
      rw [mul_pow, sq_abs]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h]
  constructor <;> ring

end GppSeesaw

end

#print axioms GppSeesaw.sum_eigen
#print axioms GppSeesaw.product_eigen
#print axioms GppSeesaw.signs
#print axioms GppSeesaw.light_bound
#print axioms GppSeesaw.control_zero_M
