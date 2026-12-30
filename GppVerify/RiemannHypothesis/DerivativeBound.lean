/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ActualLipschitz
import Mathlib.Tactic

/-!
# Derivative bound product form

Squared density derivative bounded by twice amplitude times
derivative amplitude (`sq_density_deriv_bound`), from product
rule form stated as hypothesis identity.  Heuristic reading:
actual packet density is squared frequency amplitude, amplitude
and derivative amplitude controlled by compact-support moments,
so product bound is verifiable derivative input; computing
moment bounds for actual packets is named obligation.
Heuristic reading: shifted control fails prime-lag matching
earlier, at prime step.
-/

noncomputable section

namespace GppDerivativeBound

/-- Squared density derivative product bound. -/
theorem sq_density_deriv_bound
    {u v K : ℝ} (hderiv : deriv (fun _ => u ^ 2) 0 = 2 * u * v)
    (hu : |u| ≤ K) (hv : |v| ≤ K) :
    |deriv (fun _ => u ^ 2) 0| ≤ 2 * K ^ 2 := by
  rw [hderiv, abs_mul, abs_mul]
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  rw [h2]
  have hK : 0 ≤ K := le_trans (abs_nonneg u) hu
  calc 2 * |u| * |v| ≤ 2 * K * K := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hu hv (abs_nonneg v) hK
    _ = 2 * K ^ 2 := by ring

/-- Product derivative bound from amplitude bounds. -/
theorem product_deriv_bound
    {u v K : ℝ} (hu : |u| ≤ K) (hv : |v| ≤ K) :
    |2 * u * v| ≤ 2 * K ^ 2 := by
  rw [abs_mul, abs_mul]
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  rw [h2]
  have hK : 0 ≤ K := le_trans (abs_nonneg u) hu
  calc 2 * |u| * |v| ≤ 2 * K * K := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hu hv (abs_nonneg v) hK
    _ = 2 * K ^ 2 := by ring

end GppDerivativeBound

end

#print axioms GppDerivativeBound.sq_density_deriv_bound
#print axioms GppDerivativeBound.product_deriv_bound
