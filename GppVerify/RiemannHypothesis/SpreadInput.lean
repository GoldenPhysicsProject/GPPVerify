/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.NormalizedFalsifier
import Mathlib.Tactic

/-!
# Spread input quantitative shell mass

Lipschitz density with value at least `m` at a point is at
least `m / 2` on shell radius `m / (2K)` around point
(`lipschitz_density_half_on_shell`), giving quantitative shell
mass.  Heuristic reading: compact support gives frequency
density Lipschitz control, so spread input turns pointwise
packet mass into shell mass with explicit constants; verifying
Lipschitz constant and pointwise lower bound for actual
normalized packets is named obligation.  Heuristic reading:
shifted control fails prime-lag matching earlier, at prime
step.
-/

noncomputable section

namespace GppSpreadInput

/-- Lipschitz density stays half value on explicit shell. -/
theorem lipschitz_density_half_on_shell
    (d : ℝ → ℝ) {K m t0 : ℝ} (hK : 0 < K) (hm : 0 < m)
    (hlip : ∀ x y : ℝ, |d x - d y| ≤ K * |x - y|)
    (hval : m ≤ d t0) :
    ∀ t ∈ Set.Icc (t0 - m / (2 * K)) (t0 + m / (2 * K)),
      m / 2 ≤ d t := by
  intro t ht
  have hdist : |t - t0| ≤ m / (2 * K) := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have h := hlip t t0
  have hle : K * |t - t0| ≤ m / 2 := by
    have h2 := mul_le_mul_of_nonneg_left hdist (le_of_lt hK)
    have hval2 : K * (m / (2 * K)) = m / 2 := by
      field_simp
    rw [hval2] at h2
    exact h2
  have habs : d t0 - d t ≤ m / 2 := by
    have h3 : d t0 - d t ≤ |d t - d t0| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith [h, hle, h3]
  linarith

end GppSpreadInput

end

#print axioms GppSpreadInput.lipschitz_density_half_on_shell
