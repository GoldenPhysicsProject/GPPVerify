/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.DistinctPrimesSummable
import Mathlib.Tactic

/-!
# Bare prime weight is not summable

Bare prime weight `log p / √p` over distinct primes is
not summable (`bare_weight_not_summable`): `log 2 ≤ log p`
gives `p ^ (-1 / 2) ≤ (1 / log 2) * (log p / √p)`
(`rpow_half_le_bare`), and prime rpow summability fails
at exponent `-1 / 2`.  Constant shadow samples therefore
give nonsummable prime terms
(`bare_term_not_summable`).  Heuristic reading: compact
support or sample decay is load-bearing, extra decay in
distinct-primes summability cannot be removed; positivity
remains named obligation.  Heuristic reading: shifted
control fails prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppBareWeightSummability

/-- Half-density rpow below scaled bare weight. -/
theorem rpow_half_le_bare (p : Nat.Primes) :
    (p : ℝ) ^ (-(1 / 2) : ℝ) ≤
      (1 / Real.log 2) * (Real.log p / Real.sqrt p) := by
  have hp : (0 : ℝ) < p := by
    exact_mod_cast p.prop.pos
  have hlog2 : (0 : ℝ) < Real.log 2 :=
    Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num)
      (by exact_mod_cast p.prop.two_le)
  have hsqrt : Real.sqrt p = (p : ℝ) ^ (1 / 2 : ℝ) :=
    Real.sqrt_eq_rpow (p : ℝ)
  rw [hsqrt, Real.rpow_neg hp.le]
  rw [← one_div, div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log p := by
    rw [one_div, inv_mul_eq_div, ← div_self hlog2.ne']
    exact (div_le_div_right hlog2).mpr hlog
  calc (1 : ℝ) ≤ (1 / Real.log 2) * Real.log p := h1
    _ = (1 / Real.log 2) *
        (Real.log p / (p : ℝ) ^ (1 / 2 : ℝ)) *
        (p : ℝ) ^ (1 / 2 : ℝ) := by
      field_simp

/-- Bare prime weight not summable over distinct primes. -/
theorem bare_weight_not_summable :
    ¬ Summable fun p : Nat.Primes =>
      Real.log p / Real.sqrt p := by
  intro h
  have hhalf : Summable fun p : Nat.Primes =>
      (p : ℝ) ^ (-(1 / 2) : ℝ) := by
    refine Summable.of_norm_bounded
      (h.mul_left (1 / Real.log 2)) fun p => ?_
    rw [Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact rpow_half_le_bare p
  have hlt := (Nat.Primes.summable_rpow (r := -(1 / 2))).mp hhalf
  norm_num at hlt

/-- Constant samples give nonsummable bare prime terms. -/
theorem bare_term_not_summable :
    ¬ Summable fun p : Nat.Primes =>
      (Real.log p / Real.sqrt p) * (1 + 1) := by
  intro h
  apply bare_weight_not_summable
  have h2 := h.mul_left (1 / 2 : ℝ)
  refine h2.congr fun p => ?_
  field_simp
  ring

end GppBareWeightSummability

end

#print axioms GppBareWeightSummability.rpow_half_le_bare
#print axioms GppBareWeightSummability.bare_weight_not_summable
#print axioms GppBareWeightSummability.bare_term_not_summable
