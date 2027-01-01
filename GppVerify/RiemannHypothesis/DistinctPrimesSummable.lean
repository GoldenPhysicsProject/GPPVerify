/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PrimePowersSummable
import Mathlib.Tactic

/-!
# Summability over distinct primes

Distinct primes need extra decay beyond bare prime weight:
`log p ≤ 2 * √p` (`log_prime_le_two_sqrt`), so
`log p / p ^ 2 ≤ 2 * p ^ (-3 / 2)`
(`prime_weight_sq_le`), summable over distinct primes by
prime rpow summability (`prime_weight_sq_summable`), and
bounded shadow samples give summable terms at that weight
(`prime_term_sq_summable`).  Heuristic reading: repetition
of one prime decays geometrically, distinct primes do not;
compact support or sample decay must supply extra power.
Bare weight summability and positivity remain named
obligations.  Heuristic reading: shifted control fails
prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppDistinctPrimesSummable

/-- Log prime below twice square root. -/
theorem log_prime_le_two_sqrt (p : Nat.Primes) :
    Real.log p ≤ 2 * Real.sqrt p := by
  have hp : (0 : ℝ) < p := by
    exact_mod_cast p.prop.pos
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  have hlog : Real.log p = 2 * Real.log (Real.sqrt p) := by
    rw [Real.log_sqrt hp.le]
    ring
  rw [hlog]
  linarith

/-- Squared-denominator prime weight bound. -/
theorem prime_weight_sq_le (p : Nat.Primes) :
    Real.log p / (p : ℝ) ^ 2 ≤ 2 * (p : ℝ) ^ (-3 / 2 : ℝ) := by
  have hp : (0 : ℝ) < p := by
    exact_mod_cast p.prop.pos
  have hsqrt : Real.sqrt p = (p : ℝ) ^ (1 / 2 : ℝ) :=
    Real.sqrt_eq_rpow (p : ℝ)
  have hbound := log_prime_le_two_sqrt p
  rw [div_le_iff₀ (by positivity)]
  calc Real.log p ≤ 2 * Real.sqrt p := hbound
    _ = 2 * (p : ℝ) ^ (-3 / 2 : ℝ) * (p : ℝ) ^ 2 := by
      rw [hsqrt, mul_assoc, ← Real.rpow_natCast,
        ← Real.rpow_add hp]
      norm_num

/-- Squared-denominator prime weights summable. -/
theorem prime_weight_sq_summable :
    Summable fun p : Nat.Primes => Real.log p / (p : ℝ) ^ 2 := by
  refine Summable.of_norm_bounded
    (((Nat.Primes.summable_rpow (r := -3 / 2)).mpr (by norm_num)).mul_left 2)
    fun p => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact prime_weight_sq_le p

/-- Bounded samples give summable distinct prime terms. -/
theorem prime_term_sq_summable (g : ℝ → ℝ) {B : ℝ}
    (hB : ∀ p : Nat.Primes,
      |g (Real.log p) + g (-(Real.log p))| ≤ B) :
    Summable fun p : Nat.Primes =>
      (Real.log p / (p : ℝ) ^ 2) *
        (g (Real.log p) + g (-(Real.log p))) := by
  refine Summable.of_norm_bounded
    (prime_weight_sq_summable.mul_right B) fun p => ?_
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ Real.log p / (p : ℝ) ^ 2 by
      positivity)]
  exact mul_le_mul_of_nonneg_left (hB p) (by positivity)

end GppDistinctPrimesSummable

end

#print axioms GppDistinctPrimesSummable.log_prime_le_two_sqrt
#print axioms GppDistinctPrimesSummable.prime_weight_sq_le
#print axioms GppDistinctPrimesSummable.prime_weight_sq_summable
#print axioms GppDistinctPrimesSummable.prime_term_sq_summable
