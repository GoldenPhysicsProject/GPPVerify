/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PrimePowersTerm
import Mathlib.Tactic

/-!
# Summability over prime powers

Prime power weight `log p / √(p ^ k)` is geometric in `k`
with ratio `1 / √p` (`prime_pow_weight_eq`), hence summable
over all powers (`prime_pow_weight_summable`), and bounded
samples `|g (k * log p) + g (-(k * log p))| ≤ B` give
summable prime power terms (`prime_pow_term_summable`).
Heuristic reading: one prime repeated forever still finite
total weight, half-density decay beats repetition;
summability over distinct primes and positivity remain
named obligations.  Heuristic reading: shifted control
fails prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppPrimePowersSummable

/-- Prime power weight geometric form. -/
theorem prime_pow_weight_eq {p : ℕ} (_hp : p.Prime) (k : ℕ) :
    Real.log p / Real.sqrt ((p ^ k : ℕ) : ℝ) =
      Real.log p * (1 / Real.sqrt p) ^ k := by
  have hsp : ∀ k : ℕ, Real.sqrt ((p : ℝ) ^ k) =
      (Real.sqrt p) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [Nat.cast_pow, hsp k, div_eq_mul_inv, one_div, inv_pow]

/-- Prime power weights summable. -/
theorem prime_pow_weight_summable {p : ℕ} (hp : p.Prime) :
    Summable fun k : ℕ =>
      Real.log p / Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  have hsqrt : (1 : ℝ) < Real.sqrt p := by
    rw [Real.lt_sqrt (by norm_num)]
    exact_mod_cast hp.one_lt
  have hr0 : (0 : ℝ) ≤ 1 / Real.sqrt p := by positivity
  have hr1 : 1 / Real.sqrt p < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr
      (show (0 : ℝ) < p by exact_mod_cast hp.pos))).mpr hsqrt
  have h := (summable_geometric_of_lt_one hr0 hr1).mul_left
    (Real.log p)
  exact h.congr fun k => (prime_pow_weight_eq hp k).symm

/-- Bounded samples give summable prime power terms. -/
theorem prime_pow_term_summable {p : ℕ} (hp : p.Prime)
    (g : ℝ → ℝ) {B : ℝ}
    (hB : ∀ k : ℕ,
      |g (k * Real.log p) + g (-(k * Real.log p))| ≤ B) :
    Summable fun k : ℕ =>
      (Real.log p / Real.sqrt ((p ^ k : ℕ) : ℝ)) *
        (g (k * Real.log p) + g (-(k * Real.log p))) := by
  refine Summable.of_norm_bounded
    ((prime_pow_weight_summable hp).mul_right B) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hw : |Real.log p / Real.sqrt ((p ^ k : ℕ) : ℝ)| =
      Real.log p / Real.sqrt ((p ^ k : ℕ) : ℝ) :=
    abs_of_nonneg (by positivity)
  rw [hw]
  exact mul_le_mul_of_nonneg_left (hB k) (by positivity)

end GppPrimePowersSummable

end

#print axioms GppPrimePowersSummable.prime_pow_weight_eq
#print axioms GppPrimePowersSummable.prime_pow_weight_summable
#print axioms GppPrimePowersSummable.prime_pow_term_summable
