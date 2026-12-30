/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PrimeSizeInput
import Mathlib.Tactic

/-!
# Log lower bound: profile tail diverges at prime indices

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. For the log-corrected profile with `0 < r`, at indices
`p ≥ 2` with `Ω p = 1` and `Ω (2p) = 2`, the exact prime tail term is
at least `(r^3 / 3) / p` (`logProfile_prime_lower`): both log factors
exceed `1` and the square-root denominator is at most `3p`. Hence,
when those factor-count values hold at every prime, heuristic reading
with `Ω` as total prime factor count, reciprocal-prime divergence
kills the lag-`2` tail for every fixed `r`
(`logProfile_tail_not_summable`). The sup-norm contraction route with
this profile is therefore impossible; a different norm is required.
The shifted control fails prime-lag matching earlier.
-/

noncomputable section

namespace GppLogLowerBound

open GppLogProfile GppPrimeLowerBound GppPrimeSizeInput

/-- Prime tail term of the log profile is at least `(r^3/3)/p`. -/
theorem logProfile_prime_lower {Ω : ℕ → ℕ} {r : ℝ} {p : ℕ}
    (hr : 0 < r) (hp2 : 2 ≤ p) (hp : Ω p = 1) (h2p : Ω (2 * p) = 2) :
    (r ^ 3 / 3) / p
      ≤ logProfileWeights Ω r p * logProfileWeights Ω r (2 * p) := by
  rw [logProfile_tail_term_prime hp h2p]
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hlog1 : (1 : ℝ) ≤ Real.log (p + 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have hexp : Real.exp 1 ≤ 4 := by
      have h := Real.exp_one_lt_d9
      norm_num at h ⊢
      linarith
    linarith
  have hlog2 : (1 : ℝ) ≤ Real.log (2 * p + 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have hexp : Real.exp 1 ≤ 4 := by
      have h := Real.exp_one_lt_d9
      norm_num at h ⊢
      linarith
    push_cast
    linarith
  have hsqrt1 : Real.sqrt (p + 2) ≤ Real.sqrt (2 * p) := by
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have hsqrt2 : Real.sqrt (2 * p + 2) ≤ Real.sqrt (3 * p) := by
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have hden : Real.sqrt (p + 2) * Real.sqrt (2 * p + 2) ≤ 3 * p := by
    calc Real.sqrt (p + 2) * Real.sqrt (2 * p + 2)
        ≤ Real.sqrt (2 * p) * Real.sqrt (3 * p) :=
          mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt 6 * p := by
          rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 * p)]
          have h6 : (2 * (p : ℝ)) * (3 * p) = 6 * (p : ℝ) ^ 2 := by ring
          rw [h6, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 6),
            Real.sqrt_sq (by positivity : (0:ℝ) ≤ p)]
      _ ≤ 3 * p := by
          have hsqrt6 : Real.sqrt 6 ≤ 3 := by
            rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 3)]
            norm_num
          nlinarith [hsqrt6, hpR]
  have hnum : r ^ 3 ≤ Real.log (p + 2) * Real.log (2 * p + 2) * r ^ 3 := by
    have hr3 : 0 ≤ r ^ 3 := by positivity
    nlinarith [hlog1, hlog2, hr3,
      mul_nonneg (by linarith : (0:ℝ) ≤ Real.log (p + 2) - 1) hr3]
  have hdenpos : 0 < Real.sqrt (p + 2) * Real.sqrt (2 * p + 2) := by
    positivity
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < p) hdenpos]
  nlinarith [hnum, hden, hr, hpR, pow_pos hr 3]

/-- Log profile tail diverges when factor counts hold at primes. -/
theorem logProfile_tail_not_summable {Ω : ℕ → ℕ} {r : ℝ}
    (hr : 0 < r)
    (hΩ : ∀ p : ℕ, p.Prime → Ω p = 1 ∧ Ω (2 * p) = 2) :
    ¬ Summable (fun k : ℕ =>
      logProfileWeights Ω r (k + 2)
        * logProfileWeights Ω r (2 * (k + 2))) := by
  apply not_summable_tail_of_prime_lower (c := r ^ 3 / 3)
  · positivity
  · intro n
    exact (logProfileWeights_pos hr n).le
  · intro p hp
    exact logProfile_prime_lower hr hp.two_le (hΩ p hp).1 (hΩ p hp).2

end GppLogLowerBound

end

#print axioms GppLogLowerBound.logProfile_prime_lower
#print axioms GppLogLowerBound.logProfile_tail_not_summable
