/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.BareWeightSummability
import Mathlib.Tactic

/-!
# Compact support samples

Samples vanishing outside `[-R, R]` vanish at prime lags
beyond `exp R` (`sample_eq_zero_of_large`), so bare prime
terms have finite support and are summable
(`compact_support_prime_term_summable`).  Heuristic
reading: compact support is exactly decay bare weight
needs; identifying test class support bound and positivity
remain named obligations.  Heuristic reading: shifted
control fails prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppCompactSupportSamples

/-- Samples vanish at large prime lags. -/
theorem sample_eq_zero_of_large (g : ℝ → ℝ) {R : ℝ}
    (hg : ∀ x : ℝ, R < x → g x = 0)
    (hg' : ∀ x : ℝ, x < -R → g x = 0)
    {p : Nat.Primes} (hp : Real.exp R < p) :
    g (Real.log p) + g (-(Real.log p)) = 0 := by
  have hlog : R < Real.log p := by
    rw [Real.lt_log_iff_exp_lt (by
      exact_mod_cast p.prop.pos)]
    exact hp
  rw [hg _ hlog, hg' _ (by linarith), add_zero]

/-- Compactly supported samples give summable bare terms. -/
theorem compact_support_prime_term_summable
    (g : ℝ → ℝ) {R : ℝ}
    (hg : ∀ x : ℝ, R < x → g x = 0)
    (hg' : ∀ x : ℝ, x < -R → g x = 0) :
    Summable fun p : Nat.Primes =>
      (Real.log p / Real.sqrt p) *
        (g (Real.log p) + g (-(Real.log p))) := by
  refine summable_of_ne_finset_zero
    (s := Finset.subtype (fun n => Nat.Prime n)
      (Finset.range (⌈Real.exp R⌉₊ + 1))) fun p hp => ?_
  have hpN : ⌈Real.exp R⌉₊ < p := by
    by_contra h
    push Not at h
    apply hp
    simp only [Finset.mem_subtype, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le h, p.prop⟩
  have hpexp : Real.exp R < p := by
    calc Real.exp R ≤ ⌈Real.exp R⌉₊ := Nat.le_ceil _
      _ < p := by exact_mod_cast hpN
  rw [sample_eq_zero_of_large g hg hg' hpexp, mul_zero]

/-- Compact support bound from absolute value. -/
theorem sample_eq_zero_of_abs (g : ℝ → ℝ) {R : ℝ}
    (hg : ∀ x : ℝ, R < |x| → g x = 0)
    {p : Nat.Primes} (hp : Real.exp R < p) :
    g (Real.log p) + g (-(Real.log p)) = 0 :=
  sample_eq_zero_of_large g
    (fun x hx => hg x (lt_of_lt_of_le hx (le_abs_self x)))
    (fun x hx => hg x (by
      rw [abs_lt] at *
      constructor <;> linarith)) hp

end GppCompactSupportSamples

end

#print axioms GppCompactSupportSamples.sample_eq_zero_of_large
#print axioms GppCompactSupportSamples.compact_support_prime_term_summable
#print axioms GppCompactSupportSamples.sample_eq_zero_of_abs
