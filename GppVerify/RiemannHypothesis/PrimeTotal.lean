/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.TotalEnergy
import Mathlib.Tactic

/-!
# Prime energy lower bound kills total bound

Coefficients whose squared prime values carry a reciprocal-prime
lower bound `c / p ≤ (a p)^2` admit no uniform total-energy bound
(`no_total_bound_of_prime_lower`), by divergence of the reciprocal
primes.  Heuristic reading: prime coefficients `log p / sqrt p`
have squared size `(log p)^2 / p`, above `c / p` for large `p`, so
the energy route needs cancellation against the archimedean
diagonal, not a small total bound for the prime coefficients
alone; verifying the lower bound at the actual coefficients is
the named obligation.  The shifted control fails prime-lag
matching earlier, at the prime step.
-/

noncomputable section

namespace GppPrimeTotal

open GppL2Norm

/-- Prime lower bound kills total bound. -/
theorem no_total_bound_of_prime_lower (a : ℕ → ℝ) {c : ℝ}
    (hc : 0 < c)
    (hlower : ∀ p : ℕ, p.Prime → c / p ≤ (a p) ^ 2) :
    ¬ ∃ E : ℝ, ∀ M, finiteEnergy a M ≤ E := by
  rintro ⟨E, hE⟩
  have hsumm : Summable (fun k => (a (k + 2)) ^ 2) := by
    apply summable_of_sum_range_le (fun k => sq_nonneg _) (c := E)
    intro N
    exact hE N
  have hshift : Summable (fun n => if 2 ≤ n then (a n) ^ 2 else 0) := by
    have hfun : (fun n => if 2 ≤ n then (a n) ^ 2 else 0) =
        fun n => (fun k => (a (k + 2)) ^ 2) (n - 2) := by
      funext n
      by_cases hn : 2 ≤ n
      · simp only [hn, if_true]
        congr 2
        omega
      · simp only [hn, if_false]
        interval_cases n <;> simp
    rw [hfun]
    exact (summable_nat_add_iff (f := fun n => if 2 ≤ n then (a n) ^ 2 else 0) 2).mp hsumm
  have hprime : Summable
      (Set.indicator {p : ℕ | p.Prime} (fun p => c / p)) := by
    apply Summable.of_nonneg_of_le _ _ hshift
    · intro n
      by_cases hn : n.Prime
      · rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn)]
        positivity
      · rw [Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn)]
    · intro n
      by_cases hn : n.Prime
      · rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn)]
        simp only [hn.two_le, if_true]
        exact hlower n hn
      · rw [Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn)]
        split
        · exact sq_nonneg _
        · exact le_refl 0
  have hscale : Summable
      (Set.indicator {p : ℕ | p.Prime} (fun p => (1 : ℝ) / p)) := by
    have hfun : Set.indicator {p : ℕ | p.Prime} (fun p => (1 : ℝ) / p) =
        fun p => c⁻¹ * Set.indicator {p : ℕ | p.Prime}
          (fun p => c / p) p := by
      funext p
      by_cases hp : p.Prime
      · rw [Set.indicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp),
          Set.indicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp)]
        field_simp
      · rw [Set.indicator_of_notMem (show p ∉ {p : ℕ | p.Prime} from hp),
          Set.indicator_of_notMem (show p ∉ {p : ℕ | p.Prime} from hp)]
        simp
    rw [hfun]
    exact hprime.mul_left _
  exact not_summable_one_div_on_primes hscale

end GppPrimeTotal

end

#print axioms GppPrimeTotal.no_total_bound_of_prime_lower
