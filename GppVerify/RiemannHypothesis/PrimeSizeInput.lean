/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PrimeLowerBound
import Mathlib.Tactic

/-!
# Prime-size input: reciprocal-prime divergence kills the tail

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. The prime-size input needed for the log profile is not a
bound on the `j`-th prime: reciprocal-prime divergence
`Σ_p 1/p = ∞` (Mathlib `not_summable_one_div_on_primes`) suffices.
This module proves the mechanism exact: if lag-`2` tail terms at
prime indices satisfy `c / p ≤ w p * w (2p)` for every prime `p` with
`c > 0`, the tail diverges (`not_summable_tail_of_prime_lower`), by
comparison with the prime indicator series. Verifying the lower bound
for the log profile from its exact prime term, with `Ω` read as total
prime factor count, is the named obligation; it is not asserted. The
shifted control fails prime-lag matching earlier.
-/

noncomputable section

namespace GppPrimeSizeInput

/-- Reciprocal-prime lower bound at prime indices kills the tail. -/
theorem not_summable_tail_of_prime_lower {w : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hw : ∀ n : ℕ, 0 ≤ w n)
    (hlower : ∀ p : ℕ, p.Prime → c / p ≤ w p * w (2 * p)) :
    ¬ Summable (fun k : ℕ => w (k + 2) * w (2 * (k + 2))) := by
  intro hsumm
  have hshift : Summable (fun n : ℕ =>
      if 2 ≤ n then w n * w (2 * n) else 0) := by
    apply (summable_nat_add_iff 2).mp
    have hcast : (fun k : ℕ => if 2 ≤ k + 2 then w (k + 2) * w (2 * (k + 2)) else 0)
        = fun k : ℕ => w (k + 2) * w (2 * (k + 2)) := by
      funext k
      simp
    rw [hcast]
    exact hsumm
  have hcomp : Summable (Set.indicator {p : ℕ | p.Prime}
      (fun p : ℕ => c / p)) := by
    apply Summable.of_nonneg_of_le _ _ hshift
    · intro n
      by_cases hn : n.Prime
      · rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn)]
        positivity
      · rw [Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn)]
    · intro n
      by_cases hn : n.Prime
      · have h2 : 2 ≤ n := hn.two_le
        rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn)]
        simp only [h2, if_true]
        exact hlower n hn
      · rw [Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn)]
        by_cases h2 : 2 ≤ n
        · simp [h2]
          exact mul_nonneg (hw n) (hw (2 * n))
        · simp [h2]
  have hscaled : Summable (Set.indicator {p : ℕ | p.Prime}
      (fun p : ℕ => (1 : ℝ) / p)) := by
    have h := hcomp.mul_left c⁻¹
    have hfun : (fun p : ℕ => c⁻¹ * Set.indicator {p : ℕ | p.Prime}
        (fun p : ℕ => c / p) p)
        = Set.indicator {p : ℕ | p.Prime} (fun p : ℕ => (1 : ℝ) / p) := by
      funext p
      by_cases hp : p.Prime
      · rw [Set.indicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp), Set.indicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp)]
        field_simp
      · rw [Set.indicator_of_notMem (show p ∉ {p : ℕ | p.Prime} from hp), Set.indicator_of_notMem (show p ∉ {p : ℕ | p.Prime} from hp), mul_zero]
    rw [hfun] at h
    exact h
  exact not_summable_one_div_on_primes hscaled

end GppPrimeSizeInput

end

#print axioms GppPrimeSizeInput.not_summable_tail_of_prime_lower
