/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ArchCancellation
import Mathlib.Tactic

/-!
# Diagonal growth forced by bounded difference

If prime energy grows at least logarithmically and the
prime-minus-diagonal difference stays bounded, the diagonal
grows at least logarithmically too
(`diagonal_log_lower_of_bounded_diff`).  Heuristic reading: prime
energy carries logarithmic growth from reciprocal primes, so a
bounded cancellation difference forces the archimedean diagonal
to carry the same growth; computing that growth from the
archimedean term itself, rather than forcing it from the prime
side, is the named obligation.  The shifted control fails
prime-lag matching earlier, at the prime step.
-/

noncomputable section

namespace GppDiagonalGrowth

open GppArchCancellation

/-- Bounded difference plus log prime growth forces log diagonal. -/
theorem diagonal_log_lower_of_bounded_diff
    (arch prime : ℕ → ℝ) {c bound : ℝ} {N : ℕ}
    (hprime : c * Real.log N ≤ prime N)
    (hdiff : prime N - arch N ≤ bound) :
    c * Real.log N - bound ≤ arch N := by
  have h := arch_ge_prime_sub_of_bounded (arch N) (prime N) bound hdiff
  linarith

/-- Log growth is unbounded along exponential windows. -/
theorem log_exp_unbounded (c : ℝ) (hc : 0 < c) (M : ℝ) :
    ∃ N : ℕ, M < c * Real.log N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (M / c))
  refine ⟨N, ?_⟩
  have hpos : 0 < Real.exp (M / c) := Real.exp_pos _
  have hlog : M / c < Real.log N := by
    rw [← Real.log_exp (M / c)]
    exact Real.log_lt_log hpos hN
  have := (div_lt_iff₀ hc).mp hlog
  linarith [this]

end GppDiagonalGrowth

end

#print axioms GppDiagonalGrowth.diagonal_log_lower_of_bounded_diff
#print axioms GppDiagonalGrowth.log_exp_unbounded
