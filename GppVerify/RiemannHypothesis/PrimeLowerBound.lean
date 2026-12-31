/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.TailFalsifier
import Mathlib.Tactic

/-!
# Prime lower bound: exact lag-`2` term at prime indices

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. For the log-corrected profile, the lag-`2` tail term at
an index `p` with `Ω p = 1` and `Ω (2p) = 2` is exactly

`log (p+2) * log (2p+2) * r^3 / (√(p+2) * √(2p+2))`

(`logProfile_tail_term_prime`), heuristic reading with `Ω` as total
prime factor count and `p` prime. The harmonic lower bound
`c / (j+2)` along the prime subsequence then needs a prime size input
relating the `j`-th prime to `j`; that input is the named obligation,
not asserted here. With it, the subsequence falsifier kills the tail
for every fixed `r`, and the sup-norm contraction route needs a
different norm. The shifted control fails prime-lag matching earlier.
-/

noncomputable section

namespace GppPrimeLowerBound

open GppLogProfile GppArithmeticProfile

/-- Exact lag-`2` tail term at indices with factor counts `1` and `2`. -/
theorem logProfile_tail_term_prime {Ω : ℕ → ℕ} {r : ℝ} {p : ℕ}
    (hp : Ω p = 1) (h2p : Ω (2 * p) = 2) :
    logProfileWeights Ω r p * logProfileWeights Ω r (2 * p)
      = Real.log (p + 2) * Real.log (2 * p + 2) * r ^ 3
        / (Real.sqrt (p + 2) * Real.sqrt (2 * p + 2)) := by
  unfold logProfileWeights profileWeights
  rw [hp, h2p]
  push_cast
  field_simp

/-- Positivity of the prime tail term. -/
theorem logProfile_tail_term_pos {Ω : ℕ → ℕ} {r : ℝ} (hr : 0 < r) (p : ℕ) :
    0 < logProfileWeights Ω r p * logProfileWeights Ω r (2 * p) :=
  mul_pos (logProfileWeights_pos hr p) (logProfileWeights_pos hr (2 * p))

end GppPrimeLowerBound

end

#print axioms GppPrimeLowerBound.logProfile_tail_term_prime
