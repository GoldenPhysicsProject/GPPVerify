/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.DecayingWeights
import Mathlib.Tactic

/-!
# Arithmetic profile weights: large at primes, damped at composites

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. The weight tension: decay for tail summability, prime
growth at primes, harmonic lower bound kills half-density. The
arithmetic profile candidate, with `Ω q` an abstract factor count, intended as total prime factor count
and `0 < r < 1`:

`profileWeights Ω r q = r ^ (Ω q) / √(q + 2)`.

At primes `Ω p = 1`, so the profile is `r / √(p+2)`
(`profileWeights_prime`). At composites with `Ω q ≥ 2` an extra
damping factor `r` appears relative to the prime profile
(`profileWeights_composite_le`). Whether some `r` and some arithmetic
count `Ω` make the common-multiple tail bound contract for the prime
targets is the named obligation; it is not asserted. The cheapest
falsifier is prime-side: prime coefficient size is `log p / √p` while
the profile at primes is `r / √p`, ratio `log p / r` unbounded, so
this profile is too small at primes by a log factor unless the count
or the base carries it. The lag-`2` tail sum is the second falsifier. The shifted control fails prime-lag matching
earlier.
-/

noncomputable section

namespace GppArithmeticProfile

/-- Arithmetic profile weights with factor-count damping. -/
def profileWeights (Ω : ℕ → ℕ) (r : ℝ) (q : ℕ) : ℝ :=
  r ^ (Ω q) / Real.sqrt (q + 2)

theorem profileWeights_pos {Ω : ℕ → ℕ} {r : ℝ} (hr : 0 < r) (q : ℕ) :
    0 < profileWeights Ω r q := by
  unfold profileWeights
  positivity

/-- At primes the profile is the damped half-density value. -/
theorem profileWeights_prime {Ω : ℕ → ℕ} {r : ℝ} {p : ℕ}
    (hp : Ω p = 1) :
    profileWeights Ω r p = r / Real.sqrt (p + 2) := by
  unfold profileWeights
  rw [hp, pow_one]

/-- Composites carry at least one extra damping factor. -/
theorem profileWeights_composite_le {Ω : ℕ → ℕ} {r : ℝ} {q : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hq : 2 ≤ Ω q) :
    profileWeights Ω r q ≤ r ^ 2 / Real.sqrt (q + 2) := by
  unfold profileWeights
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact pow_le_pow_of_le_one hr0.le hr1.le hq

end GppArithmeticProfile

end

#print axioms GppArithmeticProfile.profileWeights_prime
#print axioms GppArithmeticProfile.profileWeights_composite_le
