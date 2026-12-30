/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ArithmeticProfile
import Mathlib.Tactic

/-!
# Log-corrected profile weights

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. The arithmetic profile was too small at primes by a log
factor. The log-corrected candidate, with `Ω` an abstract factor
count; readings with `Ω` as total prime factor count are heuristic
scope, the proved statements use only the stated values of `Ω` and `0 < r < 1`:

`logProfileWeights Ω r q = log (q + 2) * r ^ (Ω q) / √(q + 2)`.

At primes the profile is `r * log (p+2) / √(p+2)`
(`logProfileWeights_prime`), of the same shape as prime coefficient size
`log p / √p` up to the constant `r`, heuristic reading. Composites carry extra damping
(`logProfileWeights_composite_le`). The remaining falsifier is the
lag-`2` tail: terms carry `log² k / k` times factor-count damping,
and whether damping beats the log-squared harmonic profile for some
`r` is the named obligation; it is not asserted. If no `r` works,
the sup-norm contraction route needs a different norm. The shifted
control fails prime-lag matching earlier.
-/

noncomputable section

namespace GppLogProfile

open GppArithmeticProfile

/-- Log-corrected arithmetic profile weights. -/
def logProfileWeights (Ω : ℕ → ℕ) (r : ℝ) (q : ℕ) : ℝ :=
  Real.log (q + 2) * profileWeights Ω r q

theorem logProfileWeights_pos {Ω : ℕ → ℕ} {r : ℝ} (hr : 0 < r) (q : ℕ) :
    0 < logProfileWeights Ω r q := by
  unfold logProfileWeights
  apply mul_pos _ (profileWeights_pos hr q)
  apply Real.log_pos
  have : (1 : ℝ) < q + 2 := by
    have hq : (0 : ℝ) ≤ q := by positivity
    linarith
  exact this

/-- At indices with `Ω p = 1` the profile has log shape. -/
theorem logProfileWeights_prime {Ω : ℕ → ℕ} {r : ℝ} {p : ℕ}
    (hp : Ω p = 1) :
    logProfileWeights Ω r p
      = Real.log (p + 2) * (r / Real.sqrt (p + 2)) := by
  unfold logProfileWeights
  rw [profileWeights_prime hp]

/-- Composites carry at least one extra damping factor. -/
theorem logProfileWeights_composite_le {Ω : ℕ → ℕ} {r : ℝ} {q : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hq : 2 ≤ Ω q) :
    logProfileWeights Ω r q
      ≤ Real.log (q + 2) * (r ^ 2 / Real.sqrt (q + 2)) := by
  unfold logProfileWeights
  apply mul_le_mul_of_nonneg_left
    (profileWeights_composite_le hr0 hr1 hq)
  apply Real.log_nonneg
  have hq0 : (0 : ℝ) ≤ q := by positivity
  linarith

end GppLogProfile

end

#print axioms GppLogProfile.logProfileWeights_prime
#print axioms GppLogProfile.logProfileWeights_composite_le
