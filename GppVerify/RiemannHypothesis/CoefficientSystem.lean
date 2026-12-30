/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.RatioCancellation
import Mathlib.Tactic

/-!
# The coefficient system for `Ψ`, exact

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. For a shift series with coefficients `a`, constructing
`Ψ` is exactly solving the coefficient system:

* `RatioCancellation`: incomparable ratio lags cancel as infinite sums;
* `PrimeLagMatching a τ`: at every lag `q > 1`, the ratio coefficient
  `ratioCoeff a 1 q` equals the prime target `τ q` (for the Weil form
  `τ q = -Λ(q)/√q` at prime powers and `0` otherwise, with the
  archimedean diagonal separate);
* `a 1 = 1` normalization.

`ratioCoeff_one_split`: the lag coefficient splits as the first term
plus the common-multiple tail, so each coefficient is the target minus
its tail (`coefficient_eq_target_sub_tail`). The system is therefore
not a downward recursion: every coefficient depends on all larger
common multiples. Solving it from prime data, with summability at
every ratio, is the construction obligation; it is not asserted. The
shifted control fails `PrimeLagMatching` at the prime step, where its
target carries the extra `cosh` factor, so it never reaches the
cancellation joint.
-/

noncomputable section

namespace GppCoefficientSystem

open GppRatioCancellation

/-- Prime-lag matching against a target coefficient function. -/
def PrimeLagMatching (a τ : ℕ → ℝ) : Prop :=
  ∀ q : ℕ, 1 < q → ratioCoeff a 1 q = τ q

/-- **The coefficient system**: cancellation, matching, normalization. -/
def CoefficientSystem (a τ : ℕ → ℝ) : Prop :=
  RatioCancellation a ∧ PrimeLagMatching a τ ∧ a 1 = 1

/-- Lag coefficient splits into first term plus common-multiple tail. -/
theorem ratioCoeff_one_split {a : ℕ → ℝ} {q : ℕ}
    (hsumm : Summable fun k : ℕ => a (1 * (k + 1)) * a (q * (k + 1))) :
    ratioCoeff a 1 q
      = a 1 * a q + ∑' k : ℕ, a (k + 2) * a (q * (k + 2)) := by
  unfold ratioCoeff
  rw [← hsumm.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.zero_add, mul_one, one_mul]
  congr 1
  apply tsum_congr
  intro k
  congr 2 <;> ring

/-- Each coefficient is its target minus its tail: the system couples
every coefficient to all larger common multiples. -/
theorem coefficient_eq_target_sub_tail {a τ : ℕ → ℝ}
    (h : CoefficientSystem a τ) {q : ℕ} (hq : 1 < q) :
    a q = τ q - ∑' k : ℕ, a (k + 2) * a (q * (k + 2)) := by
  have hsplit := ratioCoeff_one_split (h.1.1 1 q)
  rw [h.2.1 q hq, h.2.2, one_mul] at hsplit
  linarith

/-- Two solutions with the same tail at `q` agree at `q`. -/
theorem coefficient_unique_of_tail {a b τ : ℕ → ℝ}
    (ha : CoefficientSystem a τ) (hb : CoefficientSystem b τ)
    {q : ℕ} (hq : 1 < q)
    (htail : (∑' k : ℕ, a (k + 2) * a (q * (k + 2)))
      = ∑' k : ℕ, b (k + 2) * b (q * (k + 2))) :
    a q = b q := by
  rw [coefficient_eq_target_sub_tail ha hq,
    coefficient_eq_target_sub_tail hb hq, htail]

end GppCoefficientSystem

end

#print axioms GppCoefficientSystem.ratioCoeff_one_split
#print axioms GppCoefficientSystem.coefficient_eq_target_sub_tail
#print axioms GppCoefficientSystem.coefficient_unique_of_tail
