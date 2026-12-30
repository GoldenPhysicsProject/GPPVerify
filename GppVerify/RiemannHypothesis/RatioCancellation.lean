/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PsiCoefficients
import Mathlib.Tactic

/-!
# Infinite-sum ratio cancellation: the exact coefficient joint

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. For a shift series `Ψ f = Σₙ aₙ · shift (log n) f`, the
coefficient at ratio lag `log (n/m)` is the infinite sum over common
multiples `ratioCoeff a m n = Σₖ a_{mk} a_{nk}`. Prime-lag matching
forces the prime coefficients nonzero, pairwise cancellation is
falsified, and the remaining joint is exactly:

`RatioCancellation`: for incomparable `m, n` (neither dividing the
other), `ratioCoeff a m n = 0`, with summability at every ratio.

`exists_tail_nonzero_of_ratioCoeff_eq_zero`: cancellation at a ratio
whose first term is nonzero forces a nonzero tail term — the
cancellation genuinely uses pairs beyond the first, it cannot
terminate at the first pair. Constructing coefficients from prime data
satisfying `RatioCancellation` together with prime-lag matching and
the archimedean diagonal is the obligation; it is not asserted. The
shifted control fails prime-lag matching itself, so it never reaches
this joint.
-/

noncomputable section

namespace GppRatioCancellation

/-- Coefficient at ratio lag `log (n/m)`: sum over common multiples. -/
def ratioCoeff (a : ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∑' k : ℕ, a (m * (k + 1)) * a (n * (k + 1))

/-- **Infinite-sum ratio cancellation**, the named joint. -/
def RatioCancellation (a : ℕ → ℝ) : Prop :=
  (∀ m n : ℕ, Summable fun k : ℕ => a (m * (k + 1)) * a (n * (k + 1))) ∧
  ∀ m n : ℕ, 0 < m → 0 < n → m ≠ n →
    (∀ k : ℕ, m * k ≠ n ∧ n * k ≠ m) → ratioCoeff a m n = 0

/-- Cancellation with a nonzero first term forces a nonzero tail term:
the infinite sum cannot terminate at the first pair. -/
theorem exists_tail_nonzero_of_ratioCoeff_eq_zero {a : ℕ → ℝ} {m n : ℕ}
    (_hsumm : Summable fun k : ℕ => a (m * (k + 1)) * a (n * (k + 1)))
    (hzero : ratioCoeff a m n = 0)
    (hfirst : a m * a n ≠ 0) :
    ∃ k : ℕ, a (m * (k + 2)) * a (n * (k + 2)) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have htail : ∀ k : ℕ, a (m * (k + 1)) * a (n * (k + 1))
      = if k = 0 then a m * a n else 0 := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero k),
        show m * (k + 1 + 1) = m * (k + 2) by ring,
        show n * (k + 1 + 1) = n * (k + 2) by ring]
      exact hcon k
  have hsum : ratioCoeff a m n = a m * a n := by
    unfold ratioCoeff
    rw [tsum_congr htail]
    simp
  rw [hzero] at hsum
  exact hfirst hsum.symm

/-- Ratio cancellation at distinct primes forces tail support: with
prime coefficients nonzero, some common-multiple pair beyond the first
carries a nonzero product. -/
theorem ratioCancellation_prime_tail {a : ℕ → ℝ}
    (h : RatioCancellation a) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (hincomp : ∀ k : ℕ, p * k ≠ q ∧ q * k ≠ p)
    (hap : a p ≠ 0) (haq : a q ≠ 0) :
    ∃ k : ℕ, a (p * (k + 2)) * a (q * (k + 2)) ≠ 0 :=
  exists_tail_nonzero_of_ratioCoeff_eq_zero (h.1 p q)
    (h.2 p q hp hq hpq hincomp) (mul_ne_zero hap haq)

end GppRatioCancellation

end

#print axioms GppRatioCancellation.exists_tail_nonzero_of_ratioCoeff_eq_zero
#print axioms GppRatioCancellation.ratioCancellation_prime_tail
