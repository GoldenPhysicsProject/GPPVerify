/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.HaarIdentification
import Mathlib.Tactic

/-!
# Constructing `Ψ`: the coefficient recursion and the lag obstruction

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from primes, archimedean, and pole data gives the Weil
value as a square norm. A concrete candidate shape is a shift series
`Ψ f = Σₙ aₙ · shift (log n) f`: its square norm expands into
autocorrelation lags `log (m/n)` with coefficients `aₘ aₙ`. Matching
the prime side fixes the coefficients recursively. At a prime power,
with `L = log p` and `r = √p`:

* lag `log p`: `2 a₁ a_p = -L / r`, so `a_p = -L / (2r)` at `a₁ = 1`
  (`cross_prime`);
* lag `log p²`: `2 a₁ a_{p²} + a_p² = -L / r²`, so
  `a_{p²} = -L / (2r²) - L² / (8r²)` (`cross_prime_sq`).

The obstruction is exact and named: lags `log (m/n)` that are not prime
powers must cancel. The pairwise form of that cancellation
(`LagCancellation`) is falsified below; genuine cancellation is an
infinite sum at each ratio, and the archimedean density must absorb
the diagonal. Coefficient matching at prime lags alone
does not construct `Ψ`; the cancellation across all ratio lags is the
joint, equivalent in content to the identification itself. The shifted
control fails the same recursion at the prime step, where its weights
carry the extra `cosh` factor.
-/

noncomputable section

namespace GppPsiCoefficients

/-- Prime coefficient forced by lag matching at `a₁ = 1`. -/
def coeffPrime (L r : ℝ) : ℝ := -L / (2 * r)

/-- Prime-square coefficient forced by lag matching at `a₁ = 1`. -/
def coeffPrimeSq (L r : ℝ) : ℝ := -L / (2 * r ^ 2) - L ^ 2 / (8 * r ^ 2)

/-- Lag `log p` coefficient matches the prime side. -/
theorem cross_prime (L r : ℝ) (hr : r ≠ 0) :
    2 * coeffPrime L r = -L / r := by
  unfold coeffPrime
  field_simp

/-- Lag `log p²` coefficient matches the prime side. -/
theorem cross_prime_sq (L r : ℝ) (hr : r ≠ 0) :
    2 * coeffPrimeSq L r + (coeffPrime L r) ^ 2 = -L / r ^ 2 := by
  unfold coeffPrimeSq coeffPrime
  field_simp [pow_ne_zero 2 hr]
  ring

/-- The coefficients are determined by the prime data alone: any
coefficient matching lag `log p` at `a₁ = 1` equals `coeffPrime`. -/
theorem coeffPrime_unique (L r a : ℝ) (hr : r ≠ 0)
    (h : 2 * a = -L / r) : a = coeffPrime L r := by
  have h2 := cross_prime L r hr
  linarith

/-- **Pairwise lag cancellation**, the strong form: every incomparable
pair has vanishing coefficient product. This form is falsified below
for prime-lag matching; genuine cancellation would be an infinite sum
over pairs at each ratio. Construction of such an `a` from prime data,
with the archimedean diagonal, is the obligation; it is not asserted. -/
def LagCancellation (a : ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → m ≠ n →
    (∀ k : ℕ, m * k ≠ n ∧ n * k ≠ m) → a m * a n = 0

/-- Lag cancellation forces support on a chain: two supported indices
must be comparable by divisibility. The prime coefficients above are
nonzero at every prime, and distinct primes are incomparable, so a
shift series with prime-lag matching cannot cancel ratio lags
pairwise — cancellation, if it holds, is a sum over infinitely many
pairs at each ratio, not a pairwise vanishing. This is the exact
reason the naive shift-series `Ψ` does not construct itself. -/
theorem lagCancellation_support_chain {a : ℕ → ℝ}
    (h : LagCancellation a) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m ≠ n) (ham : a m ≠ 0) (han : a n ≠ 0) :
    ∃ k : ℕ, m * k = n ∨ n * k = m := by
  by_contra hcon
  simp only [not_exists, not_or] at hcon
  have hpair : a m * a n = 0 :=
    h m n hm hn hmn fun k => ⟨(hcon k).1, (hcon k).2⟩
  exact (mul_ne_zero ham han) hpair

end GppPsiCoefficients

end

#print axioms GppPsiCoefficients.cross_prime
#print axioms GppPsiCoefficients.cross_prime_sq
#print axioms GppPsiCoefficients.coeffPrime_unique
#print axioms GppPsiCoefficients.lagCancellation_support_chain
