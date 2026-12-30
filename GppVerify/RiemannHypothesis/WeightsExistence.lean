/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ContractionNorm
import Mathlib.Tactic

/-!
# Weights existence: the exact tension, bounded weights falsified

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. The contraction route needs weights `w` with two
properties pulling opposite ways:

* prime growth: solution coefficients at primes have size
  `log p / (2√p)`, so a weighted bound `|a q| ≤ M * w q` forces
  `w p` at least of that order (`PrimeWeightLower`);
* tail summability: the common-multiple tail Lipschitz bound needs
  `Σ' k, w (k+2) * w (q*(k+2)) / w q` small uniformly in `q`
  (`TailWeightBound`).

`WeightSystem` packages both with `2 * M * bound < 1`.
`no_bounded_weights`: bounded weights cannot satisfy prime growth when
prime size is unbounded; pure power weights `C / q^α` with `α > 1/2`
are bounded after rescaling by prime size, and at `α = 1/2` the tail
sum is harmonic. That power-weight reading is heuristic scope here:
the proved statement is the bounded-weight falsifier. Weights, if
they exist, must use arithmetic structure, larger at primes and
smaller at composites, or a logarithmically corrected profile whose
tail sums still contract. Existence of such weights for the prime
targets, and the derivation of `TailContraction` from `WeightSystem`
plus a coefficient bound, are the named obligations; neither is
asserted. The shifted control fails prime-lag matching earlier.
-/

noncomputable section

namespace GppWeightsExistence

/-- Prime-growth lower bound on weights. -/
def PrimeWeightLower (w : ℕ → ℝ) (M : ℝ) (primeSize : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, primeSize p ≤ M * w p

/-- Tail weight bound, uniform in the lag. -/
def TailWeightBound (w : ℕ → ℝ) (bound : ℝ) : Prop :=
  ∀ q : ℕ, 1 < q →
    Summable (fun k : ℕ => w (k + 2) * w (q * (k + 2))) ∧
    (∑' k : ℕ, w (k + 2) * w (q * (k + 2))) / w q ≤ bound

/-- **Weight system**: prime growth plus contracting tail bound. -/
def WeightSystem (w : ℕ → ℝ) (M bound : ℝ) (primeSize : ℕ → ℝ) : Prop :=
  (∀ q : ℕ, 0 < w q) ∧ 0 < M ∧ PrimeWeightLower w M primeSize ∧
  TailWeightBound w bound ∧ 2 * M * bound < 1

/-- Bounded weights fail prime growth when prime size is unbounded
along the index set. -/
theorem no_bounded_weights {w primeSize : ℕ → ℝ} {M C : ℝ}
    (hM : 0 < M)
    (hpower : ∀ p : ℕ, w p ≤ C)
    (hunbounded : ∀ R : ℝ, ∃ p : ℕ, R < primeSize p) :
    ¬ PrimeWeightLower w M primeSize := by
  intro hlower
  obtain ⟨p, hp⟩ := hunbounded (M * C)
  have h := hlower p
  have hMC : M * w p ≤ M * C := mul_le_mul_of_nonneg_left (hpower p) hM.le
  linarith

/-- Weight system gives a contraction constant below one. -/
theorem contraction_constant_lt_one {w primeSize : ℕ → ℝ} {M bound : ℝ}
    (h : WeightSystem w M bound primeSize) :
    2 * M * bound < 1 :=
  h.2.2.2.2

end GppWeightsExistence

end

#print axioms GppWeightsExistence.no_bounded_weights
#print axioms GppWeightsExistence.contraction_constant_lt_one
