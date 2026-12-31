/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.SupNormImpossibility
import Mathlib.Tactic

/-!
# Different norm: finite energy controls finite tails

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. The sup-norm route is impossible under the prime product
lower bound. The finite-energy route replaces, heuristic reading for any square-summable limit, pointwise weight
control by energy: for finite tails, Cauchy--Schwarz bounds the
squared finite common-multiple sum by the product of the two
finite energies (`finite_tail_sq_le`), with no pointwise lower bound needed.
Finite scope only. Prime coefficients of size `log p / sqrt p` have square energy
`(log p)^2 / p` at primes, heuristic reading, so the energy route
needs the archimedean diagonal and ratio cancellation to supply the
missing decay; whether the tail operator contracts in energy norm for
prime targets is the named obligation, heuristic scope. The shifted
control fails prime-lag matching earlier.
-/

noncomputable section

namespace GppL2Norm

/-- Finite energy of a coefficient sequence. -/
def finiteEnergy (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (a (k + 2)) ^ 2

/-- Finite lag energy of a coefficient sequence. -/
def finiteLagEnergy (a : ℕ → ℝ) (q N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (a (q * (k + 2))) ^ 2

/-- Cauchy--Schwarz: finite tail controlled by energies. -/
theorem finite_tail_sq_le (a : ℕ → ℝ) (q N : ℕ) :
    (∑ k ∈ Finset.range N, a (k + 2) * a (q * (k + 2))) ^ 2
      ≤ finiteEnergy a N * finiteLagEnergy a q N :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Energies are nonnegative. -/
theorem finiteEnergy_nonneg (a : ℕ → ℝ) (N : ℕ) :
    0 ≤ finiteEnergy a N :=
  Finset.sum_nonneg fun _k _ => sq_nonneg _

/-- Lag energies are nonnegative. -/
theorem finiteLagEnergy_nonneg (a : ℕ → ℝ) (q N : ℕ) :
    0 ≤ finiteLagEnergy a q N :=
  Finset.sum_nonneg fun _k _ => sq_nonneg _

end GppL2Norm

end

#print axioms GppL2Norm.finite_tail_sq_le
#print axioms GppL2Norm.finiteEnergy_nonneg
