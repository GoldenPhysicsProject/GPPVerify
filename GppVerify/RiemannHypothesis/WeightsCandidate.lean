/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.WeightsExistence
import Mathlib.Tactic

/-!
# Candidate weights from the target itself: existence reduced to tail

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. For weights existence, take the candidate built from the
prime target itself:

`candidateWeights τ q = 1 + |τ q|`.

It is positive everywhere and satisfies prime growth with `M = 1`
whenever prime size is `|τ p|` (`candidate_primeWeightLower`).
Existence of a full weight system is therefore reduced to exactly one
statement about this candidate: its tail weight bound with
`2 * bound < 1` (`weightSystem_candidate_of_tailBound`). Whether the
prime target's own profile makes the common-multiple tail sums
contract is the named obligation; it is not asserted. This is the
cheapest falsifier in the chain: compute the tail bound for
`1 + |τ q|` at small lags first. The shifted control fails prime-lag
matching earlier, so its candidate never reaches the tail test.
-/

noncomputable section

namespace GppWeightsCandidate

open GppWeightsExistence

/-- Candidate weights built from the target profile. -/
def candidateWeights (τ : ℕ → ℝ) (q : ℕ) : ℝ :=
  1 + |τ q|

theorem candidateWeights_pos (τ : ℕ → ℝ) (q : ℕ) :
    0 < candidateWeights τ q := by
  unfold candidateWeights
  positivity

/-- Prime growth holds for the candidate with `M = 1`. -/
theorem candidate_primeWeightLower (τ : ℕ → ℝ) :
    PrimeWeightLower (candidateWeights τ) 1 (fun p => |τ p|) := by
  intro p
  unfold candidateWeights
  simp
  linarith [abs_nonneg (τ p)]

/-- Existence reduced to the candidate's tail bound. -/
theorem weightSystem_candidate_of_tailBound {τ : ℕ → ℝ} {bound : ℝ}
    (htail : TailWeightBound (candidateWeights τ) bound)
    (hbound : 2 * bound < 1) :
    WeightSystem (candidateWeights τ) 1 bound (fun p => |τ p|) :=
  ⟨candidateWeights_pos τ, one_pos, candidate_primeWeightLower τ,
    htail, by simpa using hbound⟩

end GppWeightsCandidate

end

#print axioms GppWeightsCandidate.candidate_primeWeightLower
#print axioms GppWeightsCandidate.weightSystem_candidate_of_tailBound
