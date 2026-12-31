/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.WeightsExistence
import Mathlib.Tactic

/-!
# Candidate weights falsified: non-decaying weights cannot contract

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. The naive candidate `candidateWeights τ q = 1 + |τ q|`
satisfies prime growth for free, but it is vacuous for contraction:
every weight is at least `1`, so every common-multiple tail term is
at least `1` and the tail sum diverges
(`not_summable_candidate_tail`). More generally any weights bounded
below by a positive constant fail tail summability
(`not_summable_tail_of_bounded_below`). Weights must decay, while
prime growth forces them large at primes relative to coefficient
size: the tension is now exact on both sides. A decaying candidate
with arithmetic structure, or an impossibility proof for the sup-norm
route, is the named obligation. The shifted control fails prime-lag
matching earlier.
-/

noncomputable section

namespace GppWeightsCandidate

open GppWeightsExistence Filter Topology

/-- Naive candidate weights built from the target profile. -/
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

/-- Weights bounded below by a positive constant have divergent
common-multiple tails. -/
theorem not_summable_tail_of_bounded_below {w : ℕ → ℝ} {c : ℝ} {q : ℕ}
    (hc : 0 < c) (hw : ∀ n : ℕ, c ≤ w n) :
    ¬ Summable (fun k : ℕ => w (k + 2) * w (q * (k + 2))) := by
  intro hsumm
  have htend := hsumm.tendsto_atTop_zero
  have hge : ∀ k : ℕ, c * c ≤ w (k + 2) * w (q * (k + 2)) := by
    intro k
    exact mul_le_mul (hw _) (hw _) hc.le (le_trans hc.le (hw _))
  have hlim : Tendsto (fun _ : ℕ => c * c) atTop (𝓝 (c * c)) :=
    tendsto_const_nhds
  have hle : c * c ≤ 0 := le_of_tendsto_of_tendsto hlim htend
    (Eventually.of_forall hge)
  have : 0 < c * c := mul_pos hc hc
  linarith

/-- The naive candidate's tail diverges at every lag: vacuous for
contraction, falsified. -/
theorem not_summable_candidate_tail (τ : ℕ → ℝ) (q : ℕ) :
    ¬ Summable (fun k : ℕ =>
      candidateWeights τ (k + 2) * candidateWeights τ (q * (k + 2))) := by
  apply not_summable_tail_of_bounded_below (c := 1) one_pos
  intro n
  unfold candidateWeights
  simp [abs_nonneg]

end GppWeightsCandidate

end

#print axioms GppWeightsCandidate.candidate_primeWeightLower
#print axioms GppWeightsCandidate.not_summable_tail_of_bounded_below
#print axioms GppWeightsCandidate.not_summable_candidate_tail
