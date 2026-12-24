/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ContinuityZeroConjectureFinite
import Mathlib.Tactic

/-!
# Renormalized difference conjecture, finite layer

Touchstone turn, BamBam reply, Daniel 2026-12-24:
infinite prime sum D diverges both sides centre,
renormalized difference finite. Finite cutoff form:
D S sigma = sum log p * p^(-sigma), terms positive at
centre, cutoff monotone growing, difference
D S sigma - D S (1-sigma) centre zero every cutoff.
Divergence is cutoff growth, difference is finite
each cutoff. Failure log: infinite sum vehicle first
is wrong order, cutoff difference first. `s = Δ`.
-/

noncomputable section

namespace GppRenormalizedDifferenceConjectureFinite

/-- Finite cutoff prime sum datum. -/
def cutoffSum (S : Finset ℕ) (σ : ℝ) : ℝ :=
  ∑ p ∈ S, Real.log p * (p : ℝ) ^ (-σ)

theorem cutoffSum_centre_diff (S : Finset ℕ) :
    cutoffSum S (1 / 2) - cutoffSum S (1 - 1 / 2) = 0 := by
  norm_num

theorem cutoffSum_mono {S T : Finset ℕ} (hST : S ⊆ T) :
    cutoffSum S (1 / 2) ≤ cutoffSum T (1 / 2) := by
  unfold cutoffSum
  apply Finset.sum_le_sum_of_subset_of_nonneg hST
  intro p _ _
  by_cases hp : p = 0 ∨ p = 1
  · rcases hp with rfl | rfl <;> simp
  · have hp1 : 1 < p := by omega
    have hlog : 0 ≤ Real.log p :=
      Real.log_nonneg (by exact_mod_cast hp1.le)
    positivity

end GppRenormalizedDifferenceConjectureFinite

end

#print axioms GppRenormalizedDifferenceConjectureFinite.cutoffSum_mono
