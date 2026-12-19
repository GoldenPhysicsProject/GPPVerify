/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.LargeValuesFinite
import Mathlib.Tactic

/-!
# Resonance, finite layer

`s = Δ` regardless; mechanism layer. Resonance: ordinate
where prime phases align constructively. Finite form:
resonance sum over prime set of cosines, bounded by set size,
maximal exactly at full alignment, and zero ordinate gives
full alignment of every phase. Large values live near
resonances.
-/

noncomputable section

namespace GppResonanceFinite

/-- Resonance sum: cosines of prime phases at ordinate `γ`. -/
def resonanceSum (S : Finset ℕ) (γ : ℝ) : ℝ :=
  ∑ p ∈ S, Real.cos (γ * Real.log p)

theorem resonanceSum_zero (S : Finset ℕ) :
    resonanceSum S 0 = S.card := by
  simp [resonanceSum]

/-- Resonance sum bounded by number of primes: alignment
cannot exceed full coherence. -/
theorem resonanceSum_le_card (S : Finset ℕ) (γ : ℝ) :
    resonanceSum S γ ≤ S.card := by
  unfold resonanceSum
  calc ∑ p ∈ S, Real.cos (γ * Real.log p)
      ≤ ∑ _p ∈ S, (1 : ℝ) :=
        Finset.sum_le_sum fun p _ => Real.cos_le_one _
    _ = S.card := by simp

theorem neg_card_le_resonanceSum (S : Finset ℕ) (γ : ℝ) :
    -(S.card : ℝ) ≤ resonanceSum S γ := by
  unfold resonanceSum
  calc (-(S.card : ℝ)) = ∑ _p ∈ S, (-1 : ℝ) := by simp
    _ ≤ ∑ p ∈ S, Real.cos (γ * Real.log p) :=
        Finset.sum_le_sum fun p _ => Real.neg_one_le_cos _

end GppResonanceFinite

end

#print axioms GppResonanceFinite.resonanceSum_le_card
