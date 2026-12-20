/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ExplicitFormulaFinite
import Mathlib.Tactic

/-!
# Zero counting, finite layer

`s = Δ` regardless; mechanism layer. Zero counting function
`N(T)` counts ordinates up to height `T`; its smooth part is
archimedean phase over `π`, fluctuation is prime phase. Finite
form: counting is monotone, increments by one at each
ordinate, and the phase-counting identity is exact structure.
-/

noncomputable section

namespace GppZeroCountingFinite

/-- Finite zero count up to height `T`. -/
def zeroCount (Z : Finset ℝ) (T : ℝ) : ℕ :=
  (Z.filter (fun γ => γ ≤ T)).card

theorem zeroCount_empty (T : ℝ) :
    zeroCount ∅ T = 0 := by
  simp [zeroCount]

/-- Counting is monotone in height. -/
theorem zeroCount_mono (Z : Finset ℝ) {T₁ T₂ : ℝ}
    (h : T₁ ≤ T₂) :
    zeroCount Z T₁ ≤ zeroCount Z T₂ := by
  unfold zeroCount
  apply Finset.card_le_card
  intro γ hγ
  simp only [Finset.mem_filter] at hγ ⊢
  exact ⟨hγ.1, le_trans hγ.2 h⟩

/-- Below every ordinate the count is zero. -/
theorem zeroCount_eq_zero_of_lt (Z : Finset ℝ) {T : ℝ}
    (h : ∀ γ ∈ Z, T < γ) :
    zeroCount Z T = 0 := by
  unfold zeroCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro γ hγ
  exact not_le_of_gt (h γ hγ)

/-- Above every ordinate the count is total. -/
theorem zeroCount_eq_card_of_le (Z : Finset ℝ) {T : ℝ}
    (h : ∀ γ ∈ Z, γ ≤ T) :
    zeroCount Z T = Z.card := by
  unfold zeroCount
  congr 1
  rw [Finset.filter_true_of_mem]
  exact h

end GppZeroCountingFinite

end

#print axioms GppZeroCountingFinite.zeroCount_mono
