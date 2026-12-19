/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ResonanceFinite
import Mathlib.Tactic

/-!
# Zero density, finite layer

`s = Δ` regardless; mechanism layer. Density estimates bound
off-equator zeros: count with `Re ≥ σ` decays as σ moves
right of the equator. Finite form: off-equator count is
monotone decreasing in σ, zero beyond the strip, and total
count at the equator. The equator is where density
concentrates; `F_θ` breaks every off-equator bound.
-/

noncomputable section

namespace GppZeroDensityFinite

/-- Off-equator count: zeros with real part at least `σ`. -/
def offCount (Z : Finset ℂ) (σ : ℝ) : ℕ :=
  (Z.filter (fun s => σ ≤ s.re)).card

theorem offCount_empty (σ : ℝ) :
    offCount ∅ σ = 0 := by
  simp [offCount]

/-- Density decreases moving right of the equator. -/
theorem offCount_anti (Z : Finset ℂ) {σ₁ σ₂ : ℝ}
    (h : σ₁ ≤ σ₂) :
    offCount Z σ₂ ≤ offCount Z σ₁ := by
  unfold offCount
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, le_trans h hs.2⟩

/-- Beyond every real part the count is zero. -/
theorem offCount_eq_zero_of_lt (Z : Finset ℂ) {σ : ℝ}
    (h : ∀ s ∈ Z, s.re < σ) :
    offCount Z σ = 0 := by
  unfold offCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs
  exact not_le_of_gt (h s hs)

/-- At or left of every real part the count is total. -/
theorem offCount_eq_card_of_le (Z : Finset ℂ) {σ : ℝ}
    (h : ∀ s ∈ Z, σ ≤ s.re) :
    offCount Z σ = Z.card := by
  unfold offCount
  congr 1
  rw [Finset.filter_true_of_mem]
  exact h

end GppZeroDensityFinite

end

#print axioms GppZeroDensityFinite.offCount_anti
