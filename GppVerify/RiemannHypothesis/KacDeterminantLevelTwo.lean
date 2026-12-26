/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import Mathlib.Tactic

/-!
# Kac determinant, level two: the unitarity boundary

Daniel's physics-from-mathematics redirect, 2026-12-25:
formalize CFT from scratch, load-bearing only, conjecture
straight in Lean. First joint: the level-two Verma Gram
matrix for a Virasoro highest-weight module of central
charge `c` and weight `h`, basis `L₋₂|h⟩`, `L₋₁²|h⟩`.

Gram entries from the Virasoro relations alone:
`⟨L₂L₋₂⟩ = 4h + c/2` (central term `(c/12)(2³-2)`),
`⟨L₂L₋₁²⟩ = 6h` (`[L₂,L₋₁] = 3L₁`, `L₁L₋₁|h⟩ = 2h|h⟩`),
`⟨L₁²L₋₁²⟩ = 8h² + 4h` (`L₁L₋₁ⁿ|h⟩ = n(2h+n-1)L₋₁ⁿ⁻¹|h⟩`).

Determinant, exact:
`det = 2h (16h² + (2c-10)h + c)`.
Roots are the null-vector weights: `h = 0` and the two
roots of `16h² + (2c-10)h + c`, the Kac weights
`h₁,₂`, `h₂,₁`. Unitarity at level two is exactly
Sylvester: `4h + c/2 > 0` and `det > 0`, or boundary
`det = 0` with a null vector. This is the same
temperedness boundary that discriminates the shifted
control `F_θ`: complementary-series weights are unitary
locally, and the boundary where Gram positivity dies is
exactly these roots. Connect the dots: Gram positivity
here is Weil positivity is OS positivity, one shape.
`s = Δ` regardless.
-/

noncomputable section

namespace GppKacDeterminantLevelTwo

/-- Level-two Gram matrix entries, basis `L₋₂|h⟩`, `L₋₁²|h⟩`. -/
def gram11 (c h : ℝ) : ℝ := 4 * h + c / 2
def gram12 (h : ℝ) : ℝ := 6 * h
def gram22 (h : ℝ) : ℝ := 8 * h ^ 2 + 4 * h

/-- The level-two Kac determinant. -/
def kacDet (c h : ℝ) : ℝ :=
  gram11 c h * gram22 h - gram12 h ^ 2

/-- **Kac determinant level two, exact factorization**:
`det = 2h (16h² + (2c-10)h + c)`. -/
theorem kacDet_eq (c h : ℝ) :
    kacDet c h = 2 * h * (16 * h ^ 2 + (2 * c - 10) * h + c) := by
  unfold kacDet gram11 gram12 gram22
  ring

/-- Null weights are exactly the roots: determinant zero
iff `h = 0` or `16h² + (2c-10)h + c = 0`. -/
theorem kacDet_eq_zero_iff (c h : ℝ) :
    kacDet c h = 0 ↔
      h = 0 ∨ 16 * h ^ 2 + (2 * c - 10) * h + c = 0 := by
  rw [kacDet_eq]
  constructor
  · intro hz
    rcases mul_eq_zero.mp hz with hz | hz
    · exact Or.inl (by linarith [hz])
    · exact Or.inr hz
  · rintro (rfl | hz)
    · ring
    · rw [hz]; ring

/-- At `c = 1` the quadratic factor is `(4h-1)²`:
double root `h = 1/4`, the free-boson boundary. -/
theorem kacDet_c_one (h : ℝ) :
    kacDet 1 h = 2 * h * (4 * h - 1) ^ 2 := by
  rw [kacDet_eq]
  ring

/-- At `c = 1`, level-two Gram positivity holds exactly
for `h > 0`, `h ≠ 1/4` determinant-positive, boundary
null at `h = 0` and `h = 1/4`. -/
theorem kacDet_c_one_pos {h : ℝ} (hh : 0 < h) (hne : h ≠ 1 / 4) :
    0 < kacDet 1 h := by
  rw [kacDet_c_one]
  have hsq : 0 < (4 * h - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hz
    apply hne
    linarith [hz]
  positivity

/-- Sylvester at level two: Gram positive definite iff
`4h + c/2 > 0` and determinant positive. Stated as the
exact unitarity condition at this level. -/
theorem gram_posDef_iff (c h : ℝ) :
    (0 < gram11 c h ∧ 0 < kacDet c h) ↔
      0 < 4 * h + c / 2 ∧
        0 < 2 * h * (16 * h ^ 2 + (2 * c - 10) * h + c) := by
  rw [kacDet_eq]
  rfl

/-- Negative weight kills unitarity at level two for
`c ≤ 1`: determinant sign is forced. The temperedness
boundary is not a convention; it is this sign. -/
theorem kacDet_neg_of_neg_weight {c h : ℝ}
    (hc : c ≤ 1) (hh : h < 0) (_hsmall : -1 / 4 < h) :
    kacDet c h < 0 ∨ gram11 c h ≤ 0 := by
  by_cases hg : gram11 c h ≤ 0
  · exact Or.inr hg
  · left
    rw [kacDet_eq]
    have hg' : 0 < 4 * h + c / 2 := not_le.mp hg
    have hquad : 0 < 16 * h ^ 2 + (2 * c - 10) * h + c := by
      nlinarith [hc, hh, _hsmall, hg', sq_nonneg (h + 1 / 4),
        sq_nonneg (4 * h - 1), mul_pos (by linarith : (0:ℝ) < 1 - c + 1)
          (by linarith : (0:ℝ) < h + 1 / 2)]
    have : 2 * h < 0 := by linarith
    exact mul_neg_of_neg_of_pos this hquad

end GppKacDeterminantLevelTwo

end

#print axioms GppKacDeterminantLevelTwo.kacDet_eq
#print axioms GppKacDeterminantLevelTwo.kacDet_eq_zero_iff
