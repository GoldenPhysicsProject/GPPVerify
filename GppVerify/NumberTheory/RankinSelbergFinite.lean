/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.NumberTheory.Sym2FunctorialityFinite
import Mathlib.Tactic

/-!
# Rankin–Selberg tensor lift, finite core: pole criterion and Sym² diagonal

Attaches to `GL2SatakeFinite` and `Sym2FunctorialityFinite`. The
tensor product of GL(2) parameters `diag(α₁, α₂) ⊗ diag(β₁, β₂)` is
the GL(4) parameter with eigenvalues the four pairwise products.
Trace/determinant/tempered-forward are Touchstone's queued layer;
this module earns its place with three exact joints:

* **Pole criterion, finite shadow:** eigenvalue `1` occurs among the
  pairwise products iff some `αᵢ = βⱼ⁻¹` — the parameters share a
  contragredient eigenvalue, the finite core of "Rankin–Selberg
  `L` has a pole iff `π₂ = π₁^∨`".
* **Sym² diagonal identity:** `RS(α, α)` eigenvalues
  `α₁², α₁α₂, α₁α₂, α₂²` are Sym² eigenvalues plus the determinant
  `α₁α₂` — the symmetric square is the diagonal Rankin–Selberg
  minus one determinant twist.
* **Tempered iff, exact hypotheses:** with unit central characters
  `|α₁α₂| = |β₁β₂| = 1`, all four products on the unit circle iff
  both parameters tempered. Products-unit alone does not force
  factors unit: `α = (2, 2)`, `β = (1/2, 1/2)` is the
  counterexample, and the central-character hypotheses are what
  exclude it.

Control: shifted `α = β = (r, r⁻¹)`, `r > 1`, gives eigenvalues
`r², 1, 1, r⁻²` — double eigenvalue `1` with non-temperedness
visible. Falsifier: lift eigenvalues other than pairwise products
breaks the tensor dictionary.
-/

noncomputable section

namespace GppRankinSelbergFinite

/-- Pole criterion: some pairwise product equals `1` iff some
parameter eigenvalue is the inverse of another's. -/
theorem eigenvalue_one_iff {α₁ α₂ β₁ β₂ : ℂ}
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    (α₁ * β₁ = 1 ∨ α₁ * β₂ = 1 ∨ α₂ * β₁ = 1 ∨ α₂ * β₂ = 1)
      ↔ (α₁ = β₁⁻¹ ∨ α₁ = β₂⁻¹ ∨ α₂ = β₁⁻¹ ∨ α₂ = β₂⁻¹) := by
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (eq_inv_of_mul_eq_one_left h)
    · exact Or.inr (Or.inl (eq_inv_of_mul_eq_one_left h))
    · exact Or.inr (Or.inr (Or.inl (eq_inv_of_mul_eq_one_left h)))
    · exact Or.inr (Or.inr (Or.inr (eq_inv_of_mul_eq_one_left h)))
  · rintro (h | h | h | h)
    · exact Or.inl (by rw [h]; exact inv_mul_cancel₀ hβ₁)
    · exact Or.inr (Or.inl (by rw [h]; exact inv_mul_cancel₀ hβ₂))
    · exact Or.inr (Or.inr (Or.inl (by rw [h]; exact inv_mul_cancel₀ hβ₁)))
    · exact Or.inr (Or.inr (Or.inr (by rw [h]; exact inv_mul_cancel₀ hβ₂)))

/-- Sym² diagonal: Rankin–Selberg of a parameter with itself has
eigenvalues `α₁², α₁α₂, α₁α₂, α₂²`; removing one determinant
`α₁α₂` leaves the Sym² eigenvalues of `Sym2FunctorialityFinite`.
Stated as the Euler-factor identity. -/
theorem rs_diagonal_eq_sym2_mul_det (α₁ α₂ X : ℂ) :
    (1 - α₁ * α₁ * X) * (1 - α₁ * α₂ * X)
        * (1 - α₂ * α₁ * X) * (1 - α₂ * α₂ * X)
      = GppSym2Functoriality.sym2EulerFactor α₁ α₂ X
        * (1 - α₁ * α₂ * X) := by
  simp [GppSym2Functoriality.sym2EulerFactor]; ring

/-- Tempered iff under unit central characters. Forward is
multiplication of unit norms; backward: products unit gives
`|β₁| = |β₂|` and `|α₁| = |α₂|`, and unit central characters then
force each norm to `1`. -/
theorem tempered_iff {α₁ α₂ β₁ β₂ : ℂ}
    (hα : ‖α₁ * α₂‖ = 1) (hβ : ‖β₁ * β₂‖ = 1) :
    (‖α₁‖ = 1 ∧ ‖α₂‖ = 1 ∧ ‖β₁‖ = 1 ∧ ‖β₂‖ = 1)
      ↔ (‖α₁ * β₁‖ = 1 ∧ ‖α₁ * β₂‖ = 1
          ∧ ‖α₂ * β₁‖ = 1 ∧ ‖α₂ * β₂‖ = 1) := by
  simp only [norm_mul] at hα hβ ⊢
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rintro ⟨h11, h12, h21, h22⟩
    have hα1 : 0 < ‖α₁‖ := by
      by_contra h
      push_neg at h
      have : ‖α₁‖ = 0 := le_antisymm h (norm_nonneg _)
      rw [this] at hα; simp at hα
    have hβ1 : 0 < ‖β₁‖ := by
      by_contra h
      push_neg at h
      have : ‖β₁‖ = 0 := le_antisymm h (norm_nonneg _)
      rw [this] at hβ; simp at hβ
    have hβeq : ‖β₁‖ = ‖β₂‖ := by
      have := h11.trans h12.symm
      exact mul_left_cancel₀ (ne_of_gt hα1) this
    have hαeq : ‖α₁‖ = ‖α₂‖ := by
      have := h11.trans h21.symm
      exact mul_right_cancel₀ (ne_of_gt hβ1) this
    have hβ1eq : ‖β₁‖ = 1 := by
      rw [← hβeq] at hβ
      nlinarith [norm_nonneg β₁, sq_nonneg (‖β₁‖ - 1)]
    have hα1eq : ‖α₁‖ = 1 := by
      rw [← hαeq] at hα
      nlinarith [norm_nonneg α₁, sq_nonneg (‖α₁‖ - 1)]
    exact ⟨hα1eq, hαeq ▸ hα1eq, hβ1eq, hβeq ▸ hβ1eq⟩

/-- Shifted control: `α = β = (r, r⁻¹)`, real `r > 1`, eigenvalues
`r², 1, 1, r⁻²`. -/
theorem shifted_control {r : ℝ} (hr : 1 < r) :
    (r : ℂ) * r = (r ^ 2 : ℝ) ∧ (r : ℂ) * (r : ℂ)⁻¹ = 1
    ∧ (r : ℂ)⁻¹ * r = 1 ∧ (r : ℂ)⁻¹ * (r : ℂ)⁻¹ = ((r ^ 2)⁻¹ : ℝ) := by
  have hr0 : (r : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (lt_trans zero_lt_one hr)
  refine ⟨by push_cast; ring, mul_inv_cancel₀ hr0, inv_mul_cancel₀ hr0, ?_⟩
  push_cast
  rw [← inv_pow, ← sq]

end GppRankinSelbergFinite

end

#print axioms GppRankinSelbergFinite.eigenvalue_one_iff
#print axioms GppRankinSelbergFinite.rs_diagonal_eq_sym2_mul_det
#print axioms GppRankinSelbergFinite.tempered_iff
#print axioms GppRankinSelbergFinite.shifted_control
