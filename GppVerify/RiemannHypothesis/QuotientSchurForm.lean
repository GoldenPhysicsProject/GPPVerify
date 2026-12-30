/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.InfSchurReduction
import Mathlib.Tactic

/-!
# The quotient Schur form: representative independence and the 2×2 sign

Daniel's order (2026-12-29): figure out `e_corr`. With the infimum-Schur
reduction merged and instantiated at `weilBilin` (pole-killed submodule
`K`, vacuum complement `V`), the sign obligation lives in the resolvent
representative: the infimum over a coset, without attainment, restates
positivity itself. This module proves the exact algebra that makes the
Schur sign a finite check given attainment, for an abstract symmetric
bilinear form `B` and subspace `K` (instantiate `B := weilBilin`,
`K := poleKilledSubmodule`):

* `schur_value_independent`: two normal representatives (`B a m = 0` for
  all `m ∈ K`) in the same coset have equal quadratic value, and their
  difference is radical. The Schur value is a function of the coset —
  for the Weil form, of the pole coordinates alone.
* `normal_add`, `normal_smul`: normal representatives form a subspace,
  so the corrected value is quadratic on the quotient
  (`Q_smul`, `polarization`).
* `two_by_two_psd_iff`: a two-variable quadratic form
  `s11 x² + 2 s12 x y + s22 y²` is nonnegative everywhere iff
  `s11 ≥ 0`, `s22 ≥ 0` and `s12² ≤ s11 s22`. Given attainment and a
  vacuum basis, `WeilSchurSign` is exactly this finite check on the
  polarized corrected values.
* `decoupled_sign_fails`: the decoupled control `x² - 3xy + y²`
  (diagonal `1, 1`, off-diagonal `-3/2`) fails by determinant, matching
  `GppInfSchur.decoupled_fails`.

The obligations themselves — resolvent attainment inside the test class
and the sign of the corrected values — are not asserted here.
-/

noncomputable section

namespace GppQuotientSchur

open GppInfSchur

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A normal representative: `B`-orthogonal to all of `K`. -/
def Normal (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (K : Submodule ℝ E) (a : E) : Prop :=
  ∀ m ∈ K, B a m = 0

theorem normal_add {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Submodule ℝ E} {a b : E}
    (ha : Normal B K a) (hb : Normal B K b) : Normal B K (a + b) := by
  intro m hm
  simp [map_add, LinearMap.add_apply, ha m hm, hb m hm]

theorem normal_smul {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Submodule ℝ E} {a : E}
    (ha : Normal B K a) (c : ℝ) : Normal B K (c • a) := by
  intro m hm
  simp [map_smul, LinearMap.smul_apply, ha m hm]

/-- **Representative independence**: normal representatives in the same
coset have equal Schur value, and their difference is radical. -/
theorem schur_value_independent {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : ∀ x y, B x y = B y x) {K : Submodule ℝ E} {a b : E}
    (ha : Normal B K a) (hb : Normal B K b) (hab : a - b ∈ K) :
    Q B a = Q B b ∧ Q B (a - b) = 0 := by
  have hd : Q B (a - b) = 0 := by
    have h1 : B a (a - b) = 0 := ha _ hab
    have h2 : B b (a - b) = 0 := hb _ hab
    have h3 : B a (a - b) = B b (a - b) + B (a - b) (a - b) := by
      have h : B (b + (a - b)) (a - b) = B b (a - b) + B (a - b) (a - b) := by
        rw [map_add, LinearMap.add_apply]
      have hba : b + (a - b) = a := by abel
      rwa [hba] at h
    rw [h1, h2] at h3
    unfold Q
    linarith
  refine ⟨?_, hd⟩
  have h1 : a = b + (a - b) := by abel
  rw [h1, Q_add B hB, hb _ hab, hd]
  ring

/-- The corrected value is homogeneous of degree two. -/
theorem Q_smul (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (c : ℝ) (a : E) :
    Q B (c • a) = c ^ 2 * Q B a := by
  unfold Q
  simp [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Polarization: the bilinear value from the quadratic values. -/
theorem polarization {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : ∀ x y, B x y = B y x)
    (a b : E) : B a b = (Q B (a + b) - Q B (a - b)) / 4 := by
  have h1 := Q_add B hB a b
  have h2 : Q B (a - b) = Q B a - 2 * B a b + Q B b := by
    have : a - b = a + (-b) := by abel
    have hneg : Q B (-b) = Q B b := by
      unfold Q
      simp [map_neg, LinearMap.neg_apply]
    have hcross : B a (-b) = -B a b := by simp [map_neg]
    rw [this, Q_add B hB, hcross, hneg]
    ring
  linarith

/-- **The 2×2 sign check**: nonnegativity of a two-variable quadratic
form is exactly diagonal nonnegativity plus the determinant bound. -/
theorem two_by_two_psd_iff (s11 s12 s22 : ℝ) :
    (∀ x y : ℝ, 0 ≤ s11 * x ^ 2 + 2 * s12 * x * y + s22 * y ^ 2) ↔
      0 ≤ s11 ∧ 0 ≤ s22 ∧ s12 ^ 2 ≤ s11 * s22 := by
  constructor
  · intro h
    have h11 : 0 ≤ s11 := by have := h 1 0; simpa using this
    have h22 : 0 ≤ s22 := by have := h 0 1; simpa using this
    refine ⟨h11, h22, ?_⟩
    rcases eq_or_lt_of_le h11 with rfl | hpos
    · by_contra hcon
      have hlt : (0 : ℝ) < s12 ^ 2 := by
        have hlt := lt_of_not_ge hcon
        simpa using hlt
      have hs12 : s12 ≠ 0 := by
        intro hs; rw [hs] at hlt; norm_num at hlt
      have hval := h (-(s22 + 1) * s12) (s12 ^ 2)
      simp only [zero_mul, zero_add] at hval
      have heq : 2 * s12 * (-(s22 + 1) * s12) * s12 ^ 2 + s22 * (s12 ^ 2) ^ 2
          = -(s12 ^ 4) * (s22 + 2) := by ring
      rw [heq] at hval
      have hpos2 : 0 < s12 ^ 4 * (s22 + 2) := by
        apply mul_pos _ (by linarith)
        have : s12 ^ 4 = (s12 ^ 2) ^ 2 := by ring
        rw [this]
        exact pow_pos (sq_pos_of_ne_zero hs12) 2
      linarith
    · have := h (-s12) s11
      nlinarith [this, hpos]
  · rintro ⟨h11, h22, hdet⟩ x y
    rcases eq_or_lt_of_le h11 with rfl | hpos
    · have hs12 : s12 = 0 := by
        have : s12 ^ 2 ≤ 0 := by simpa using hdet
        exact (pow_eq_zero_iff (by norm_num)).mp (le_antisymm this (sq_nonneg s12))
      rw [hs12]
      simp [mul_nonneg h22 (sq_nonneg y)]
    · have key : s11 * (s11 * x ^ 2 + 2 * s12 * x * y + s22 * y ^ 2)
          = (s11 * x + s12 * y) ^ 2 + (s11 * s22 - s12 ^ 2) * y ^ 2 := by ring
      have hnonneg : 0 ≤ s11 * (s11 * x ^ 2 + 2 * s12 * x * y + s22 * y ^ 2) := by
        rw [key]
        exact add_nonneg (sq_nonneg _)
          (mul_nonneg (by linarith) (sq_nonneg y))
      exact nonneg_of_mul_nonneg_left (by rwa [mul_comm] at hnonneg) hpos

/-- **The decoupled control fails the sign check by determinant**:
diagonal `1, 1` with off-diagonal `-3/2`. -/
theorem decoupled_sign_fails :
    ¬ ∀ x y : ℝ, 0 ≤ 1 * x ^ 2 + 2 * (-3 / 2) * x * y + 1 * y ^ 2 := by
  rw [two_by_two_psd_iff]
  norm_num

end GppQuotientSchur

end

#print axioms GppQuotientSchur.schur_value_independent
#print axioms GppQuotientSchur.two_by_two_psd_iff
#print axioms GppQuotientSchur.decoupled_sign_fails
