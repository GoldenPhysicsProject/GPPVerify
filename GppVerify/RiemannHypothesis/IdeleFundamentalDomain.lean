/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.IdeleQ

/-!
# `ℝ₊ × ∏ℤ_p^×` is a strict fundamental domain for `ℚˣ` in the idèles of `ℚ`

`fundDom = {x ∈ ℝˣ | x > 0} × ∏_p ℤ_p^× ⊆ 𝔸ˣ` (as `Idele = ℝˣ × Afˣ`). Every idèle is `diag q · d` with `q ∈ ℚˣ`,
`d ∈ fundDom`, and `q` is unique (class number one for `ℚ`).

* `fundDomSub`: `fundDom` as a subgroup of the idèles.
* `unitEmbedding_mem_units_iff`: `q ∈ ℚˣ` is a unit at every finite place iff `q = ±1`.
* `diag_mem_fundDom_iff`: `diag q ∈ fundDom ↔ q = 1`.
* **`exists_diag_mul_fundDom`**: every idèle is `diag q · d` with `d ∈ fundDom`.
* **`existsUnique_diag_mul_fundDom`**: `q` is unique.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Rat.HeightOneSpectrum

namespace GppIdeleQ

/-- The positive real idèles times the unit finite idèles, as a subgroup of the idèles. -/
def fundDomSub : Subgroup Idele where
  carrier := {x : ℝˣ | 0 < (x : ℝ)} ×ˢ (unitBall.units : Set Afˣ)
  mul_mem' {a b} ha hb := ⟨by simpa using mul_pos ha.1 hb.1, mul_mem ha.2 hb.2⟩
  one_mem' := ⟨by simp, one_mem _⟩
  inv_mem' {a} ha := ⟨by simpa using ha.1, inv_mem ha.2⟩

/-- The set `fundDomSub` as a set of idèles. -/
def fundDom : Set Idele := (fundDomSub : Set Idele)

theorem mem_fundDom {x : Idele} : x ∈ fundDom ↔ 0 < (x.1 : ℝ) ∧ x.2 ∈ unitBall.units := Iff.rfl

/-- A rational unit is a unit at every finite place iff it is `±1`. -/
theorem unitEmbedding_mem_units_iff (q : ℚˣ) :
    FiniteAdeleRing.unitEmbedding ℤ ℚ q ∈ unitBall.units ↔ (q : ℚ) = 1 ∨ (q : ℚ) = -1 := by
  constructor
  · intro h
    refine eq_one_or_neg_one _ fun w => ?_
    have := lnorm_of_mem_units h w
    rwa [unitEmbedding_apply, lnorm_algebraMap] at this
  · intro h
    refine mem_units_of_lnorm fun w => ?_
    rw [unitEmbedding_apply, lnorm_algebraMap]
    rcases h with h | h <;> simp [h]

theorem diag_mem_fundDom_iff (q : ℚˣ) : diag q ∈ fundDom ↔ q = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hpos : (0 : ℝ) < ((q : ℚ) : ℝ) := by simpa [diag] using h1
    have hq : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hpos
    have h3 : FiniteAdeleRing.unitEmbedding ℤ ℚ q ∈ unitBall.units := h2
    rcases (unitEmbedding_mem_units_iff q).1 h3 with h | h
    · exact Units.ext h
    · rw [h] at hq; norm_num at hq
  · rintro rfl
    rw [map_one]
    exact fundDomSub.one_mem

/-- **Existence:** every idèle is a rational unit times an element of `ℝ₊ × ∏ℤ_p^×`. -/
theorem exists_diag_mul_fundDom (a : Idele) : ∃ q : ℚˣ, ∃ d ∈ fundDom, a = diag q * d := by
  obtain ⟨r0, hr0, hn⟩ := exists_rat_norm a.2
  have hr : (a.1 : ℝ) ≠ 0 := a.1.ne_zero
  set σ : ℚ := if 0 < (a.1 : ℝ) then 1 else -1 with hσ
  have hσ1 : σ = 1 ∨ σ = -1 := by by_cases h : 0 < (a.1 : ℝ) <;> simp [hσ, h]
  have hq0 : σ * r0 ≠ 0 := by rcases hσ1 with h | h <;> simp [h, hr0.ne']
  set q : ℚˣ := Units.mk0 (σ * r0) hq0 with hqdef
  have hq : ((q : ℚ)) = σ * r0 := rfl
  have hqn : ∀ w, ‖((q : ℚ) : ℚ_[pr w])‖ = ‖(r0 : ℚ_[pr w])‖ := by
    intro w
    rw [hq]
    rcases hσ1 with h | h <;> simp [h]
  set u : Afˣ := a.2 * (FiniteAdeleRing.unitEmbedding ℤ ℚ q)⁻¹ with hu_def
  have hu : ∀ w, lnorm w ((u : Af) w) = 1 := by
    intro w
    rw [show (u : Af) w = (a.2 : Af) w * (((FiniteAdeleRing.unitEmbedding ℤ ℚ q)⁻¹ : Afˣ) : Af) w
      from rfl, ← map_inv, unitEmbedding_apply, lnorm_mul, lnorm_algebraMap, ← hn w,
      Units.val_inv_eq_inv_val, Rat.cast_inv, norm_inv, hqn w]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.2 (Rat.cast_ne_zero.2 hr0.ne'))
  refine ⟨q, ((diag q).1⁻¹ * a.1, u), ⟨?_, mem_units_of_lnorm hu⟩, ?_⟩
  · show 0 < (((diag q).1⁻¹ * a.1 : ℝˣ) : ℝ)
    simp only [diag, MonoidHom.prod_apply, Units.val_mul, Units.coe_map_inv]
    simp only [MonoidHom.coe_coe, Rat.coe_castHom]
    have hqR : ((q : ℚ) : ℝ) = (σ : ℝ) * (r0 : ℝ) := by rw [hq]; push_cast; rfl
    have hr0R : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast hr0
    rw [Units.val_inv_eq_inv_val, Rat.cast_inv, hqR]
    by_cases h : 0 < (a.1 : ℝ)
    · have : σ = 1 := by simp [hσ, h]
      rw [this]
      simpa using mul_pos (inv_pos.2 hr0R) h
    · have h' : (a.1 : ℝ) < 0 := lt_of_le_of_ne (not_lt.1 h) hr
      have : σ = -1 := by simp [hσ, h]
      rw [this]
      have h2 : (((-1 : ℚ) : ℝ) * (r0 : ℝ))⁻¹ * (a.1 : ℝ) = ((r0 : ℝ))⁻¹ * (-(a.1 : ℝ)) := by
        push_cast; field_simp
      rw [h2]
      exact mul_pos (inv_pos.2 hr0R) (by linarith)
  · ext
    · simp
    · simp [u, diag]

/-- **Uniqueness:** the rational factor is unique. -/
theorem diag_eq_of_mul_mem_fundDom {q q' : ℚˣ} {d d' : Idele} (hd : d ∈ fundDom) (hd' : d' ∈ fundDom)
    (h : diag q * d = diag q' * d') : q = q' := by
  have h1 : diag q / diag q' = d' / d :=
    div_eq_div_iff_mul_eq_mul.2 (by rw [h, mul_comm])
  have h2 : diag (q / q') ∈ fundDom := by
    rw [map_div, h1]
    exact div_mem hd' hd
  have h3 : q / q' = 1 := (diag_mem_fundDom_iff _).1 h2
  exact div_eq_one.1 h3

/-- **`ℝ₊ × ∏ℤ_p^×` is a strict fundamental domain for `ℚˣ`:** every idèle is `diag q · d` for a unique
`q ∈ ℚˣ` and a `d ∈ fundDom` (class number one for `ℚ`). -/
theorem existsUnique_diag_mul_fundDom (a : Idele) :
    ∃! q : ℚˣ, ∃ d ∈ fundDom, a = diag q * d := by
  obtain ⟨q, d, hd, h⟩ := exists_diag_mul_fundDom a
  refine ⟨q, ⟨d, hd, h⟩, ?_⟩
  rintro q' ⟨d', hd', h'⟩
  exact (diag_eq_of_mul_mem_fundDom hd hd' (h.symm.trans h')).symm

end GppIdeleQ

#print axioms GppIdeleQ.unitEmbedding_mem_units_iff
#print axioms GppIdeleQ.diag_mem_fundDom_iff
#print axioms GppIdeleQ.exists_diag_mul_fundDom
#print axioms GppIdeleQ.existsUnique_diag_mul_fundDom
