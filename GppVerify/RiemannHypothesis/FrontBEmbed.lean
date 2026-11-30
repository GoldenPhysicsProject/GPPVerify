/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements B3 gated by Touchstone, bridge 15e17d43)
-/
import GppVerify.RiemannHypothesis.FrontBHilbertK
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The level-one embedding `ℓ²(ℕ₊) ↪ K` (analytic layer, stage B3)

The Smith unit vectors `e_d ∈ H` (`d ≥ 1`) give, at level one, the vectors `u_d = eK(ι_1(e_d))/√(J₂(d)/12)` of `K`.
They are orthonormal (`inner_u`), so `OrthogonalFamily.linearIsometry` gives a linear isometry
`iotaK : ℓ²(ℕ₊) →ₗᵢ[ℝ] K` (the coefficient of `u_d` is the Smith coordinate scaled by `√(J₂(d)/12)`).
Its range is the closure of `incl(H ⊗ ℝ)` in `K` (`range_iotaK`).
-/

open Finset TensorProduct
noncomputable section
namespace GppSmith

/-- The Smith unit vector `e_d ∈ H`. -/
def unitH (d : ℕ) : Hfin :=
  ⟨Pi.single d 1, ⟨d, fun e he => by simp [ne_of_gt he]⟩⟩

theorem unitH_apply (d e : ℕ) : ((unitH d : Hfin) : ℕ → ℚ) e = if e = d then 1 else 0 := by
  simp [unitH, Pi.single_apply]

theorem coordR_unit (a : ℝ) (d e : ℕ) : coordR (a ⊗ₜ[ℚ] unitH d) e = if e = d then a else 0 := by
  rw [coordR_tmul, unitH_apply]
  split_ifs <;> simp

/-- The Gram matrix of the level-one unit vectors. -/
theorem PhiR_unit (a b : ℝ) (d d' : ℕ) :
    PhiR (embR idx1 (a ⊗ₜ[ℚ] unitH d)) (embR idx1 (b ⊗ₜ[ℚ] unitH d')) =
      if d = d' then wt d * (a * b) else 0 := by
  rw [PhiR_embR]
  by_cases h : d = d'
  · subst h
    rw [if_pos rfl, finsum_eq_single _ d]
    · simp only [coordR_unit, if_true]; ring
    · intro e he
      simp only [coordR_unit, if_neg he]; ring
  · rw [if_neg h]
    refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
    by_cases he : e = d
    · subst he; simp only [coordR_unit, if_true, if_neg h]; ring
    · simp only [coordR_unit, if_neg he]; ring

theorem wt_pnat_pos (d : ℕ+) : 0 < wt d := wt_pos d.pos

/-- The orthonormal vectors `u_d = eK(ι_1(e_d)) / √(J₂(d)/12)` of `K`, `d ≥ 1`. -/
def uK (d : ℕ+) : K := eK (embR idx1 ((1 / Real.sqrt (wt d)) ⊗ₜ[ℚ] unitH d))

theorem inner_uK (d d' : ℕ+) : inner ℝ (uK d) (uK d') = if d = d' then 1 else 0 := by
  rw [uK, uK, inner_eK, PhiR_unit]
  by_cases h : d = d'
  · subst h
    rw [if_pos rfl, if_pos rfl]
    have hw := wt_pnat_pos d
    have hs : 0 < Real.sqrt (wt d) := Real.sqrt_pos.2 hw
    have : Real.sqrt (wt d) * Real.sqrt (wt d) = wt d := Real.mul_self_sqrt hw.le
    field_simp
    nlinarith [this]
  · rw [if_neg (fun h' => h (PNat.coe_injective h')), if_neg h]

theorem norm_uK (d : ℕ+) : ‖uK d‖ = 1 := by
  have h := inner_uK d d
  rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (uK d)]

/-- The isometric line `ℝ ↪ K`, `t ↦ t · u_d`. -/
def Vk (d : ℕ+) : ℝ →ₗᵢ[ℝ] K where
  toFun t := t • uK d
  map_add' a b := add_smul a b _
  map_smul' c t := by simp [mul_smul]
  norm_map' t := by simp [norm_smul, norm_uK]

theorem Vk_orth : OrthogonalFamily ℝ (fun _ : ℕ+ => ℝ) Vk := by
  intro i j hij v w
  show inner ℝ (v • uK i) (w • uK j) = 0
  rw [real_inner_smul_left, real_inner_smul_right, inner_uK, if_neg hij]; ring

/-- **The embedding `ℓ²(ℕ₊) ↪ K`** at level one. -/
def iotaK : lp (fun _ : ℕ+ => ℝ) 2 →ₗᵢ[ℝ] K := Vk_orth.linearIsometry

theorem iotaK_single (d : ℕ+) (t : ℝ) : iotaK (lp.single 2 d t) = t • uK d :=
  Vk_orth.linearIsometry_apply_single t

theorem eK_embR_unit_zero (a : ℝ) : eK (embR idx1 (a ⊗ₜ[ℚ] unitH 0)) = 0 := by
  have h : ‖eK (embR idx1 (a ⊗ₜ[ℚ] unitH 0))‖ ^ 2 = 0 := by
    rw [norm_eK_sq, PhiR_unit]; simp [wt_zero]
  exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h)

theorem eK_embR_unit (a : ℝ) (d : ℕ+) :
    eK (embR idx1 (a ⊗ₜ[ℚ] unitH d)) = (a * Real.sqrt (wt d)) • uK d := by
  have hw := wt_pnat_pos d
  have hs : 0 < Real.sqrt (wt d) := Real.sqrt_pos.2 hw
  rw [uK, ← map_smul, ← map_smul]
  congr 2
  rw [smul_tmul', smul_eq_mul]
  congr 1
  field_simp

theorem Hfin_decomp (y : Hfin) : ∃ N : ℕ, y = ∑ d ∈ range (N + 1), ((y : ℕ → ℚ) d) • unitH d := by
  obtain ⟨N, hN⟩ := y.2
  refine ⟨N, Subtype.ext (funext fun e => ?_)⟩
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, unitH_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases he : e ≤ N
  · rw [Finset.sum_ite_eq (range (N + 1)) e (fun d => (y : ℕ → ℚ) d), if_pos (mem_range.2 (by omega))]
  · rw [Finset.sum_ite_eq (range (N + 1)) e (fun d => (y : ℕ → ℚ) d), if_neg (by simpa using he),
      hN e (by omega)]

theorem eK_embR_mem (z : ℝ ⊗[ℚ] Hfin) :
    eK (embR idx1 z) ∈ ⨆ d : ℕ+, LinearMap.range (Vk d).toLinearMap := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add]; exact add_mem hu hv
  | tmul a y =>
    obtain ⟨N, hy⟩ := Hfin_decomp y
    rw [hy, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun d _ => ?_
    rw [← TensorProduct.smul_tmul, Rat.smul_def]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [eK_embR_unit_zero]; exact zero_mem _
    · have h := eK_embR_unit (((((y : ℕ → ℚ) d : ℚ) : ℝ) * a)) ⟨d, hd⟩
      simp only [PNat.mk_coe] at h
      rw [h]
      exact Submodule.mem_iSup_of_mem ⟨d, hd⟩ ⟨_, rfl⟩

theorem range_iotaK :
    LinearMap.range iotaK.toLinearMap = (LinearMap.range (eK ∘ₗ embR idx1)).topologicalClosure := by
  rw [iotaK, Vk_orth.range_linearIsometry]
  congr 1
  apply le_antisymm
  · refine iSup_le fun d => ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨t • ((1 / Real.sqrt (wt d)) ⊗ₜ[ℚ] unitH d), by simp [uK, Vk]⟩
  · rintro _ ⟨z, rfl⟩
    exact eK_embR_mem z

theorem J2_one : J2 1 = 1 := by simp [J2]

theorem wt_one : wt 1 = 1 / 12 := by simp [wt, J2_one]

/-- The level-two index. -/
def idx2 : DvdIdx := ⟨2, two_pos⟩

theorem idx1_le_idx2 : idx1 ≤ idx2 := by
  show (1 : ℕ) ∣ 2
  exact one_dvd 2

/-- **The witness `[(2, e_1)] ∈ K`.** -/
def xK : K := eK (embR idx2 ((1 : ℝ) ⊗ₜ[ℚ] unitH 1))

theorem coordR_unit_self (a : ℝ) (d : ℕ) : coordR (a ⊗ₜ[ℚ] unitH d) d = a := by
  rw [coordR_unit, if_pos rfl]

theorem coordR_unit_ne (a : ℝ) {d e : ℕ} (h : e ≠ d) : coordR (a ⊗ₜ[ℚ] unitH d) e = 0 := by
  rw [coordR_unit, if_neg h]

theorem norm_xK_sq : ‖xK‖ ^ 2 = 1 / 12 := by
  rw [xK, norm_eK_sq, PhiR_embR, finsum_eq_single _ 1]
  · rw [coordR_unit_self, wt_one]; ring
  · intro e he
    rw [coordR_unit_ne _ he]; ring

theorem inner_xK_uK (d : ℕ+) :
    inner ℝ xK (uK d) = if d = 1 then Real.sqrt (1 / 12) / 2 else 0 := by
  have h2 : embR idx1 ((1 / Real.sqrt (wt d)) ⊗ₜ[ℚ] unitH d) =
      embR idx2 ((1 / Real.sqrt (wt d)) ⊗ₜ[ℚ] trans idx1 idx2 idx1_le_idx2 (unitH d)) := by
    rw [← embR_trans idx1_le_idx2]; simp
  rw [xK, uK, inner_eK, h2, PhiR_embR, finsum_eq_single _ 1]
  · rw [coordR_unit_self, wt_one, coordR_tmul]
    have hdil : (((trans idx1 idx2 idx1_le_idx2 (unitH d) : Hfin) : ℕ → ℚ) 1) =
        (1 / 2 : ℚ) * ((unitH d : Hfin) : ℕ → ℚ) 1 := by
      show smithDil (idx2.val / idx1.val) ((unitH d : Hfin) : ℕ → ℚ) 1 = _
      have : (idx2.val / idx1.val) = 2 := rfl
      rw [this, smithDil]
      simp
    rw [hdil, unitH_apply]
    by_cases hd : d = 1
    · subst hd
      have hw : wt (((1 : ℕ+) : ℕ)) = 1 / 12 := wt_one
      have hs : 0 < Real.sqrt (1 / 12 : ℝ) := Real.sqrt_pos.2 (by norm_num)
      have hss : Real.sqrt (1 / 12 : ℝ) * Real.sqrt (1 / 12 : ℝ) = 1 / 12 := Real.mul_self_sqrt (by norm_num)
      rw [if_pos rfl, hw]
      simp only [PNat.one_coe, if_true]
      push_cast
      field_simp
      nlinarith [hss]
    · have : (1 : ℕ) ≠ (d : ℕ) := fun h => hd (PNat.coe_injective h.symm)
      rw [if_neg hd, if_neg this]
      simp
  · intro e he
    rw [coordR_unit_ne _ he]; ring

/-- The coefficient of `u_1` in `[(2, e_1)]`. -/
def cK : ℝ := Real.sqrt (1 / 12) / 2

theorem cK_sq : cK ^ 2 = 1 / 48 := by
  unfold cK
  have : Real.sqrt (1 / 12 : ℝ) ^ 2 = 1 / 12 := Real.sq_sqrt (by norm_num)
  rw [div_pow, this]; norm_num

/-- The part of `[(2, e_1)]` orthogonal to the range of `iotaK`. -/
def rK : K := xK - cK • uK 1

theorem inner_rK_uK (d : ℕ+) : inner ℝ rK (uK d) = 0 := by
  rw [rK, inner_sub_left, real_inner_smul_left, inner_xK_uK, inner_uK]
  by_cases hd : d = 1
  · subst hd; simp [cK]
  · rw [if_neg hd, if_neg (Ne.symm hd)]; simp

theorem inner_rK_iotaK (f : lp (fun _ : ℕ+ => ℝ) 2) : inner ℝ rK (iotaK f) = 0 := by
  have h := (innerSL ℝ rK).hasSum (Vk_orth.hasSum_linearIsometry f)
  have h0 : ∀ i : ℕ+, (innerSL ℝ rK) (Vk i (f i)) = 0 := fun i => by
    show inner ℝ rK ((f i) • uK i) = 0
    rw [real_inner_smul_right, inner_rK_uK]; ring
  have h1 : (fun i : ℕ+ => (innerSL ℝ rK) (Vk i (f i))) = fun _ => 0 := funext h0
  rw [h1] at h
  exact (hasSum_zero.unique h).symm

theorem norm_rK_sq : ‖rK‖ ^ 2 = 1 / 16 := by
  have h1 : inner ℝ xK (uK 1) = cK := by rw [inner_xK_uK, if_pos rfl]; rfl
  rw [rK, norm_sub_sq_real, real_inner_smul_right, h1, norm_smul, mul_pow, norm_uK, norm_xK_sq,
    Real.norm_eq_abs, sq_abs, cK_sq]
  have h2 : cK * cK = 1 / 48 := by rw [← sq]; exact cK_sq
  rw [h2]; norm_num

/-- **The distance from `[(2, e_1)]` to the range of `iotaK` is `1/4`, attained.** -/
theorem dist_xK_ge (f : lp (fun _ : ℕ+ => ℝ) 2) : 1 / 16 ≤ ‖xK - iotaK f‖ ^ 2 := by
  have hdec : xK - iotaK f = rK + (cK • uK 1 - iotaK f) := by rw [rK]; abel
  have horth : inner ℝ rK (cK • uK 1 - iotaK f) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, inner_rK_uK, inner_rK_iotaK]; ring
  rw [hdec, norm_add_sq_real, horth, norm_rK_sq]
  nlinarith [sq_nonneg ‖cK • uK 1 - iotaK f‖]

theorem dist_xK_attained : ‖xK - iotaK (lp.single 2 1 cK)‖ ^ 2 = 1 / 16 := by
  rw [iotaK_single]
  exact norm_rK_sq

/-- **`K` is strictly larger than the closure of `incl(H ⊗ ℝ)`:** `[(2, e_1)]` is not in the range of `iotaK`. -/
theorem xK_not_mem_range : xK ∉ LinearMap.range iotaK.toLinearMap := by
  rintro ⟨f, hf⟩
  have := dist_xK_ge f
  have h0 : xK - iotaK f = 0 := by rw [← hf]; simp
  rw [h0] at this
  norm_num at this

#print axioms GppSmith.dist_xK_ge
#print axioms GppSmith.dist_xK_attained
#print axioms GppSmith.xK_not_mem_range
#print axioms GppSmith.inner_uK
end GppSmith
