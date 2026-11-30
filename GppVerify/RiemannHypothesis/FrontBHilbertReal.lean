/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements B1 gated by Touchstone, bridge 15e17d43)
-/
import GppVerify.RiemannHypothesis.FrontBDilationForm
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# The real pre-Hilbert space `H_∞ ⊗ ℝ` (analytic layer, stage B1)

`HinfR = ℝ ⊗_ℚ H_∞` carries the `ℝ`-bilinear extension `PhiR` of `Φ` (`LinearMap.BilinForm.baseChange`). Every element
of `HinfR` lives at a finite level, `x = embR n z` with `z ∈ ℝ ⊗_ℚ H_n` (`exists_embR`), where `PhiR` is the weighted
coordinate pairing of the real Smith coordinates `coordR z : ℕ → ℝ` (`PhiR_embR`):

  `Φ_ℝ(ι_n z, ι_n z') = Σ_d (J₂(d)/12) · coordR z d · coordR z' d`.

Consequently `PhiR` is symmetric (`PhiR_comm`) and positive semidefinite (`PhiR_self_nonneg`), and
`PhiR x x = 0` exactly when `x = ι_n z` with every positive real Smith coordinate of `z` zero
(`PhiR_self_eq_zero_iff`): the null space is the Stage A null space tensored with `ℝ`.
-/

open Finset TensorProduct
noncomputable section
namespace GppSmith

/-- The weight `J₂(d)/12` of the Smith coordinate `d`, as a real number. -/
def wt (d : ℕ) : ℝ := ((J2 d : ℚ) : ℝ) / 12

theorem wt_nonneg (d : ℕ) : 0 ≤ wt d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [wt, J2_zero]
  · have h : (0 : ℚ) < J2 d := by exact_mod_cast J2_pos hd
    have : (0 : ℝ) < ((J2 d : ℚ) : ℝ) := by exact_mod_cast h
    unfold wt; positivity

theorem wt_pos {d : ℕ} (hd : 1 ≤ d) : 0 < wt d := by
  have h : (0 : ℚ) < J2 d := by exact_mod_cast J2_pos hd
  have : (0 : ℝ) < ((J2 d : ℚ) : ℝ) := by exact_mod_cast h
  unfold wt; positivity

theorem wt_zero : wt 0 = 0 := by simp [wt, J2_zero]

/-- The real coordinates of a finite Smith vector. -/
def evR : Hfin →ₗ[ℚ] (ℕ → ℝ) where
  toFun y d := (((y : ℕ → ℚ) d : ℚ) : ℝ)
  map_add' y z := by funext d; simp
  map_smul' r y := by funext d; simp [Rat.smul_def]

/-- The real Smith coordinates on `ℝ ⊗_ℚ H_n`. -/
def coordR : ℝ ⊗[ℚ] Hfin →ₗ[ℝ] (ℕ → ℝ) :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℝ _ evR)

@[simp] theorem coordR_tmul (a : ℝ) (y : Hfin) (d : ℕ) :
    coordR (a ⊗ₜ[ℚ] y) d = a * (((y : ℕ → ℚ) d : ℚ) : ℝ) := by
  simp [coordR, evR]

theorem coordR_fin (z : ℝ ⊗[ℚ] Hfin) : ∃ N : ℕ, ∀ d, N < d → coordR z d = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, fun d _ => by simp⟩
  | tmul a y =>
    obtain ⟨N, hN⟩ := y.2
    exact ⟨N, fun d hd => by simp [hN d hd]⟩
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨max N M, fun d hd => ?_⟩
    simp [hN d (lt_of_le_of_lt (le_max_left _ _) hd), hM d (lt_of_le_of_lt (le_max_right _ _) hd)]

theorem supp_finite (z z' : ℝ ⊗[ℚ] Hfin) :
    (Function.support fun d => wt d * coordR z d * coordR z' d).Finite := by
  obtain ⟨N, hN⟩ := coordR_fin z
  refine (Set.finite_Iic N).subset fun d hd => ?_
  by_contra h
  apply hd
  have : N < d := by simpa using h
  simp [hN d this]

/-- The real form on `HinfR = ℝ ⊗_ℚ H_∞`: the base change of `Φ`. -/
abbrev HinfR : Type := ℝ ⊗[ℚ] Hinf

def PhiR : LinearMap.BilinForm ℝ HinfR := LinearMap.BilinForm.baseChange ℝ Phi

/-- The embedding of level `n`, `ℝ ⊗ H_n → ℝ ⊗ H_∞`. -/
def embR (n : DvdIdx) : ℝ ⊗[ℚ] Hfin →ₗ[ℝ] HinfR := LinearMap.baseChange ℝ (emb n)

@[simp] theorem PhiR_tmul (a b : ℝ) (x z : Hinf) :
    PhiR (a ⊗ₜ[ℚ] x) (b ⊗ₜ[ℚ] z) = ((Phi x z : ℚ) : ℝ) * (a * b) := by
  simp [PhiR, Rat.smul_def]

/-- On a single level the real form is the weighted coordinate pairing. -/
theorem PhiR_embR (n : DvdIdx) (z z' : ℝ ⊗[ℚ] Hfin) :
    PhiR (embR n z) (embR n z') = ∑ᶠ d : ℕ, wt d * coordR z d * coordR z' d := by
  induction z using TensorProduct.induction_on generalizing z' with
  | zero => simp
  | tmul a y =>
    induction z' using TensorProduct.induction_on with
    | zero => simp
    | tmul b y' =>
      simp only [embR, LinearMap.baseChange_tmul, PhiR_tmul, Phi_emb_same, coordR_tmul]
      obtain ⟨N, hN, hN'⟩ := exists_bound y y'
      rw [pairF_eq_sum hN]
      rw [finsum_eq_sum_of_support_subset (s := Icc 1 N)]
      · push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [wt]
        push_cast
        ring
      · intro d hd
        rw [Function.mem_support] at hd
        simp only [coe_Icc, Set.mem_Icc]
        by_contra hcon
        apply hd
        by_cases h0 : d = 0
        · subst h0; simp [wt_zero]
        · have : N < d := by omega
          simp [hN d this]
    | add u v hu hv =>
      have h : (fun d => wt d * coordR (a ⊗ₜ[ℚ] y) d * coordR (u + v) d) =
          fun d => wt d * coordR (a ⊗ₜ[ℚ] y) d * coordR u d + wt d * coordR (a ⊗ₜ[ℚ] y) d * coordR v d := by
        funext d; simp only [map_add, Pi.add_apply]; ring
      rw [h, finsum_add_distrib (supp_finite _ u) (supp_finite _ v), map_add, map_add, hu, hv]
  | add u v hu hv =>
    have h : (fun d => wt d * coordR (u + v) d * coordR z' d) =
        fun d => wt d * coordR u d * coordR z' d + wt d * coordR v d * coordR z' d := by
      funext d; simp only [map_add, Pi.add_apply]; ring
    rw [h, finsum_add_distrib (supp_finite u z') (supp_finite v z'), map_add, map_add, LinearMap.add_apply,
      hu z', hv z']

theorem embR_trans {i j : DvdIdx} (h : i ≤ j) (z : ℝ ⊗[ℚ] Hfin) :
    embR j (LinearMap.baseChange ℝ (trans i j h) z) = embR i z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a y => simp [embR, emb_trans]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- **Every element of `HinfR` lives at a finite level.** -/
theorem exists_embR (x : HinfR) : ∃ (n : DvdIdx) (z : ℝ ⊗[ℚ] Hfin), embR n z = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⟨1, one_pos⟩, 0, by simp⟩
  | tmul a y =>
    obtain ⟨i, w, rfl⟩ := exists_emb y
    exact ⟨i, a ⊗ₜ w, by simp [embR]⟩
  | add u v hu hv =>
    obtain ⟨n, z, rfl⟩ := hu
    obtain ⟨m, z', rfl⟩ := hv
    let k : DvdIdx := ⟨n.val * m.val, Nat.mul_pos n.pos m.pos⟩
    have hn : n ≤ k := Dvd.intro _ rfl
    have hm : m ≤ k := Dvd.intro_left _ rfl
    refine ⟨k, LinearMap.baseChange ℝ (trans n k hn) z + LinearMap.baseChange ℝ (trans m k hm) z', ?_⟩
    rw [map_add, embR_trans, embR_trans]

theorem exists_embR₂ (x x' : HinfR) :
    ∃ (n : DvdIdx) (z z' : ℝ ⊗[ℚ] Hfin), embR n z = x ∧ embR n z' = x' := by
  obtain ⟨n, z, rfl⟩ := exists_embR x
  obtain ⟨m, z', rfl⟩ := exists_embR x'
  let k : DvdIdx := ⟨n.val * m.val, Nat.mul_pos n.pos m.pos⟩
  have hn : n ≤ k := Dvd.intro _ rfl
  have hm : m ≤ k := Dvd.intro_left _ rfl
  exact ⟨k, LinearMap.baseChange ℝ (trans n k hn) z, LinearMap.baseChange ℝ (trans m k hm) z',
    embR_trans hn z, embR_trans hm z'⟩

theorem PhiR_comm (x x' : HinfR) : PhiR x x' = PhiR x' x := by
  obtain ⟨n, z, z', rfl, rfl⟩ := exists_embR₂ x x'
  rw [PhiR_embR, PhiR_embR]
  exact finsum_congr fun d => by ring

theorem PhiR_self_nonneg (x : HinfR) : 0 ≤ PhiR x x := by
  obtain ⟨n, z, rfl⟩ := exists_embR x
  rw [PhiR_embR]
  obtain ⟨N, hN⟩ := coordR_fin z
  rw [finsum_eq_sum_of_support_subset (s := range (N + 1))]
  · exact Finset.sum_nonneg fun d _ => by
      have := wt_nonneg d
      nlinarith [mul_nonneg this (sq_nonneg (coordR z d))]
  · intro d hd
    rw [Function.mem_support] at hd
    simp only [coe_range, Set.mem_Iio]
    by_contra hcon
    apply hd
    have : N < d := by omega
    simp [hN d this]

/-- **The null space of `PhiR`.** `Φ_ℝ(x, x) = 0` exactly when `x = ι_n z` with every positive real Smith
coordinate of `z` zero. -/
theorem PhiR_self_eq_zero_iff (x : HinfR) :
    PhiR x x = 0 ↔ ∃ (n : DvdIdx) (z : ℝ ⊗[ℚ] Hfin), embR n z = x ∧ ∀ d, 1 ≤ d → coordR z d = 0 := by
  constructor
  · intro h
    obtain ⟨n, z, rfl⟩ := exists_embR x
    refine ⟨n, z, rfl, ?_⟩
    rw [PhiR_embR] at h
    obtain ⟨N, hN⟩ := coordR_fin z
    rw [finsum_eq_sum_of_support_subset (s := range (N + 1))] at h
    · have hnn : ∀ d ∈ range (N + 1), 0 ≤ wt d * coordR z d * coordR z d := fun d _ => by
        have := wt_nonneg d
        nlinarith [mul_nonneg this (sq_nonneg (coordR z d))]
      intro d hd
      by_cases hdN : d < N + 1
      · have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h d (mem_range.2 hdN)
        have hw := wt_pos hd
        have : wt d * (coordR z d * coordR z d) = 0 := by rw [← mul_assoc]; exact hz
        rcases mul_eq_zero.1 this with h1 | h1
        · exact absurd h1 hw.ne'
        · exact mul_self_eq_zero.1 h1
      · exact hN d (by omega)
    · intro d hd
      rw [Function.mem_support] at hd
      simp only [coe_range, Set.mem_Iio]
      by_contra hcon
      apply hd
      have : N < d := by omega
      simp [hN d this]
  · rintro ⟨n, z, rfl, hz⟩
    rw [PhiR_embR]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [wt_zero]
    · simp [hz d hd]

end GppSmith

#print axioms GppSmith.PhiR_embR
#print axioms GppSmith.exists_embR
#print axioms GppSmith.PhiR_comm
#print axioms GppSmith.PhiR_self_nonneg
#print axioms GppSmith.PhiR_self_eq_zero_iff
