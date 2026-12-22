/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.ScattAdjoint

/-!
# Prime scattering, layer 2: real and imaginary parts, `K_p`, and the Cayley form of `S_p`

With `X_p = Re T_p = (T_p + T_p^*)/2` and `Y_p = Im T_p = (T_p − T_p^*)/(2i)` (commuting, bounded,
self-adjoint, `‖X_p‖ ≤ p^{-1/2}`), put `Q_p = (I − X_p)⁻¹` and `K_p = Q_p Y_p`. Then `K_p` is
bounded and self-adjoint with `‖Q_p‖ ≤ (1 − p^{-1/2})⁻¹`, and `S_p = (I + iK_p)(I − iK_p)⁻¹`
with the inverse `(I − iK_p)⁻¹ = (I − T_p)⁻¹ (I − X_p)` exhibited.
-/

noncomputable section

namespace GppScattCayley

open GppAlphaHalfShift GppCommStabResolvent GppScattAdjoint ContinuousLinearMap

/-- `Re T_p = (T_p + T_p^*)/2`. -/
def X (p : ℕ+) : L2R →L[ℂ] L2R := (1 / 2 : ℂ) • (T p + Ts p)

/-- `Im T_p = (T_p − T_p^*)/(2i)`. -/
def Y (p : ℕ+) : L2R →L[ℂ] L2R := (-Complex.I / 2 : ℂ) • (T p - Ts p)

theorem smul_mul_left' (a : ℂ) (A B : L2R →L[ℂ] L2R) : (a • A) * B = a • (A * B) := by
  refine ContinuousLinearMap.ext fun f => ?_
  simp only [mul_apply_eq_comp, smul_apply]

theorem mul_smul_right' (a : ℂ) (A B : L2R →L[ℂ] L2R) : A * (a • B) = a • (A * B) := by
  refine ContinuousLinearMap.ext fun f => ?_
  simp only [mul_apply_eq_comp, smul_apply, map_smul]

theorem commute_smul {a b : ℂ} {A B : L2R →L[ℂ] L2R} (h : Commute A B) :
    Commute (a • A) (b • B) := by
  show (a • A) * (b • B) = (b • B) * (a • A)
  rw [smul_mul_smul', smul_mul_smul', h.eq, mul_comm]

theorem commute_smul_left {a : ℂ} {A B : L2R →L[ℂ] L2R} (h : Commute A B) :
    Commute (a • A) B := by
  have := commute_smul (a := a) (b := 1) h
  rwa [one_smul] at this

theorem conj_two : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2

theorem adjoint_Ts (p : ℕ+) : ContinuousLinearMap.adjoint (Ts p) = T p := by
  unfold Ts
  exact ContinuousLinearMap.adjoint_adjoint _

theorem X_adjoint (p : ℕ+) : ContinuousLinearMap.adjoint (X p) = X p := by
  unfold X
  have hc : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by simp [conj_two]
  rw [map_smulₛₗ, map_add, adjoint_Ts, show ContinuousLinearMap.adjoint (T p) = Ts p from rfl,
    add_comm, hc]

theorem Y_adjoint (p : ℕ+) : ContinuousLinearMap.adjoint (Y p) = Y p := by
  unfold Y
  rw [map_smulₛₗ, map_sub, adjoint_Ts, show ContinuousLinearMap.adjoint (T p) = Ts p from rfl,
    ← neg_sub (T p) (Ts p), smul_neg, ← neg_smul]
  congr 1
  simp [Complex.conj_I, conj_two]
  ring

theorem T_eq_XY (p : ℕ+) : T p = X p + Complex.I • Y p := by
  unfold X Y
  have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    have := Complex.I_mul_I
    linear_combination (-1 / 2 : ℂ) * this
  rw [smul_smul, hI]
  module

theorem Ts_eq_XY (p : ℕ+) : Ts p = X p - Complex.I • Y p := by
  unfold X Y
  have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    have := Complex.I_mul_I
    linear_combination (-1 / 2 : ℂ) * this
  rw [smul_smul, hI]
  module

theorem XY_comm (p : ℕ+) : Commute (X p) (Y p) := by
  have h1 : Commute (T p + Ts p) (T p) := (Commute.refl _).add_left (T_normal p)
  have h2 : Commute (T p + Ts p) (Ts p) := (T_normal p).symm.add_left (Commute.refl _)
  exact commute_smul (h1.sub_right h2)

theorem norm_X_le (p : ℕ+) : ‖X p‖ ≤ cc p := by
  have hTs : ‖Ts p‖ = ‖T p‖ := LinearIsometryEquiv.norm_map _ _
  unfold X
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [this]
  have h1 := norm_add_le (T p) (Ts p)
  have h2 := norm_T_le p
  have h3 : cc p = ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := rfl
  rw [← h3] at h2
  linarith

theorem cc_lt_one {p : ℕ+} (hp : 1 < (p : ℕ)) : cc p < 1 := by
  have hp' : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast hp
  exact Real.rpow_lt_one_of_one_lt_of_neg hp' (by norm_num)

theorem cc_nonneg (p : ℕ+) : 0 ≤ cc p := Real.rpow_nonneg (posR' p).le _

/-- The geometric inverse `Q = ∑ Z^k` of `I − Z`. -/
def geo (Z : L2R →L[ℂ] L2R) : L2R →L[ℂ] L2R := ∑' k : ℕ, Z ^ k

theorem one_sub_mul_geo {Z : L2R →L[ℂ] L2R} (h : ‖Z‖ < 1) : (1 - Z) * geo Z = 1 :=
  mul_neg_geom_series _ h

theorem geo_mul_one_sub {Z : L2R →L[ℂ] L2R} (h : ‖Z‖ < 1) : geo Z * (1 - Z) = 1 :=
  geom_series_mul_neg _ h

theorem norm_geo_le {Z : L2R →L[ℂ] L2R} {r : ℝ} (hZ : ‖Z‖ ≤ r) (hr : r < 1) :
    ‖geo Z‖ ≤ (1 - r)⁻¹ := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hZ
  have hs : HasSum (fun k : ℕ => Z ^ k) (geo Z) :=
    (summable_geometric_of_norm_lt_one (hZ.trans_lt hr)).hasSum
  refine hs.norm_le_of_bounded (hasSum_geometric_of_lt_one hr0 hr) fun k => ?_
  rcases k with _ | k
  · simp only [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact (norm_pow_le' _ k.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hZ _)

theorem commute_smul_right {b : ℂ} {A B : L2R →L[ℂ] L2R} (h : Commute A B) :
    Commute A (b • B) :=
  (commute_smul_left h.symm).symm

theorem adjoint_one' : ContinuousLinearMap.adjoint (1 : L2R →L[ℂ] L2R) = 1 :=
  (ContinuousLinearMap.star_eq_adjoint (1 : L2R →L[ℂ] L2R)).symm.trans (star_one _)

/-- `Q_p = (I − Re T_p)⁻¹`. -/
def Q (p : ℕ+) : L2R →L[ℂ] L2R := geo (X p)

theorem norm_X_lt_one {p : ℕ+} (hp : 1 < (p : ℕ)) : ‖X p‖ < 1 :=
  (norm_X_le p).trans_lt (cc_lt_one hp)

/-- `‖(I − Re T_p)⁻¹‖ ≤ (1 − p^{-1/2})⁻¹`. -/
theorem norm_Q_le {p : ℕ+} (hp : 1 < (p : ℕ)) : ‖Q p‖ ≤ (1 - cc p)⁻¹ :=
  norm_geo_le (norm_X_le p) (cc_lt_one hp)

theorem Q_mul {p : ℕ+} (hp : 1 < (p : ℕ)) : Q p * (1 - X p) = 1 :=
  geo_mul_one_sub (norm_X_lt_one hp)

theorem mul_Q {p : ℕ+} (hp : 1 < (p : ℕ)) : (1 - X p) * Q p = 1 :=
  one_sub_mul_geo (norm_X_lt_one hp)

theorem Q_adjoint {p : ℕ+} (hp : 1 < (p : ℕ)) : ContinuousLinearMap.adjoint (Q p) = Q p := by
  have h := congrArg ContinuousLinearMap.adjoint (mul_Q hp)
  rw [adjoint_mul', adjoint_one_sub, X_adjoint, adjoint_one'] at h
  calc ContinuousLinearMap.adjoint (Q p)
      = ContinuousLinearMap.adjoint (Q p) * ((1 - X p) * Q p) := by rw [mul_Q hp, mul_one]
    _ = (ContinuousLinearMap.adjoint (Q p) * (1 - X p)) * Q p := by rw [mul_assoc]
    _ = Q p := by rw [h, one_mul]

theorem Q_Y_comm {p : ℕ+} (hp : 1 < (p : ℕ)) : Commute (Q p) (Y p) := by
  have huv : (1 - X p) * Y p = Y p * (1 - X p) :=
    (((Commute.one_left (Y p)).sub_left (XY_comm p))).eq
  exact inv_comm huv (Q_mul hp) (mul_Q hp)

/-- `K_p = (I − Re T_p)⁻¹ Im T_p`. -/
def K (p : ℕ+) : L2R →L[ℂ] L2R := Q p * Y p

/-- **`K_p` is self-adjoint.** -/
theorem K_adjoint {p : ℕ+} (hp : 1 < (p : ℕ)) : ContinuousLinearMap.adjoint (K p) = K p := by
  unfold K
  rw [adjoint_mul', Y_adjoint, Q_adjoint hp]
  exact (Q_Y_comm hp).eq.symm

theorem K_isSelfAdjoint {p : ℕ+} (hp : 1 < (p : ℕ)) : IsSelfAdjoint (K p) := by
  show star (K p) = K p
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact K_adjoint hp

theorem X_Ts_comm (p : ℕ+) : Commute (X p) (Ts p) :=
  commute_smul_left ((T_normal p).symm.add_left (Commute.refl _))

theorem R_X_comm {p : ℕ+} (hp : 1 < (p : ℕ)) : Commute (R p) (X p) :=
  commute_smul_right ((R_comm_T hp).add_right (R_Ts_comm hp))

theorem Q_R_comm {p : ℕ+} (hp : 1 < (p : ℕ)) : Commute (Q p) (R p) := by
  have huv : (1 - X p) * R p = R p * (1 - X p) :=
    ((Commute.one_left (R p)).sub_left (R_X_comm hp).symm).eq
  exact inv_comm huv (Q_mul hp) (mul_Q hp)

theorem Q_Ts_comm {p : ℕ+} (hp : 1 < (p : ℕ)) : Commute (Q p) (Ts p) := by
  have huv : (1 - X p) * Ts p = Ts p * (1 - X p) :=
    ((Commute.one_left (Ts p)).sub_left (X_Ts_comm p)).eq
  exact inv_comm huv (Q_mul hp) (mul_Q hp)

theorem one_sub_X_mul_one_sub_iK {p : ℕ+} (hp : 1 < (p : ℕ)) :
    (1 - X p) * (1 - Complex.I • K p) = 1 - T p := by
  rw [mul_sub, mul_one, mul_smul_right', K, ← mul_assoc, mul_Q hp, one_mul, T_eq_XY p]
  abel

theorem one_sub_X_mul_one_add_iK {p : ℕ+} (hp : 1 < (p : ℕ)) :
    (1 - X p) * (1 + Complex.I • K p) = 1 - Ts p := by
  rw [mul_add, mul_one, mul_smul_right', K, ← mul_assoc, mul_Q hp, one_mul]
  rw [Ts_eq_XY p]
  abel

theorem one_sub_iK {p : ℕ+} (hp : 1 < (p : ℕ)) : 1 - Complex.I • K p = Q p * (1 - T p) := by
  rw [← one_sub_X_mul_one_sub_iK hp, ← mul_assoc, Q_mul hp, one_mul]

theorem one_add_iK {p : ℕ+} (hp : 1 < (p : ℕ)) : 1 + Complex.I • K p = Q p * (1 - Ts p) := by
  rw [← one_sub_X_mul_one_add_iK hp, ← mul_assoc, Q_mul hp, one_mul]

/-- `(I − iK_p)⁻¹ = (I − T_p)⁻¹ (I − Re T_p)`. -/
def Cinv (p : ℕ+) : L2R →L[ℂ] L2R := R p * (1 - X p)

theorem one_sub_iK_mul_Cinv {p : ℕ+} (hp : 1 < (p : ℕ)) :
    (1 - Complex.I • K p) * Cinv p = 1 := by
  rw [one_sub_iK hp, Cinv, mul_assoc, ← mul_assoc (1 - T p), mul_R hp, one_mul, Q_mul hp]

theorem Cinv_mul_one_sub_iK {p : ℕ+} (hp : 1 < (p : ℕ)) :
    Cinv p * (1 - Complex.I • K p) = 1 := by
  rw [one_sub_iK hp, Cinv, mul_assoc, ← mul_assoc (1 - X p), mul_Q hp, one_mul, R_mul hp]

/-- **Cayley form.** `S_p = (I + iK_p)(I − iK_p)⁻¹`, with `(I − iK_p)⁻¹ = Cinv_p`. -/
theorem S_cayley {p : ℕ+} (hp : 1 < (p : ℕ)) : S p = (1 + Complex.I • K p) * Cinv p := by
  have hQT : Q p * (1 - Ts p) = (1 - Ts p) * Q p := by
    rw [mul_sub, sub_mul, mul_one, one_mul, (Q_Ts_comm hp).eq]
  rw [one_add_iK hp, Cinv, hQT, S]
  symm
  calc (1 - Ts p) * Q p * (R p * (1 - X p)) = (1 - Ts p) * ((Q p * R p) * (1 - X p)) := by
        simp only [mul_assoc]
    _ = (1 - Ts p) * ((R p * Q p) * (1 - X p)) := by rw [(Q_R_comm hp).eq]
    _ = (1 - Ts p) * R p * (Q p * (1 - X p)) := by simp only [mul_assoc]
    _ = (1 - Ts p) * R p := by rw [Q_mul hp, mul_one]

end GppScattCayley
