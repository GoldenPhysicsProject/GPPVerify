/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.CommStabResolvent

/-!
# Prime scattering, layer 1: `T_p^*`, normality, and the unitary `S_p`

On `L²(ℝ)` the prime spread `T_p = T_{p,1/2}` is `p^{-1/2}` times the translation by `log p`.
Translations are unitary, so `T_p^* = p^{-1/2} τ_{-log p}` and `T_p` is normal:
`T_p^* T_p = T_p T_p^* = p⁻¹ I`. All of `T_p`, `T_q^*` commute with each other.

For a prime `p` put `S_p = (I − T_p^*)(I − T_p)⁻¹`. This module proves that `S_p` is unitary and
that `S_p (I − T_p^*)⁻¹ = (I − T_p)⁻¹`, with the inverses `R_p = (I − T_p)⁻¹` of `CommStabResolvent`
and `R_p^* = ((I − T_p)⁻¹)^*`.
-/

noncomputable section

namespace GppScattAdjoint

open MeasureTheory GppAlphaHalfShift GppCommStabResolvent ContinuousLinearMap

/-- Translation as a continuous linear map. -/
def sh (a : ℝ) : L2R →L[ℂ] L2R := (shift a).toContinuousLinearMap

theorem sh_apply (a : ℝ) (f : L2R) : sh a f = shift a f := rfl

theorem sh_mul (a b : ℝ) : sh a * sh b = sh (a + b) := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [mul_apply_eq_comp]
  exact shift_shift a b f

theorem smul_mul_smul' (c d : ℂ) (X Y : L2R →L[ℂ] L2R) :
    (c • X) * (d • Y) = (c * d) • (X * Y) := by
  refine ContinuousLinearMap.ext fun f => ?_
  simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul]
  rw [mul_comm]

theorem sh_zero : sh 0 = 1 := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [sh_apply, shift_zero, one_apply_eq_self]

theorem sh_comm (a b : ℝ) : Commute (sh a) (sh b) := by
  show sh a * sh b = sh b * sh a
  rw [sh_mul, sh_mul, add_comm]

/-- Translation by `a` is unitary with inverse translation by `-a`: its adjoint is `sh (-a)`. -/
theorem adjoint_sh (a : ℝ) : ContinuousLinearMap.adjoint (sh a) = sh (-a) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have hy : shift (-a) (shift a y) = y := by rw [shift_shift, neg_add_cancel, shift_zero]
  rw [sh_apply, sh_apply]
  calc inner ℂ (shift (-a) x) y = inner ℂ (shift (-a) x) (shift (-a) (shift a y)) := by rw [hy]
    _ = inner ℂ x (shift a y) := (shift (-a)).inner_map_map x _

/-- The scalar `p^{-1/2}`. -/
def cc (p : ℕ+) : ℝ := ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))

theorem T_eq (p : ℕ+) : T p = (cc p : ℂ) • sh (lg p) := rfl

/-- `T_p^*`. -/
def Ts (p : ℕ+) : L2R →L[ℂ] L2R := ContinuousLinearMap.adjoint (T p)

theorem Ts_eq (p : ℕ+) : Ts p = (cc p : ℂ) • sh (-lg p) := by
  unfold Ts
  rw [T_eq, map_smulₛₗ, adjoint_sh, Complex.conj_ofReal]

theorem cc_mul_cc (p : ℕ+) : cc p * cc p = (((p : ℕ) : ℝ))⁻¹ := by
  unfold cc
  rw [← Real.rpow_add (posR' p)]
  norm_num [Real.rpow_neg_one]

/-- `T_p^* T_p = p⁻¹ I`. -/
theorem Ts_mul_T (p : ℕ+) : Ts p * T p = ((((p : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : L2R →L[ℂ] L2R) := by
  rw [Ts_eq, T_eq, smul_mul_smul', sh_mul, neg_add_cancel, sh_zero, ← Complex.ofReal_mul,
    cc_mul_cc]

/-- `T_p T_p^* = p⁻¹ I`. -/
theorem T_mul_Ts (p : ℕ+) : T p * Ts p = ((((p : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : L2R →L[ℂ] L2R) := by
  rw [Ts_eq, T_eq, smul_mul_smul', sh_mul, add_neg_cancel, sh_zero, ← Complex.ofReal_mul,
    cc_mul_cc]

/-- `T_p` is normal. -/
theorem T_normal (p : ℕ+) : Commute (Ts p) (T p) := by
  show Ts p * T p = T p * Ts p
  rw [Ts_mul_T, T_mul_Ts]

theorem T_Ts_comm (p q : ℕ+) : Commute (T p) (Ts q) := by
  show T p * Ts q = Ts q * T p
  rw [T_eq, Ts_eq, smul_mul_smul', smul_mul_smul', mul_comm, (sh_comm _ _).eq]

theorem Ts_comm (p q : ℕ+) : Commute (Ts p) (Ts q) := by
  show Ts p * Ts q = Ts q * Ts p
  rw [Ts_eq, Ts_eq, smul_mul_smul', smul_mul_smul', mul_comm, (sh_comm _ _).eq]

/-- Abstract: if `u v = v u`, `r` inverts `u`, `s` inverts `v`, then `(s u)` and `(v r)` are
mutually inverse. -/
theorem inverse_pair {B : Type*} [Ring B] {u v r s : B} (huv : u * v = v * u)
    (hru : r * u = 1) (hur : u * r = 1) (hsv : s * v = 1) (hvs : v * s = 1) :
    (s * u) * (v * r) = 1 ∧ (v * r) * (s * u) = 1 := by
  constructor
  · calc s * u * (v * r) = s * (u * v) * r := by simp only [mul_assoc]
      _ = s * (v * u) * r := by rw [huv]
      _ = (s * v) * (u * r) := by simp only [mul_assoc]
      _ = 1 := by rw [hsv, hur, one_mul]
  · have hrv : r * v = v * r := by
      calc r * v = r * v * (u * r) := by rw [hur, mul_one]
        _ = r * (v * u) * r := by simp only [mul_assoc]
        _ = r * (u * v) * r := by rw [huv]
        _ = (r * u) * v * r := by simp only [mul_assoc]
        _ = v * r := by rw [hru, one_mul]
    calc v * r * (s * u) = r * v * (s * u) := by rw [hrv]
      _ = r * (v * s) * u := by simp only [mul_assoc]
      _ = 1 := by rw [hvs, mul_one, hru]

/-- `R_p^* = ((I − T_p)⁻¹)^*`. -/
def Rs (p : ℕ+) : L2R →L[ℂ] L2R := ContinuousLinearMap.adjoint (R p)

/-- The scattering operator `S_p = (I − T_p^*)(I − T_p)⁻¹`. -/
def S (p : ℕ+) : L2R →L[ℂ] L2R := (1 - Ts p) * R p

theorem adjoint_one_sub (X : L2R →L[ℂ] L2R) :
    ContinuousLinearMap.adjoint (1 - X) = 1 - ContinuousLinearMap.adjoint X := by
  rw [map_sub]
  congr 1
  exact (ContinuousLinearMap.star_eq_adjoint (1 : L2R →L[ℂ] L2R)).symm.trans (star_one _)

theorem adjoint_mul' (X Y : L2R →L[ℂ] L2R) :
    ContinuousLinearMap.adjoint (X * Y) =
      ContinuousLinearMap.adjoint Y * ContinuousLinearMap.adjoint X := by
  simp only [← ContinuousLinearMap.star_eq_adjoint, star_mul]

theorem adjoint_S (p : ℕ+) : ContinuousLinearMap.adjoint (S p) = Rs p * (1 - T p) := by
  unfold S Rs
  rw [adjoint_mul', adjoint_one_sub]
  unfold Ts
  rw [ContinuousLinearMap.adjoint_adjoint]

theorem Rs_mul {p : ℕ+} (hp : 1 < (p : ℕ)) : Rs p * (1 - Ts p) = 1 := by
  have h := congrArg ContinuousLinearMap.adjoint (mul_R hp)
  rw [adjoint_mul', adjoint_one_sub] at h
  have h1 : ContinuousLinearMap.adjoint (1 : L2R →L[ℂ] L2R) = 1 :=
    (ContinuousLinearMap.star_eq_adjoint (1 : L2R →L[ℂ] L2R)).symm.trans (star_one _)
  rw [h1] at h
  exact h

theorem mul_Rs {p : ℕ+} (hp : 1 < (p : ℕ)) : (1 - Ts p) * Rs p = 1 := by
  have h := congrArg ContinuousLinearMap.adjoint (R_mul hp)
  rw [adjoint_mul', adjoint_one_sub] at h
  have h1 : ContinuousLinearMap.adjoint (1 : L2R →L[ℂ] L2R) = 1 :=
    (ContinuousLinearMap.star_eq_adjoint (1 : L2R →L[ℂ] L2R)).symm.trans (star_one _)
  rw [h1] at h
  exact h

theorem commute_one_sub_Ts {p : ℕ+} : (1 - T p) * (1 - Ts p) = (1 - Ts p) * (1 - T p) :=
  (((Commute.one_right (1 - T p)).sub_right ((Commute.one_left (Ts p)).sub_left
    (T_Ts_comm p p))).eq)

/-- Abstract: an inverse of `u` commutes with every `v` that commutes with `u`. -/
theorem inv_comm {B : Type*} [Ring B] {u v r : B} (huv : u * v = v * u)
    (hru : r * u = 1) (hur : u * r = 1) : r * v = v * r := by
  calc r * v = r * v * (u * r) := by rw [hur, mul_one]
    _ = r * (v * u) * r := by simp only [mul_assoc]
    _ = r * (u * v) * r := by rw [huv]
    _ = (r * u) * v * r := by simp only [mul_assoc]
    _ = v * r := by rw [hru, one_mul]

/-- The resolvent `R_q` commutes with every `T_p^*`. -/
theorem R_Ts_comm {p q : ℕ+} (hq : 1 < (q : ℕ)) : Commute (R q) (Ts p) := by
  have huv : (1 - T q) * (1 - Ts p) = (1 - Ts p) * (1 - T q) :=
    (((Commute.one_right (1 - T q)).sub_right ((Commute.one_left (Ts p)).sub_left
      (T_Ts_comm q p))).eq)
  have h := inv_comm huv (R_mul hq) (mul_R hq)
  show R q * Ts p = Ts p * R q
  have h2 : R q * (1 - Ts p) = (1 - Ts p) * R q := h
  rw [mul_sub, sub_mul, mul_one, one_mul] at h2
  exact sub_right_injective h2

/-- **`S_p (I − T_p^*)⁻¹ = (I − T_p)⁻¹`.** -/
theorem S_mul_Rs {p : ℕ+} (hp : 1 < (p : ℕ)) : S p * Rs p = R p := by
  have hc : R p * (1 - Ts p) = (1 - Ts p) * R p := by
    rw [mul_sub, sub_mul, mul_one, one_mul, (R_Ts_comm hp (p := p)).eq]
  calc S p * Rs p = (1 - Ts p) * R p * Rs p := rfl
    _ = R p * (1 - Ts p) * Rs p := by rw [hc]
    _ = R p * ((1 - Ts p) * Rs p) := by rw [mul_assoc]
    _ = R p := by rw [mul_Rs hp, mul_one]

/-- **`S_p` is unitary.** -/
theorem S_unitary {p : ℕ+} (hp : 1 < (p : ℕ)) :
    ContinuousLinearMap.adjoint (S p) * S p = 1 ∧ S p * ContinuousLinearMap.adjoint (S p) = 1 := by
  have := inverse_pair (commute_one_sub_Ts (p := p)) (R_mul hp) (mul_R hp) (Rs_mul hp) (mul_Rs hp)
  rw [adjoint_S]
  exact this

end GppScattAdjoint
