/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Y3: transfer-matrix gap and exponential clustering

Lane 5, target Y3 of `ym-continuum-lane5-queue-2026-12-17.md`.

## Setting

`TransferData H` is a complex Hilbert space `H` with a self-adjoint contraction `T`, `0 ≤ T ≤ 1`,
and a unit vector `Ω` with `T Ω = Ω`. `P = |Ω⟩⟨Ω|` is the rank-one projection onto `ℂΩ`, and
`S = T - P = T (1 - P)` is `T⊥ = T|_{Ω⊥}` extended by zero on `ℂΩ`. The gap norm is
`ρ = ‖S‖`, the operator norm of `T⊥`, and the gap is `Δ = -log ρ` (`Δ = +∞` for `ρ = 0`).

## Statements

* `cluster_le`: `|⟨A, Tⁿ B⟩ - ⟨A, Ω⟩⟨Ω, B⟩| ≤ ρⁿ ‖A‖‖B‖` for every `n`, with constant `C = 1`.
* `gap_le_of_cluster`: clustering with some constant `C ≥ 0` at rate `r > 0` forces `ρ ≤ r`
  (the `n`-th root argument along `n = 2^k`, using `‖S^(2^k)‖ = ‖S‖^(2^k)` for self-adjoint `S`).
* `cluster_iff_gap`, `cluster_iff_gap_exp`: for `r > 0` (respectively `r = e^{-m}`), clustering
  with `C = 1` ⇔ clustering with some `C ≥ 0` ⇔ `ρ ≤ r`. The optimal rate is `Δ`
  (`le_neg_log_gap_iff`).
* `uniform_cluster_iff`: for a family of data indexed by `L`, a constant `C` chosen before `L`
  ⇔ `∀ L, ρ_L ≤ e^{-m}`. The quantifier order of the uniform statement is `C, m` before `L`.
* `le_gapNorm_of_eigenvector`, `no_uniform_gap_of_eigenvalues`: an eigenvector `v ⟂ Ω` with
  eigenvalue `λ` gives `|λ| ≤ ρ`; a family with eigenvalues tending to `1` has no uniform `m > 0`
  (the control `T_L = diag(1, 1 - 1/L)`).
* `fixed_eq_proj_of_gap_lt_one`: `ρ < 1` makes `1` a simple eigenvalue, `T x = x → x = P x`.
* `spectrum_subset_of_gap_le`: `ρ ≤ r` puts `spec T ⊆ {1} ∪ closedBall 0 r`, through the explicit
  inverse of `z - T` built from the inverse of `z - S` (`isUnit_sub_add_of`).
* `diagData c`: the model `T = diag(1, c)` on `ℂ²` (so `TransferData` is inhabited), with
  `ρ = c` (`diag_gapNorm_eq`), and `no_uniform_gap_diag_family`: the family
  `T_L = diag(1, 1 - 1/(L+2))` has a gap for each `L` and no uniform gap.

## Scope

Everything here is in lattice units: `ρ` and `Δ = -log ρ` are properties of one operator `T`.
Physical units (`T_{a,L}`, `Δ_phys = Δ/a`) and the `a`-dependence of the gap are the content of
the Y4 target. The local-observable variant (clustering on a dense algebra with the norm
comparison `‖A‖_H ≤ κ ‖A‖_∞`) is a separate theorem. The converse of `spectrum_subset_of_gap_le`
(spectral exclusion on `(e^{-m}, 1)` with `1` simple gives `ρ ≤ e^{-m}`) needs that an isolated
spectral point of a self-adjoint operator is an eigenvalue and is the next boundary of Y3.
-/

open scoped InnerProductSpace ComplexConjugate

namespace GppTransferGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A transfer operator with its vacuum: a self-adjoint `0 ≤ T ≤ 1` and a unit vector `Ω` with
`T Ω = Ω`. The clustering results of this file use only `symm`, `norm_Ω` and `fix`; the fields
`nonneg` and `le_one` (so `spec T ⊆ [0, 1]`) are carried for the physical-units logarithm of the
Y4 target. The family statements fix one Hilbert space `H` for all members; the proofs are
pointwise in `L`. -/
structure TransferData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  T : H →L[ℂ] H
  Ω : H
  symm : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
  nonneg : ∀ x, 0 ≤ (⟪x, T x⟫_ℂ).re
  le_one : ∀ x, (⟪x, T x⟫_ℂ).re ≤ ‖x‖ ^ 2
  norm_Ω : ‖Ω‖ = 1
  fix : T Ω = Ω


/-- Algebraic core of the spectral exclusion: if `P² = P`, `SP = PS = 0` and `z - S` is invertible
with `z ≠ 0, 1`, then `z - (S + P)` is invertible. -/
theorem isUnit_sub_add_of {A : Type*} [Ring A] [Algebra ℂ A] (P S : A) (z : ℂ)
    (hPP : P * P = P) (hSP : S * P = 0) (hPS : P * S = 0) (hz : z ≠ 0) (hz1 : z ≠ 1)
    (ha : IsUnit (z • (1 : A) - S)) : IsUnit (z • (1 : A) - (S + P)) := by
  obtain ⟨R, hR1, hR2⟩ := isUnit_iff_exists.mp ha
  have hPa : P * (z • (1 : A) - S) = z • P := by
    rw [mul_sub, mul_smul_comm, mul_one, hPS, sub_zero]
  have haP : (z • (1 : A) - S) * P = z • P := by
    rw [sub_mul, smul_mul_assoc, one_mul, hSP, sub_zero]
  have hPR : P * R = z⁻¹ • P := by
    have h1 : P = z • (P * R) := by
      calc P = P * ((z • (1 : A) - S) * R) := by rw [hR1, mul_one]
        _ = (P * (z • (1 : A) - S)) * R := (mul_assoc _ _ _).symm
        _ = z • (P * R) := by rw [hPa, smul_mul_assoc]
    calc P * R = z⁻¹ • (z • (P * R)) := by rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
      _ = z⁻¹ • P := by rw [← h1]
  have hRP : R * P = z⁻¹ • P := by
    have h1 : P = z • (R * P) := by
      calc P = (R * (z • (1 : A) - S)) * P := by rw [hR2, one_mul]
        _ = R * ((z • (1 : A) - S) * P) := mul_assoc _ _ _
        _ = z • (R * P) := by rw [haP, mul_smul_comm]
    calc R * P = z⁻¹ • (z • (R * P)) := by rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
      _ = z⁻¹ • P := by rw [← h1]
  have hs : ((z - 1)⁻¹ - z⁻¹) * z - z⁻¹ - ((z - 1)⁻¹ - z⁻¹) = 0 := by
    have : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp
    ring
  have h3 : ((z - 1)⁻¹ - z⁻¹) • z • P - z⁻¹ • P - ((z - 1)⁻¹ - z⁻¹) • P = 0 := by
    rw [smul_smul, ← sub_smul, ← sub_smul, hs, zero_smul]
  have h4 : 1 + ((z - 1)⁻¹ - z⁻¹) • z • P - z⁻¹ • P - ((z - 1)⁻¹ - z⁻¹) • P = (1 : A) := by
    calc 1 + ((z - 1)⁻¹ - z⁻¹) • z • P - z⁻¹ • P - ((z - 1)⁻¹ - z⁻¹) • P
        = 1 + (((z - 1)⁻¹ - z⁻¹) • z • P - z⁻¹ • P - ((z - 1)⁻¹ - z⁻¹) • P) := by abel
      _ = 1 := by rw [h3, add_zero]
  refine isUnit_iff_exists.mpr ⟨R + ((z - 1)⁻¹ - z⁻¹) • P, ?_, ?_⟩
  · have e : ∀ a : A, (a - P) * (R + ((z - 1)⁻¹ - z⁻¹) • P)
        = a * R + ((z - 1)⁻¹ - z⁻¹) • (a * P) - P * R - ((z - 1)⁻¹ - z⁻¹) • (P * P) := by
      intro a
      simp only [sub_mul, mul_add, mul_smul_comm, smul_sub]
      abel
    rw [sub_add_eq_sub_sub, e, hR1, haP, hPR, hPP]
    exact h4
  · have e : ∀ a : A, (R + ((z - 1)⁻¹ - z⁻¹) • P) * (a - P)
        = R * a + ((z - 1)⁻¹ - z⁻¹) • (P * a) - R * P - ((z - 1)⁻¹ - z⁻¹) • (P * P) := by
      intro a
      simp only [mul_sub, add_mul, smul_mul_assoc]
      abel
    rw [sub_add_eq_sub_sub, e, hR2, hPa, hRP, hPP]
    exact h4

namespace TransferData

variable (D : TransferData H)

/-- The rank-one projection `P x = ⟨Ω, x⟩ Ω` onto `ℂΩ`. -/
noncomputable def P : H →L[ℂ] H := (innerSL ℂ D.Ω).smulRight D.Ω

/-- `S = T - P`, the operator `T⊥` extended by zero on `ℂΩ`. -/
noncomputable def S : H →L[ℂ] H := D.T - D.P

/-- The gap norm `ρ = ‖T⊥‖`. -/
noncomputable def gapNorm : ℝ := ‖D.S‖

/-- The connected correlator `⟨A, Tⁿ B⟩ - ⟨A, Ω⟩⟨Ω, B⟩`. -/
noncomputable def corr (n : ℕ) (A B : H) : ℂ := ⟪A, (D.T ^ n) B⟫_ℂ - ⟪A, D.Ω⟫_ℂ * ⟪D.Ω, B⟫_ℂ

theorem P_apply (x : H) : D.P x = ⟪D.Ω, x⟫_ℂ • D.Ω := rfl

theorem S_apply (x : H) : D.S x = D.T x - D.P x := rfl

theorem inner_Ω_Ω : ⟪D.Ω, D.Ω⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, D.norm_Ω]; norm_num

theorem P_P (x : H) : D.P (D.P x) = D.P x := by
  rw [P_apply, P_apply, inner_smul_right, D.inner_Ω_Ω, mul_one]

theorem T_P (x : H) : D.T (D.P x) = D.P x := by
  rw [P_apply, map_smul, D.fix]

theorem P_T (x : H) : D.P (D.T x) = D.P x := by
  rw [P_apply, P_apply, ← D.symm, D.fix]

theorem S_P (x : H) : D.S (D.P x) = 0 := by
  rw [S_apply, D.T_P, D.P_P, sub_self]

theorem P_S (x : H) : D.P (D.S x) = 0 := by
  rw [S_apply, map_sub, D.P_T, D.P_P, sub_self]

theorem P_symm (x y : H) : ⟪D.P x, y⟫_ℂ = ⟪x, D.P y⟫_ℂ := by
  rw [P_apply, P_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  rw [mul_comm]

theorem S_symm (x y : H) : ⟪D.S x, y⟫_ℂ = ⟪x, D.S y⟫_ℂ := by
  rw [S_apply, S_apply, inner_sub_left, inner_sub_right, D.symm, D.P_symm]

theorem S_isSelfAdjoint : IsSelfAdjoint D.S := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact fun x y => D.S_symm x y

/-- `Tⁿ = P + Sⁿ` for `n ≥ 1`. -/
theorem T_pow_apply {n : ℕ} (hn : 1 ≤ n) (x : H) : (D.T ^ n) x = D.P x + (D.S ^ n) x := by
  induction n, hn using Nat.le_induction generalizing x with
  | base => simp [S_apply]
  | succ n hn ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      ih, map_add, D.T_P]
    have h1 : D.T ((D.S ^ n) x) = D.S ((D.S ^ n) x) + D.P ((D.S ^ n) x) := by
      rw [S_apply]; simp
    have h2 : D.P ((D.S ^ n) x) = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ', mul_apply_eq_comp, D.P_S]
    rw [h1, h2]; simp

/-- `‖(1 - P) B‖ ≤ ‖B‖`. -/
theorem norm_sub_P_le (B : H) : ‖B - D.P B‖ ≤ ‖B‖ := by
  have hc : ⟪B, D.Ω⟫_ℂ = conj ⟪D.Ω, B⟫_ℂ := (inner_conj_symm _ _).symm
  have h : ‖B - D.P B‖ ^ 2 = ‖B‖ ^ 2 - ‖⟪D.Ω, B⟫_ℂ‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), P_apply, inner_smul_right, hc, norm_smul, D.norm_Ω]
    have : ⟪D.Ω, B⟫_ℂ * conj ⟪D.Ω, B⟫_ℂ = ((‖⟪D.Ω, B⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : RCLike.re (((‖⟪D.Ω, B⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) = ‖⟪D.Ω, B⟫_ℂ‖ ^ 2 :=
      RCLike.ofReal_re _
    rw [this, h2]; ring
  nlinarith [sq_nonneg ‖⟪D.Ω, B⟫_ℂ‖, norm_nonneg (B - D.P B), norm_nonneg B,
    sq_nonneg (‖B - D.P B‖ - ‖B‖)]

theorem corr_zero_eq (A B : H) : D.corr 0 A B = ⟪A, B - D.P B⟫_ℂ := by
  rw [corr, pow_zero, inner_sub_right, P_apply, inner_smul_right]
  simp [mul_comm]

theorem corr_eq (n : ℕ) (hn : 1 ≤ n) (A B : H) : D.corr n A B = ⟪A, (D.S ^ n) B⟫_ℂ := by
  rw [corr, D.T_pow_apply hn, inner_add_right, P_apply, inner_smul_right]
  ring

theorem gapNorm_nonneg : 0 ≤ D.gapNorm := norm_nonneg _

/-- The clustering bound with constant `C = 1`: for every `n`,
`|⟨A, Tⁿ B⟩ - ⟨A, Ω⟩⟨Ω, B⟩| ≤ ρⁿ ‖A‖ ‖B‖`. -/
theorem cluster_le (n : ℕ) (A B : H) : ‖D.corr n A B‖ ≤ D.gapNorm ^ n * (‖A‖ * ‖B‖) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [D.corr_zero_eq, pow_zero, one_mul]
    calc ‖⟪A, B - D.P B⟫_ℂ‖ ≤ ‖A‖ * ‖B - D.P B‖ := norm_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖B‖ := mul_le_mul_of_nonneg_left (D.norm_sub_P_le B) (norm_nonneg _)
  · rw [D.corr_eq n hn A B]
    calc ‖⟪A, (D.S ^ n) B⟫_ℂ‖ ≤ ‖A‖ * ‖(D.S ^ n) B‖ := norm_inner_le_norm _ _
      _ ≤ ‖A‖ * (‖D.S ^ n‖ * ‖B‖) :=
          mul_le_mul_of_nonneg_left ((D.S ^ n).le_opNorm B) (norm_nonneg _)
      _ ≤ ‖A‖ * (D.gapNorm ^ n * ‖B‖) := by
          gcongr
          exact norm_pow_le' _ hn
      _ = D.gapNorm ^ n * (‖A‖ * ‖B‖) := by ring

/-- For self-adjoint `S`, `‖S^(2^k)‖ = ‖S‖^(2^k)`. -/
theorem norm_S_pow_two_pow (k : ℕ) : ‖D.S ^ (2 ^ k)‖ = D.gapNorm ^ (2 ^ k) :=
  D.S_isSelfAdjoint.norm_pow_two_pow k

/-- Clustering at rate `r > 0` with some constant `C ≥ 0` forces `ρ ≤ r`. -/
theorem gap_le_of_cluster {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (A B : H), ‖D.corr n A B‖ ≤ C * r ^ n * (‖A‖ * ‖B‖)) :
    D.gapNorm ≤ r := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  -- ‖Sⁿ‖ ≤ C rⁿ for n = 2^k
  have hS : ∀ k : ℕ, D.gapNorm ^ (2 ^ k) ≤ C * r ^ (2 ^ k) := by
    intro k
    have hn : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [← D.norm_S_pow_two_pow k]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun B => ?_)
    set v := (D.S ^ (2 ^ k)) B with hv
    have hcorr : D.corr (2 ^ k) v B = ⟪v, v⟫_ℂ := by
      rw [D.corr_eq _ hn]
    have h1 := h (2 ^ k) v B
    rw [hcorr, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖v‖ ^ 2 ≤ C * r ^ (2 ^ k) * (‖v‖ * ‖B‖) := by
      have : ‖((‖v‖ : ℂ) ^ 2)‖ = ‖v‖ ^ 2 := by simp
      simpa [this] using h1
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0]; positivity
    · have hvp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
      nlinarith [mul_pos hvp hvp]
  -- contradiction with geometric growth of (ρ/r)^(2^k)
  have hq : 1 < D.gapNorm / r := by rw [lt_div_iff₀ hr]; linarith
  obtain ⟨M, hM⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop C).exists_forall_of_atTop
  have hk' : C < (D.gapNorm / r) ^ (2 ^ M) := hM _ (Nat.lt_two_pow_self).le
  rw [div_pow, lt_div_iff₀ (by positivity)] at hk'
  linarith [hS M]

/-- For `r > 0`: clustering with `C = 1` ⇔ clustering with some `C ≥ 0` ⇔ `ρ ≤ r`. -/
theorem cluster_iff_gap {r : ℝ} (hr : 0 < r) :
    ((∀ (n : ℕ) (A B : H), ‖D.corr n A B‖ ≤ r ^ n * (‖A‖ * ‖B‖)) ↔ D.gapNorm ≤ r) ∧
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (A B : H), ‖D.corr n A B‖ ≤ C * r ^ n * (‖A‖ * ‖B‖)) ↔
      D.gapNorm ≤ r) := by
  have key : D.gapNorm ≤ r → ∀ (n : ℕ) (A B : H), ‖D.corr n A B‖ ≤ r ^ n * (‖A‖ * ‖B‖) := by
    intro h n A B
    refine (D.cluster_le n A B).trans ?_
    gcongr
    exact D.gapNorm_nonneg
  refine ⟨⟨fun h => ?_, key⟩, ⟨fun ⟨C, hC, h⟩ => D.gap_le_of_cluster hr hC h, fun h => ?_⟩⟩
  · exact D.gap_le_of_cluster (C := 1) hr zero_le_one (fun n A B => by simpa using h n A B)
  · exact ⟨1, zero_le_one, fun n A B => by simpa using key h n A B⟩

/-- The same equivalence at `r = e^{-m}`. -/
theorem cluster_iff_gap_exp (m : ℝ) :
    ((∀ (n : ℕ) (A B : H), ‖D.corr n A B‖ ≤ Real.exp (-m) ^ n * (‖A‖ * ‖B‖)) ↔
      D.gapNorm ≤ Real.exp (-m)) ∧
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (A B : H),
        ‖D.corr n A B‖ ≤ C * Real.exp (-m) ^ n * (‖A‖ * ‖B‖)) ↔
      D.gapNorm ≤ Real.exp (-m)) :=
  D.cluster_iff_gap (Real.exp_pos _)

/-- The optimal rate is `Δ = -log ρ`: for `ρ > 0`, `m ≤ -log ρ ⇔ ρ ≤ e^{-m}`. -/
theorem le_neg_log_gap_iff (hρ : 0 < D.gapNorm) (m : ℝ) :
    m ≤ -Real.log D.gapNorm ↔ D.gapNorm ≤ Real.exp (-m) := by
  rw [← Real.log_le_iff_le_exp hρ]
  constructor <;> intro h <;> linarith

/-- When `ρ = 0` every rate is attained. -/
theorem cluster_of_gap_zero (h0 : D.gapNorm = 0) (n : ℕ) (hn : 1 ≤ n) (A B : H) :
    D.corr n A B = 0 := by
  have := D.cluster_le n A B
  rw [h0, zero_pow (by omega), zero_mul] at this
  exact norm_le_zero_iff.mp this

/-- A uniform family: the constant `C` and rate `m` are chosen before `L`. -/
theorem uniform_cluster_iff {ι : Type*} (D : ι → TransferData H) (m : ℝ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ι) (n : ℕ) (A B : H),
        ‖(D L).corr n A B‖ ≤ C * Real.exp (-m) ^ n * (‖A‖ * ‖B‖)) ↔
      ∀ L, (D L).gapNorm ≤ Real.exp (-m) := by
  constructor
  · rintro ⟨C, hC, h⟩ L
    exact ((D L).cluster_iff_gap_exp m).2.1 ⟨C, hC, h L⟩
  · intro h
    exact ⟨1, zero_le_one, fun L n A B => by
      simpa using (((D L).cluster_iff_gap_exp m).1.2 (h L)) n A B⟩

/-- An eigenvector `v ⟂ Ω` with eigenvalue `λ` has `‖λ‖ ≤ ρ`. -/
theorem le_gapNorm_of_eigenvector {v : H} (hv : v ≠ 0) (hperp : ⟪D.Ω, v⟫_ℂ = 0) {c : ℂ}
    (hTv : D.T v = c • v) : ‖c‖ ≤ D.gapNorm := by
  have hSv : D.S v = c • v := by rw [S_apply, hTv, P_apply, hperp, zero_smul, sub_zero]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have : ‖c‖ * ‖v‖ ≤ ‖D.S‖ * ‖v‖ := by
    rw [← norm_smul, ← hSv]; exact D.S.le_opNorm v
  exact le_of_mul_le_mul_right this hvn

/-- A family with eigenvalues (on `Ω⊥`) tending to `1` has no uniform gap `m > 0`: the quantifier
order `∀ L ∃ m` does not give `∃ m ∀ L`. -/
theorem no_uniform_gap_of_eigenvalues {ι : Type*} (D : ι → TransferData H) (v : ι → H)
    (c : ι → ℂ) (hv : ∀ L, v L ≠ 0) (hperp : ∀ L, ⟪(D L).Ω, v L⟫_ℂ = 0)
    (hTv : ∀ L, (D L).T (v L) = c L • v L)
    (hc : ∀ m : ℝ, 0 < m → ∃ L, Real.exp (-m) < ‖c L‖) :
    ¬ ∃ m : ℝ, 0 < m ∧ ∀ L, (D L).gapNorm ≤ Real.exp (-m) := by
  rintro ⟨m, hm, h⟩
  obtain ⟨L, hL⟩ := hc m hm
  have := (D L).le_gapNorm_of_eigenvector (hv L) (hperp L) (hTv L)
  linarith [h L]

/-- `ρ < 1` makes `1` a simple eigenvalue: `T x = x` forces `x = P x`. -/
theorem fixed_eq_proj_of_gap_lt_one (hρ : D.gapNorm < 1) {x : H} (hx : D.T x = x) :
    x = D.P x := by
  have h1 : D.S x = x - D.P x := by rw [S_apply, hx]
  have h2 : D.S (x - D.P x) = x - D.P x := by
    rw [map_sub, D.S_P, sub_zero, h1]
  have h3 : ‖x - D.P x‖ ≤ D.gapNorm * ‖x - D.P x‖ := by
    calc ‖x - D.P x‖ = ‖D.S (x - D.P x)‖ := by rw [h2]
      _ ≤ ‖D.S‖ * ‖x - D.P x‖ := D.S.le_opNorm _
  have h4 : ‖x - D.P x‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖x - D.P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp h4))

theorem P_mul_P : D.P * D.P = D.P := by ext x; exact D.P_P x

theorem S_mul_P : D.S * D.P = 0 := by ext x; exact D.S_P x

theorem P_mul_S : D.P * D.S = 0 := by ext x; exact D.P_S x

theorem T_eq : D.T = D.S + D.P := by rw [S]; abel

/-- Spectral exclusion: `ρ ≤ r` puts `spec T ⊆ {1} ∪ closedBall 0 r`; equivalently
`spec T ∩ {z | r < ‖z‖} ⊆ {1}`. -/
theorem spectrum_subset_of_gap_le {r : ℝ} (hρ : D.gapNorm ≤ r) {z : ℂ}
    (hz : z ∈ spectrum ℂ D.T) : z = 1 ∨ ‖z‖ ≤ r := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hz1, hzr⟩ := hcon
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hzr
    linarith [D.gapNorm_nonneg]
  have hzS : z ∉ spectrum ℂ D.S := by
    intro hmem
    have h1 := spectrum.subset_closedBall_norm_mul D.S hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h3 : ‖D.S‖ * ‖(1 : H →L[ℂ] H)‖ ≤ ‖D.S‖ * 1 :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have h4 : ‖z‖ ≤ r := by
      have : D.gapNorm = ‖D.S‖ := rfl
      linarith
    exact absurd h4 (not_le.mpr hzr)
  rw [spectrum.mem_iff, not_not] at hzS
  rw [spectrum.mem_iff] at hz
  apply hz
  rw [Algebra.algebraMap_eq_smul_one] at hzS ⊢
  rw [D.T_eq]
  exact isUnit_sub_add_of D.P D.S z D.P_mul_P D.S_mul_P D.P_mul_S hz0 hz1 hzS

end TransferData

/-! ### A concrete model: `T = diag(1, λ)` on `ℂ²`

`diagData λ` is the data with `H = ℂ²` (Euclidean), `Ω = e₀`, `T e₀ = e₀`, `T e₁ = λ e₁`. It shows
`TransferData` is inhabited, and its gap norm is exactly `λ`, `diag_gapNorm_eq` (the saturated
control of Y3). -/

open scoped ComplexConjugate in
/-- The diagonal transfer operator `diag(1, λ)` on `ℂ²`. -/
noncomputable def diagT (c : ℝ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![x 0, (c : ℂ) * x 1]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun a x => by
        ext i; fin_cases i <;> simp; ring }

theorem diagT_apply (c : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    diagT c x = WithLp.toLp 2 ![x 0, (c : ℂ) * x 1] := rfl

/-- The diagonal model, for `0 ≤ c ≤ 1`. -/
noncomputable def diagData (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    TransferData (EuclideanSpace ℂ (Fin 2)) where
  T := diagT c
  Ω := EuclideanSpace.single 0 1
  symm := fun x y => by
    simp only [diagT_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  nonneg := fun x => by
    simp only [diagT_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    have e0 : ((‖x.ofLp 0‖ : ℂ) ^ 2).re = ‖x.ofLp 0‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [e0]
    have a0 : 0 ≤ ‖x.ofLp 0‖ ^ 2 := by positivity
    have a1 : 0 ≤ c * ((x.ofLp 1).re * (x.ofLp 1).re + (x.ofLp 1).im * (x.ofLp 1).im) := by
      have := mul_self_nonneg (x.ofLp 1).re
      have := mul_self_nonneg (x.ofLp 1).im
      positivity
    nlinarith
  le_one := fun x => by
    simp only [diagT_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have e0 : ((‖x.ofLp 0‖ : ℂ) ^ 2).re = ‖x.ofLp 0‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [e0, Real.sq_sqrt (by positivity)]
    have e1 : ‖x.ofLp 1‖ ^ 2 = (x.ofLp 1).re * (x.ofLp 1).re + (x.ofLp 1).im * (x.ofLp 1).im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [e1]
    have := mul_self_nonneg (x.ofLp 1).re
    have := mul_self_nonneg (x.ofLp 1).im
    nlinarith
  norm_Ω := by simp
  fix := by
    ext i; fin_cases i <;> simp [diagT_apply]

theorem diagData_T (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (diagData c h0 h1).T = diagT c := rfl

theorem diagData_Ω (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (diagData c h0 h1).Ω = EuclideanSpace.single 0 1 := rfl

/-- The eigenvector `e₁ ⟂ Ω` of the diagonal model, eigenvalue `c`. -/
theorem diag_eigen (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (diagData c h0 h1).T (EuclideanSpace.single 1 1) = (c : ℂ) • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [diagData_T, diagT_apply]

theorem diag_perp (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ⟪(diagData c h0 h1).Ω, (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 2))⟫_ℂ = 0 := by
  simp [diagData_Ω, EuclideanSpace.inner_single_left]

/-- The diagonal model has gap norm at least `c` (the eigenvalue on `Ω⊥`). -/
theorem diag_le_gapNorm (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    c ≤ (diagData c h0 h1).gapNorm := by
  have := (diagData c h0 h1).le_gapNorm_of_eigenvector
    (v := (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 2)))
    (by simp) (diag_perp c h0 h1) (diag_eigen c h0 h1)
  simpa [abs_of_nonneg h0] using this

theorem diag_S_apply (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (x : EuclideanSpace ℂ (Fin 2)) :
    (diagData c h0 h1).S x = WithLp.toLp 2 ![0, (c : ℂ) * x 1] := by
  rw [TransferData.S_apply, TransferData.P_apply, diagData_T, diagData_Ω, diagT_apply]
  ext i; fin_cases i <;> simp [EuclideanSpace.inner_single_left]

/-- The diagonal model has gap norm at most `c`. -/
theorem diag_gapNorm_le (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (diagData c h0 h1).gapNorm ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ h0 (fun x => ?_)
  rw [diag_S_apply, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  have h : ‖x.ofLp 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
  rw [show (0 : ℝ) ^ 2 + (c * ‖x.ofLp 1‖) ^ 2 = (c * ‖x.ofLp 1‖) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_left h h0

/-- The diagonal model has gap norm exactly `c`: the saturated control. -/
theorem diag_gapNorm_eq (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (diagData c h0 h1).gapNorm = c :=
  le_antisymm (diag_gapNorm_le c h0 h1) (diag_le_gapNorm c h0 h1)

/-- The family `T_L = diag(1, 1 - 1/(L+2))` has a gap for every `L` and no uniform gap:
`∀ L ∃ m` holds and `∃ m ∀ L` fails. -/
theorem no_uniform_gap_diag_family :
    ¬ ∃ m : ℝ, 0 < m ∧ ∀ L : ℕ,
      (diagData (1 - 1 / ((L : ℝ) + 2)) (by
        have : (1 : ℝ) / ((L : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
        linarith) (by
        have : 0 < (1 : ℝ) / ((L : ℝ) + 2) := by positivity
        linarith)).gapNorm ≤ Real.exp (-m) := by
  rintro ⟨m, hm, h⟩
  have hex : Real.exp (-m) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (2 / (1 - Real.exp (-m)))
  have hpos : 0 < 1 - Real.exp (-m) := by linarith
  have h1 : 1 / ((L : ℝ) + 2) < 1 - Real.exp (-m) := by
    rw [div_lt_iff₀ (by positivity)]
    have : 2 < ((L : ℝ)) * (1 - Real.exp (-m)) := by
      rw [div_lt_iff₀ hpos] at hL; linarith
    nlinarith [Real.exp_pos (-m)]
  have := diag_le_gapNorm (1 - 1 / ((L : ℝ) + 2)) (by
        have : (1 : ℝ) / ((L : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
        linarith) (by
        have : 0 < (1 : ℝ) / ((L : ℝ) + 2) := by positivity
        linarith)
  have h2 := h L
  linarith

#print axioms GppTransferGap.TransferData.cluster_le
#print axioms GppTransferGap.TransferData.gap_le_of_cluster
#print axioms GppTransferGap.TransferData.cluster_iff_gap
#print axioms GppTransferGap.TransferData.cluster_iff_gap_exp
#print axioms GppTransferGap.TransferData.le_neg_log_gap_iff
#print axioms GppTransferGap.TransferData.uniform_cluster_iff
#print axioms GppTransferGap.TransferData.no_uniform_gap_of_eigenvalues
#print axioms GppTransferGap.TransferData.fixed_eq_proj_of_gap_lt_one
#print axioms GppTransferGap.TransferData.spectrum_subset_of_gap_le
#print axioms GppTransferGap.diag_gapNorm_eq
#print axioms GppTransferGap.no_uniform_gap_diag_family

end GppTransferGap
