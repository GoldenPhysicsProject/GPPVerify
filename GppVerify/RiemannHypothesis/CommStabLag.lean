/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.CommStabResolvent
import Mathlib.Data.PNat.Interval

/-!
# Position–dilation commutator, layer 3: the prime operators `A_M`, `P_M^lag` and finite-step
# stabilization

For `M : ℕ` let `𝒫_M` be the finite set of primes `p ≤ M` (as elements of `ℕ+`). The bounded
operators of the audited statement are

* `A_M = ∑_{p ∈ 𝒫_M} A_p`, with `A_p = (log p) T_p (I − T_p)⁻¹`;
* `P_M^lag = A_M + A_M^*`, a bounded self-adjoint operator on `L²(ℝ)`.

Proved here:

* `‖P_M^lag‖ ≤ 2 ∑_{p ≤ M} log p / (p^{1/2} − 1)` (the norm bound, upper direction);
* `⟨f, T_p^k f⟩ = p^{-k/2} (f ⋆ f)(k log p)`: the autocorrelation form of the prime-power terms;
* **finite-step stabilization**: if the autocorrelation of `f` vanishes for `|t| > L`, then
  `⟨f, P_{M'}^lag f⟩ = ⟨f, P_M^lag f⟩` for all `M' ≥ M ≥ ⌊e^L⌋`, and consequently
  `⟨f, (H − P_{M'}^lag) f⟩ = ⟨f, (H − P_M^lag) f⟩` for every bounded `H`.
-/

noncomputable section

namespace GppCommStabLag

open MeasureTheory GppAlphaHalfShift GppCommStabPosition GppCommStabResolvent Filter Topology
open scoped InnerProductSpace

/-- The finite set of primes `p ≤ M`, as elements of `ℕ+`. -/
def primesUpTo (M : ℕ) : Finset ℕ+ :=
  ((Finset.range (M + 1)).filter Nat.Prime).subtype (fun n : ℕ => 0 < n)

theorem mem_primesUpTo {M : ℕ} {p : ℕ+} : p ∈ primesUpTo M ↔ Nat.Prime (p : ℕ) ∧ (p : ℕ) ≤ M := by
  have h : p ∈ primesUpTo M ↔ (p : ℕ) ∈ (Finset.range (M + 1)).filter Nat.Prime :=
    Finset.mem_subtype
  rw [h, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_comm]

theorem one_lt_of_mem {M : ℕ} {p : ℕ+} (hp : p ∈ primesUpTo M) : 1 < (p : ℕ) :=
  (mem_primesUpTo.mp hp).1.one_lt

theorem primesUpTo_mono {M M' : ℕ} (h : M ≤ M') : primesUpTo M ⊆ primesUpTo M' := by
  intro p hp
  rw [mem_primesUpTo] at *
  exact ⟨hp.1, hp.2.trans h⟩

/-- The bounded von Mangoldt operator `A_M = ∑_{p ≤ M} A_p`. -/
def AM (M : ℕ) : L2R →L[ℂ] L2R := ∑ p ∈ primesUpTo M, A p

/-- The bounded self-adjoint prime operator `P_M^lag = A_M + A_M^*`. -/
def PM (M : ℕ) : L2R →L[ℂ] L2R := AM M + ContinuousLinearMap.adjoint (AM M)

theorem PM_selfAdjoint (M : ℕ) : IsSelfAdjoint (PM M) := by
  unfold PM
  exact IsSelfAdjoint.add_star_self (AM M)

/-- `T_p^k f = p^{-k/2} τ_{k log p} f`. -/
theorem T_pow_apply (p : ℕ+) (k : ℕ) (f : L2R) :
    (T p ^ k) f = (((((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ k : ℝ) : ℂ) • shift ((k : ℝ) * lg p) f := by
  induction k with
  | zero => simp [shift_zero]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change spread (1 / 2) p _ = _
    rw [spread_apply, map_smul, shift_shift, smul_smul]
    congr 1
    · push_cast
      ring_nf
    · congr 1
      unfold lg
      push_cast
      ring_nf

/-- Autocorrelation form of the prime-power terms:
`⟪f, T_p^k f⟫ = p^{-k/2} ⟪f, τ_{k log p} f⟫`. -/
theorem inner_T_pow (p : ℕ+) (k : ℕ) (f : L2R) :
    ⟪f, (T p ^ k) f⟫_ℂ =
      (((((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ k : ℝ) : ℂ) * ⟪f, shift ((k : ℝ) * lg p) f⟫_ℂ := by
  rw [T_pow_apply, inner_smul_right]

/-- The autocorrelation of `f` vanishes beyond `L`. -/
def AutoVanish (L : ℝ) (f : L2R) : Prop :=
  ∀ t : ℝ, L < |t| → ⟪f, shift t f⟫_ℂ = 0

theorem lg_pos {p : ℕ+} (hp : 1 < (p : ℕ)) : 0 < lg p :=
  Real.log_pos (by exact_mod_cast hp)

/-- `(R_p − I) f = ∑_{k ≥ 1} T_p^k f`. -/
theorem hasSum_R_sub_one_apply {p : ℕ+} (hp : 1 < (p : ℕ)) (f : L2R) :
    HasSum (fun k : ℕ => (T p ^ (k + 1)) f) ((R p - 1) f) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_R_apply hp f)
  simpa [sub_apply] using h

/-- On a function with vanishing autocorrelation beyond `L`, the prime-power terms with
`log p > L` contribute nothing: `⟪f, (R_p − I) f⟫ = 0`. -/
theorem inner_R_sub_one_eq_zero {p : ℕ+} (hp : 1 < (p : ℕ)) {L : ℝ} {f : L2R}
    (hf : AutoVanish L f) (hL : L < lg p) : ⟪f, (R p - 1) f⟫_ℂ = 0 := by
  have h1 := (hasSum_R_sub_one_apply hp f).mapL (innerSL ℂ f)
  have h0 : ∀ k : ℕ, (innerSL ℂ f) ((T p ^ (k + 1)) f) = 0 := by
    intro k
    rw [innerSL_apply_apply, inner_T_pow, hf, mul_zero]
    have hpos := lg_pos hp
    rw [abs_of_nonneg (by positivity)]
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  simp only [h0] at h1
  have := h1.unique hasSum_zero
  simpa using this

theorem inner_A_eq_zero {p : ℕ+} (hp : 1 < (p : ℕ)) {L : ℝ} {f : L2R}
    (hf : AutoVanish L f) (hL : L < lg p) : ⟪f, A p f⟫_ℂ = 0 := by
  unfold A
  rw [smul_apply, inner_smul_right, inner_R_sub_one_eq_zero hp hf hL, mul_zero]

theorem inner_adjoint_A_eq_zero {p : ℕ+} (hp : 1 < (p : ℕ)) {L : ℝ} {f : L2R}
    (hf : AutoVanish L f) (hL : L < lg p) : ⟪f, ContinuousLinearMap.adjoint (A p) f⟫_ℂ = 0 := by
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_A_eq_zero hp hf hL]
  simp

/-- A sum of `A_p` over primes with `L < log p` has zero expectation on `f`. -/
theorem inner_sum_eq_zero {L : ℝ} {f : L2R} (hf : AutoVanish L f) {S : Finset ℕ+}
    (hS : ∀ p ∈ S, 1 < (p : ℕ) ∧ L < lg p) :
    ⟪f, (∑ p ∈ S, A p) f⟫_ℂ = 0 ∧
      ⟪f, ContinuousLinearMap.adjoint (∑ p ∈ S, A p) f⟫_ℂ = 0 := by
  constructor
  · rw [sum_apply, inner_sum]
    exact Finset.sum_eq_zero fun p hp => inner_A_eq_zero (hS p hp).1 hf (hS p hp).2
  · rw [map_sum, sum_apply, inner_sum]
    exact Finset.sum_eq_zero fun p hp => inner_adjoint_A_eq_zero (hS p hp).1 hf (hS p hp).2

/-- **Finite-step stabilization.** If the autocorrelation of `f` vanishes for `|t| > L`, then
`⟪f, P_{M'}^lag f⟫ = ⟪f, P_M^lag f⟫` for all `M' ≥ M ≥ ⌊e^L⌋`. -/
theorem inner_PM_stable {L : ℝ} {f : L2R} (hf : AutoVanish L f) {M M' : ℕ}
    (hM : ⌊Real.exp L⌋₊ ≤ M) (hMM' : M ≤ M') : ⟪f, PM M' f⟫_ℂ = ⟪f, PM M f⟫_ℂ := by
  have hsub := primesUpTo_mono hMM'
  have hS : ∀ p ∈ primesUpTo M' \ primesUpTo M, 1 < (p : ℕ) ∧ L < lg p := by
    intro p hp
    rw [Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo] at hp
    have h1 : 1 < (p : ℕ) := hp.1.1.one_lt
    refine ⟨h1, ?_⟩
    have h2 : M < (p : ℕ) := by
      by_contra hc
      exact hp.2 ⟨hp.1.1, not_lt.mp hc⟩
    have h3 : Real.exp L < ((p : ℕ) : ℝ) := by
      have h4 : Real.exp L < (⌊Real.exp L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h5 : ((⌊Real.exp L⌋₊ : ℕ) : ℝ) + 1 ≤ ((p : ℕ) : ℝ) := by
        exact_mod_cast (hM.trans_lt h2)
      linarith
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hp.1.1.pos)).mpr h3
  obtain ⟨h1, h2⟩ := inner_sum_eq_zero hf hS
  have hAM : AM M' = (∑ p ∈ primesUpTo M' \ primesUpTo M, A p) + AM M := by
    unfold AM
    rw [Finset.sum_sdiff hsub]
  unfold PM
  rw [hAM, map_add, add_apply, add_apply,
    add_apply, add_apply, inner_add_right,
    inner_add_right, inner_add_right, inner_add_right, h1, h2]
  ring

/-- Consequently, for every bounded `H`, the form `⟪f, (H − P_M^lag) f⟫` is constant for
`M ≥ ⌊e^L⌋`: the stabilized limit form `Q_∞`. -/
theorem inner_sub_PM_stable {L : ℝ} {f : L2R} (hf : AutoVanish L f) {M M' : ℕ}
    (hM : ⌊Real.exp L⌋₊ ≤ M) (hMM' : M ≤ M') (H : L2R →L[ℂ] L2R) :
    ⟪f, (H - PM M') f⟫_ℂ = ⟪f, (H - PM M) f⟫_ℂ := by
  rw [sub_apply, sub_apply, inner_sub_right,
    inner_sub_right, inner_PM_stable hf hM hMM']

/-- Domain invariance and the exact commutator for `A_M`: with `R_M = ∏_{p ≤ M} (I − T_p)⁻¹`,
`f ∈ Dom(U)` implies `R_M f ∈ Dom(U)` and `U R_M f = R_M (U − A_M) f`. -/
theorem hasPos_RM (M : ℕ) {f g : L2R} (h : HasPos f g) :
    HasPos (Rl (primesUpTo M).toList f) (Rl (primesUpTo M).toList (g - AM M f)) := by
  have hl : ∀ p ∈ (primesUpTo M).toList, 1 < (p : ℕ) := fun p hp =>
    one_lt_of_mem (Finset.mem_toList.mp hp)
  have := hasPos_Rl _ hl h
  have e : Al (primesUpTo M).toList = AM M := by
    unfold Al AM
    exact Finset.sum_map_toList _ _
  rwa [e] at this

/-- `‖R_p − I‖ ≤ p^{-1/2}/(1 − p^{-1/2}) = 1/(p^{1/2} − 1)`. -/
theorem norm_R_sub_one_le {p : ℕ+} (hp : 1 < (p : ℕ)) :
    ‖R p - 1‖ ≤ 1 / (((p : ℕ) : ℝ) ^ (1 / 2 : ℝ) - 1) := by
  set r : ℝ := ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) with hr
  have hp' : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast hp
  have hs : 1 < ((p : ℕ) : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow hp' (by norm_num)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by linarith) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp' (by norm_num)
  have hrs : r = (((p : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [hr, Real.rpow_neg (by linarith)]
  have h1 : HasSum (fun k : ℕ => T p ^ (k + 1)) (R p - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr (summable_T_pow hp).hasSum
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero] at h
    exact h
  have h2 : HasSum (fun k : ℕ => r * r ^ k) (r * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  have h3 : ‖R p - 1‖ ≤ r * (1 - r)⁻¹ := by
    refine h1.norm_le_of_bounded h2 fun k => ?_
    calc ‖T p ^ (k + 1)‖ ≤ ‖T p‖ ^ (k + 1) := norm_pow_le' _ k.succ_pos
      _ ≤ r ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) (norm_T_le p) _
      _ = r * r ^ k := pow_succ' r k
  refine h3.trans (le_of_eq ?_)
  rw [hrs]
  have : ((p : ℕ) : ℝ) ^ (1 / 2 : ℝ) - 1 ≠ 0 := by linarith
  have hs0 : ((p : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by linarith
  field_simp

theorem norm_A_le {p : ℕ+} (hp : 1 < (p : ℕ)) :
    ‖A p‖ ≤ lg p / (((p : ℕ) : ℝ) ^ (1 / 2 : ℝ) - 1) := by
  unfold A
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (lg_pos hp).le, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (norm_R_sub_one_le hp) (lg_pos hp).le

/-- **Norm bound (upper direction).** `‖P_M^lag‖ ≤ 2 ∑_{p ≤ M} log p / (p^{1/2} − 1)`. -/
theorem norm_PM_le (M : ℕ) :
    ‖PM M‖ ≤ 2 * ∑ p ∈ primesUpTo M, lg p / (((p : ℕ) : ℝ) ^ (1 / 2 : ℝ) - 1) := by
  have h1 : ‖AM M‖ ≤ ∑ p ∈ primesUpTo M, lg p / (((p : ℕ) : ℝ) ^ (1 / 2 : ℝ) - 1) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => norm_A_le (one_lt_of_mem hp))
  have h2 : ‖ContinuousLinearMap.adjoint (AM M)‖ = ‖AM M‖ :=
    LinearIsometryEquiv.norm_map _ _
  unfold PM
  calc ‖AM M + ContinuousLinearMap.adjoint (AM M)‖
      ≤ ‖AM M‖ + ‖ContinuousLinearMap.adjoint (AM M)‖ := norm_add_le _ _
    _ ≤ _ := by rw [h2]; linarith

/-- `T_p^k = T_{p^k,1/2}`: the `k`-th power of the prime contraction is the spread at the prime
power `p^k`. -/
theorem T_pow_eq_spread (p : ℕ+) (k : ℕ) : T p ^ k = spread (1 / 2) (p ^ k) := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [T_pow_apply, spread_apply]
  have h1 : ((((p ^ k : ℕ+) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      = (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
    rw [PNat.pow_coe, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
  have h2 : Real.log (((p ^ k : ℕ+) : ℕ) : ℝ) = (k : ℝ) * lg p := by
    rw [PNat.pow_coe, Nat.cast_pow, Real.log_pow]
    rfl
  rw [h1, h2]

/-- The von Mangoldt series: `A_p f = ∑_{k ≥ 1} (log p) T_{p^k,1/2} f`. -/
theorem hasSum_A_apply {p : ℕ+} (hp : 1 < (p : ℕ)) (f : L2R) :
    HasSum (fun k : ℕ => (lg p : ℂ) • (spread (1 / 2) (p ^ (k + 1))) f) (A p f) := by
  have := (hasSum_R_sub_one_apply hp f).const_smul (lg p : ℂ)
  simp only [T_pow_eq_spread] at this
  simpa [A, smul_apply] using this

end GppCommStabLag
