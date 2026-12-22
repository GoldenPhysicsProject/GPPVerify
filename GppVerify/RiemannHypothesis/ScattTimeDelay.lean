/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.ScattCayley

/-!
# Prime scattering, layer 3: domain invariance and the Wigner–Smith identity for `S_p`

Position is encoded by the relation `HasPos f g` (`f ∈ Dom(U)`, `U f = g`). This module proves

* for a contraction `Z` with `U Z f = Z (U + c) f` on `Dom(U)`, the Neumann resolvent satisfies
  `HasPos f g → HasPos ((I − Z)⁻¹ f) ((I − Z)⁻¹ (g + c ((I − Z)⁻¹ − I) f))`;
* the two instances `Z = T_p` (`c = −log p`) and `Z = T_p^*` (`c = +log p`);
* the **Wigner–Smith identity in relation form**: `HasPos f g → HasPos (S_p f) (S_p (g − P_p f))`
  with `P_p = A_p + A_p^*`, i.e. `S_p^* U S_p = U − P_p` on `Dom(U)`;
* `S_p` maps `Dom(U)` onto `Dom(U)`: `f ∈ Dom(U) ⇔ S_p f ∈ Dom(U)`.
-/

noncomputable section

namespace GppScattTimeDelay

open MeasureTheory GppAlphaHalfShift GppCommStabPosition GppCommStabResolvent GppScattAdjoint
  GppScattCayley ContinuousLinearMap Filter Topology

section General

variable {Z : L2R →L[ℂ] L2R}

/-- The first-moment series `∑ₖ k Zᵏ`. -/
def Dg (Z : L2R →L[ℂ] L2R) : L2R →L[ℂ] L2R := ∑' k : ℕ, k • Z ^ k

theorem summable_pow' (hZ : ‖Z‖ < 1) : Summable fun k : ℕ => Z ^ k :=
  summable_geometric_of_norm_lt_one hZ

theorem summable_Dg (hZ : ‖Z‖ < 1) : Summable fun k : ℕ => k • Z ^ k := by
  have hr : ‖‖Z‖‖ < 1 := by simpa using hZ
  have hs := summable_norm_pow_mul_geometric_of_norm_lt_one 1 hr
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖((k : ℝ) ^ 1 * ‖Z‖ ^ k)‖) hs ?_
  intro k
  rw [pow_one, Real.norm_of_nonneg (by positivity)]
  refine norm_nsmul_le.trans ?_
  rcases k with _ | k
  · simp
  · exact mul_le_mul_of_nonneg_left (norm_pow_le' _ k.succ_pos) (Nat.cast_nonneg _)

theorem Dg_eq (hZ : ‖Z‖ < 1) : Dg Z = geo Z * Z * geo Z := by
  have hS := summable_Dg hZ
  have hT := summable_pow' hZ
  have hD1 : Dg Z = ∑' k : ℕ, (k + 1) • Z ^ (k + 1) := by
    unfold Dg
    rw [hS.tsum_eq_zero_add]
    simp
  have hD2 : ∑' k : ℕ, (k + 1) • Z ^ (k + 1) = Z * Dg Z + Z * geo Z := by
    have hsplit : ∀ k : ℕ, (k + 1) • Z ^ (k + 1) = Z * (k • Z ^ k) + Z * Z ^ k := by
      intro k
      rw [pow_succ', nsmul_eq_mul, nsmul_eq_mul, Nat.cast_succ, add_mul, one_mul,
        ← mul_assoc, (Nat.cast_commute k Z).eq, mul_assoc]
    have hD3 : Summable fun k : ℕ => Z * (k • Z ^ k) := hS.mul_left Z
    have hR3 : Summable fun k : ℕ => Z * Z ^ k := hT.mul_left Z
    simp_rw [hsplit]
    rw [hD3.tsum_add hR3, hS.tsum_mul_left, hT.tsum_mul_left]
    rfl
  have hDD : Dg Z = Z * Dg Z + Z * geo Z := hD1.trans hD2
  have hDe : (1 - Z) * Dg Z = Z * geo Z := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add, add_comm]
    exact hDD
  have h := congrArg (fun X => geo Z * X) hDe
  simp only [← mul_assoc, geo_mul_one_sub hZ, one_mul] at h
  rw [h]

theorem geo_mul_self (hZ : ‖Z‖ < 1) : geo Z * Z = geo Z - 1 := by
  have e1 : geo Z - geo Z * Z = 1 := by rw [← geo_mul_one_sub hZ, mul_sub, mul_one]
  exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp e1).symm

theorem geo_comm (hZ : ‖Z‖ < 1) : geo Z * Z = Z * geo Z :=
  inv_comm (((Commute.one_left Z).sub_left (Commute.refl Z)).eq) (geo_mul_one_sub hZ)
    (one_sub_mul_geo hZ)

theorem hasSum_geo_apply (hZ : ‖Z‖ < 1) (f : L2R) :
    HasSum (fun k : ℕ => (Z ^ k) f) (geo Z f) :=
  (summable_pow' hZ).hasSum.mapL (ContinuousLinearMap.apply ℂ L2R f)

theorem hasSum_Dg_apply (hZ : ‖Z‖ < 1) (f : L2R) :
    HasSum (fun k : ℕ => (k • Z ^ k) f) (Dg Z f) :=
  (summable_Dg hZ).hasSum.mapL (ContinuousLinearMap.apply ℂ L2R f)

/-- Iterated commutation: `U Zᵏ f = Zᵏ (U + k c) f`. -/
theorem hasPos_pow (c : ℂ)
    (hZ : ∀ {f g : L2R}, HasPos f g → HasPos (Z f) (Z g + c • Z f)) {f g : L2R}
    (h : HasPos f g) (k : ℕ) :
    HasPos ((Z ^ k) f) ((Z ^ k) (g + ((k : ℂ) * c) • f)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := hZ ih
    have e : ∀ x : L2R, (Z ^ (k + 1)) x = Z ((Z ^ k) x) := by
      intro x
      rw [pow_succ', mul_apply_eq_comp]
    have e2 : (Z ^ k) (g + (((k + 1 : ℕ) : ℂ) * c) • f)
        = (Z ^ k) (g + ((k : ℂ) * c) • f) + c • (Z ^ k) f := by
      rw [← map_smul, ← map_add, add_assoc, ← add_smul]
      congr 2
      push_cast
      ring_nf
    rw [e f, e (g + _), e2, map_add, map_smul]
    exact this

/-- **Domain invariance and exact commutator for a Neumann resolvent.** -/
theorem hasPos_geo (hZ : ‖Z‖ < 1) (c : ℂ)
    (hc : ∀ {f g : L2R}, HasPos f g → HasPos (Z f) (Z g + c • Z f)) {f g : L2R}
    (h : HasPos f g) : HasPos (geo Z f) (geo Z (g + c • (geo Z - 1) f)) := by
  let F : ℕ → L2R := fun n => ∑ k ∈ Finset.range n, (Z ^ k) f
  let G : ℕ → L2R := fun n => ∑ k ∈ Finset.range n, (Z ^ k) (g + ((k : ℂ) * c) • f)
  have hFG : ∀ n, HasPos (F n) (G n) := fun n =>
    HasPos.sum _ _ _ fun k _ => hasPos_pow c hc h k
  have hF : Tendsto F atTop (𝓝 (geo Z f)) := (hasSum_geo_apply hZ f).tendsto_sum_nat
  have hterm : ∀ k : ℕ, (Z ^ k) (g + ((k : ℂ) * c) • f)
      = (Z ^ k) g + c • ((k • Z ^ k) f) := by
    intro k
    rw [map_add, map_smul, add_right_inj, smul_apply,
      ← Nat.cast_smul_eq_nsmul ℂ k, smul_smul, mul_comm]
  have hGs : HasSum (fun k : ℕ => (Z ^ k) (g + ((k : ℂ) * c) • f))
      (geo Z g + c • Dg Z f) := by
    simp_rw [hterm]
    exact (hasSum_geo_apply hZ g).add ((hasSum_Dg_apply hZ f).const_smul c)
  have hG : Tendsto G atTop (𝓝 (geo Z g + c • Dg Z f)) := hGs.tendsto_sum_nat
  have key := HasPos.of_tendsto hF hG hFG
  have e : geo Z g + c • Dg Z f = geo Z (g + c • (geo Z - 1) f) := by
    have hc2 : ∀ x : L2R, Z (geo Z x) = geo Z (Z x) := fun x => by
      have := congrArg (fun X => X x) (geo_comm hZ)
      simpa [mul_apply_eq_comp] using this.symm
    simp only [Dg_eq hZ, ← geo_mul_self hZ, map_add, map_smul, mul_apply_eq_comp, hc2]
  rwa [e] at key

end General

/-- Translation: `U τ_c f = τ_c (U − c) f`. -/
theorem hasPos_shift (c : ℝ) {f g : L2R} (h : HasPos f g) :
    HasPos (shift c f) (shift c g - (c : ℂ) • shift c f) := by
  unfold HasPos at *
  have h1 : ∀ᵐ u : ℝ ∂volume, (g : ℝ → ℂ) (u + c) = ((u + c : ℝ) : ℂ) * (f : ℝ → ℂ) (u + c) :=
    (measurePreserving_add_right volume c).quasiMeasurePreserving.ae h
  filter_upwards [h1, Lp.coeFn_sub (shift c g) ((c : ℂ) • shift c f),
    Lp.coeFn_smul (c : ℂ) (shift c f), shift_ae c f, shift_ae c g] with u e1 e2 e3 e4 e5
  rw [e2]
  simp only [Pi.sub_apply]
  rw [e3]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [e4, e5, e1]
  push_cast
  ring

theorem hasPos_T (p : ℕ+) {f g : L2R} (h : HasPos f g) :
    HasPos (T p f) (T p g + (-(lg p : ℂ)) • T p f) := by
  have := hasPos_spread (1 / 2) p h
  rw [neg_smul, ← sub_eq_add_neg]
  exact this

theorem hasPos_Ts (p : ℕ+) {f g : L2R} (h : HasPos f g) :
    HasPos (Ts p f) (Ts p g + (lg p : ℂ) • Ts p f) := by
  have h1 := (hasPos_shift (-lg p) h).smul (cc p : ℂ)
  have e1 : Ts p f = (cc p : ℂ) • shift (-lg p) f := by
    rw [Ts_eq, smul_apply, sh_apply]
  have e2 : Ts p g + (lg p : ℂ) • Ts p f
      = (cc p : ℂ) • (shift (-lg p) g - ((-lg p : ℝ) : ℂ) • shift (-lg p) f) := by
    rw [Ts_eq]
    simp only [smul_apply, sh_apply, Complex.ofReal_neg, neg_smul, sub_neg_eq_add, smul_add,
      smul_smul]
    rw [mul_comm]
  rw [e2, e1]
  exact h1

theorem norm_Ts {p : ℕ+} (hp : 1 < (p : ℕ)) : ‖Ts p‖ < 1 := by
  have : ‖Ts p‖ = ‖T p‖ := LinearIsometryEquiv.norm_map _ _
  rw [this]
  exact norm_T_lt_one hp

theorem Rs_eq_geo {p : ℕ+} (hp : 1 < (p : ℕ)) : Rs p = geo (Ts p) := by
  calc Rs p = Rs p * ((1 - Ts p) * geo (Ts p)) := by rw [one_sub_mul_geo (norm_Ts hp), mul_one]
    _ = (Rs p * (1 - Ts p)) * geo (Ts p) := by rw [mul_assoc]
    _ = geo (Ts p) := by rw [Rs_mul hp, one_mul]

/-- **Domain invariance for `R_p^*`.** -/
theorem hasPos_Rs {p : ℕ+} (hp : 1 < (p : ℕ)) {f g : L2R} (h : HasPos f g) :
    HasPos (Rs p f) (Rs p (g + (lg p : ℂ) • (Rs p - 1) f)) := by
  rw [Rs_eq_geo hp]
  exact hasPos_geo (norm_Ts hp) (lg p : ℂ) (fun {_ _} hh => hasPos_Ts p hh) h

theorem adjoint_A (p : ℕ+) :
    ContinuousLinearMap.adjoint (A p) = (lg p : ℂ) • (Rs p - 1) := by
  unfold A Rs
  rw [map_smulₛₗ, map_sub, adjoint_one', Complex.conj_ofReal]

theorem hasPos_one_sub_T (p : ℕ+) {f g : L2R} (h : HasPos f g) :
    HasPos ((1 - T p) f) ((1 - T p) g + (lg p : ℂ) • T p f) := by
  have := h.sub (hasPos_T p h)
  have e : (1 - T p) g + (lg p : ℂ) • T p f = g - (T p g + (-(lg p : ℂ)) • T p f) := by
    simp only [sub_apply, one_apply_eq_self, neg_smul]
    abel
  rw [e]
  simpa only [sub_apply, one_apply_eq_self] using this

theorem hasPos_one_sub_Ts (p : ℕ+) {f g : L2R} (h : HasPos f g) :
    HasPos ((1 - Ts p) f) ((1 - Ts p) g - (lg p : ℂ) • Ts p f) := by
  have := h.sub (hasPos_Ts p h)
  have e : (1 - Ts p) g - (lg p : ℂ) • Ts p f = g - (Ts p g + (lg p : ℂ) • Ts p f) := by
    simp only [sub_apply, one_apply_eq_self]
    abel
  rw [e]
  simpa only [sub_apply, one_apply_eq_self] using this

/-- `S_p A_p^* = (log p) T_p^* R_p`. -/
theorem S_mul_adjoint_A {p : ℕ+} (hp : 1 < (p : ℕ)) :
    S p * ContinuousLinearMap.adjoint (A p) = (lg p : ℂ) • (Ts p * R p) := by
  rw [adjoint_A, mul_smul_right', mul_sub, mul_one, S_mul_Rs hp]
  congr 1
  unfold S
  rw [sub_mul, one_mul]
  abel

/-- **Wigner–Smith identity in relation form (single prime).**
`f ∈ Dom(U)` implies `S_p f ∈ Dom(U)` and `U S_p f = S_p (U − P_p) f`, where
`P_p = A_p + A_p^*`; that is `S_p^* U S_p = U − P_p` on `Dom(U)`. -/
theorem wigner_smith {p : ℕ+} (hp : 1 < (p : ℕ)) {f g : L2R} (h : HasPos f g) :
    HasPos (S p f) (S p (g - (A p + ContinuousLinearMap.adjoint (A p)) f)) := by
  have h2 := hasPos_one_sub_Ts p (hasPos_R hp h)
  have e1 : S p f = (1 - Ts p) (R p f) := rfl
  have e2 : S p (g - (A p + ContinuousLinearMap.adjoint (A p)) f)
      = (1 - Ts p) (R p (g - A p f)) - (lg p : ℂ) • Ts p (R p f) := by
    have h3 := congrArg (fun X => X f) (S_mul_adjoint_A hp)
    simp only [mul_apply_eq_comp, smul_apply] at h3
    rw [add_apply, sub_add_eq_sub_sub, map_sub, h3]
    rfl
  rw [e1, e2]
  exact h2

/-- **`S_p` maps `Dom(U)` onto `Dom(U)`.** -/
theorem S_dom_iff {p : ℕ+} (hp : 1 < (p : ℕ)) (f : L2R) :
    (∃ g, HasPos f g) ↔ ∃ y, HasPos (S p f) y := by
  constructor
  · rintro ⟨g, h⟩
    exact ⟨_, wigner_smith hp h⟩
  · rintro ⟨y, h⟩
    have hf : f = Rs p ((1 - T p) (S p f)) := by
      have := congrArg (fun X => X f) (S_unitary hp).1
      simp only [adjoint_S, mul_apply_eq_comp, one_apply_eq_self] at this
      exact this.symm
    have := hasPos_Rs hp (hasPos_one_sub_T p h)
    rw [← hf] at this
    exact ⟨_, this⟩

end GppScattTimeDelay
