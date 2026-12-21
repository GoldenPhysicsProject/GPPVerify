/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.CommStabPosition
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Position–dilation commutator, layer 2: the resolvent `(I − T_{p,1/2})⁻¹` and domain invariance

For a prime `p ≥ 2` write `T_p = T_{p,1/2}` (`(T_p f)(u) = p^{-1/2} f(u + log p)`), so
`‖T_p‖ ≤ p^{-1/2} < 1`. The resolvent `R_p = (I − T_p)⁻¹ = ∑ₖ T_pᵏ` is a bounded operator, and

* `A_p := (log p) T_p (I − T_p)⁻¹ = (log p)(R_p − I)` is the bounded von Mangoldt prime operator;
* **domain invariance and the exact commutator**: `f ∈ Dom(U)` implies `R_p f ∈ Dom(U)` and
  `U R_p f = R_p (U − A_p) f`;
* the same for finite products `R_l = ∏_{p ∈ l} R_p` over a list of primes with
  `A_l = ∑_{p ∈ l} A_p`: `U R_l f = R_l (U − A_l) f`.
-/

noncomputable section

namespace GppCommStabResolvent

open MeasureTheory GppAlphaHalfShift GppCommStabPosition Filter Topology

/-- The critical spread contraction `T_p = T_{p,1/2}`. -/
def T (p : ℕ+) : L2R →L[ℂ] L2R := spread (1 / 2) p

/-- `log p` as a real number. -/
def lg (p : ℕ+) : ℝ := Real.log ((p : ℕ) : ℝ)

theorem norm_T_le (p : ℕ+) : ‖T p‖ ≤ ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold T spread
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  have h1 : ‖(shift (Real.log ((p : ℕ) : ℝ))).toContinuousLinearMap‖ ≤ 1 :=
    LinearIsometry.norm_toContinuousLinearMap_le _
  have h2 : ‖((((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ = ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg]
    exact Real.rpow_nonneg (posR' p).le _
  rw [h2]
  calc ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ‖(shift (Real.log ((p : ℕ) : ℝ))).toContinuousLinearMap‖
      ≤ ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (posR' p).le _)
    _ = _ := mul_one _

theorem norm_T_lt_one {p : ℕ+} (hp : 1 < (p : ℕ)) : ‖T p‖ < 1 := by
  refine (norm_T_le p).trans_lt ?_
  have hp' : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast hp
  exact Real.rpow_lt_one_of_one_lt_of_neg hp' (by norm_num)

theorem T_comm (p q : ℕ+) : Commute (T p) (T q) := by
  have key : ∀ (p q : ℕ+) (f : L2R), T p (T q f) =
      ((((((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
        ((((q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) •
        shift (Real.log ((p : ℕ) : ℝ) + Real.log ((q : ℕ) : ℝ)) f := by
    intro p q f
    unfold T
    rw [spread_apply, spread_apply, map_smul, shift_shift, smul_smul]
  refine ContinuousLinearMap.ext fun f => ?_
  change T p (T q f) = T q (T p f)
  rw [key, key, mul_comm, add_comm]

/-- The resolvent `(I − T_p)⁻¹ = ∑ₖ T_pᵏ`. -/
def R (p : ℕ+) : L2R →L[ℂ] L2R := ∑' k : ℕ, T p ^ k

/-- The bounded von Mangoldt prime operator `A_p = (log p) T_p (I − T_p)⁻¹ = (log p)(R_p − I)`. -/
def A (p : ℕ+) : L2R →L[ℂ] L2R := (lg p : ℂ) • (R p - 1)

section
variable {p : ℕ+} (hp : 1 < (p : ℕ))
include hp

theorem summable_T_pow : Summable fun k : ℕ => T p ^ k :=
  summable_geometric_of_norm_lt_one (norm_T_lt_one hp)

theorem R_mul : R p * (1 - T p) = 1 :=
  geom_series_mul_neg _ (norm_T_lt_one hp)

theorem mul_R : (1 - T p) * R p = 1 :=
  mul_neg_geom_series _ (norm_T_lt_one hp)

theorem hasSum_R_apply (f : L2R) : HasSum (fun k : ℕ => (T p ^ k) f) (R p f) :=
  ((summable_T_pow hp).hasSum.mapL
    (ContinuousLinearMap.apply ℂ L2R f))

theorem R_comm_T : Commute (R p) (T p) := by
  have h1 := R_mul hp
  have h2 := mul_R hp
  have : R p * T p = T p * R p := by
    have e1 : R p - R p * T p = 1 := by rw [← h1, mul_sub, mul_one]
    have e2 : R p - T p * R p = 1 := by rw [← h2, sub_mul, one_mul]
    exact sub_right_injective (e1.trans e2.symm)
  exact this

/-- `R = 1 + T R`. -/
theorem R_eq : R p = 1 + T p * R p := by
  have e2 : R p - T p * R p = 1 := by
    rw [← mul_R hp, sub_mul, one_mul]
  rw [← e2]; abel

/-- The first-moment series `D = ∑ₖ k Tᵏ`. -/
def D (p : ℕ+) : L2R →L[ℂ] L2R := ∑' k : ℕ, k • T p ^ k

theorem summable_D : Summable fun k : ℕ => k • T p ^ k := by
  have hr : ‖‖T p‖‖ < 1 := by simpa using norm_T_lt_one hp
  have hs := summable_norm_pow_mul_geometric_of_norm_lt_one 1 hr
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖((k : ℝ) ^ 1 * ‖T p‖ ^ k)‖) hs ?_
  intro k
  rw [pow_one, Real.norm_of_nonneg (by positivity)]
  refine norm_nsmul_le.trans ?_
  rcases k with _ | k
  · simp
  · exact mul_le_mul_of_nonneg_left (norm_pow_le' _ k.succ_pos) (Nat.cast_nonneg _)

theorem D_eq : D p = R p * T p * R p := by
  -- `D = T D + T R`, hence `(1 - T) D = T R`
  have hS := summable_D hp
  have hT := summable_T_pow hp
  have hD1 : D p = ∑' k : ℕ, (k + 1) • T p ^ (k + 1) := by
    unfold D
    rw [hS.tsum_eq_zero_add]
    simp
  have hD2 : ∑' k : ℕ, (k + 1) • T p ^ (k + 1)
      = T p * D p + T p * R p := by
    have hsplit : ∀ k : ℕ, (k + 1) • T p ^ (k + 1)
        = T p * (k • T p ^ k) + T p * T p ^ k := by
      intro k
      rw [pow_succ', nsmul_eq_mul, nsmul_eq_mul, Nat.cast_succ, add_mul, one_mul,
        ← mul_assoc, (Nat.cast_commute k (T p)).eq, mul_assoc]
    have hD3 : Summable fun k : ℕ => T p * (k • T p ^ k) := hS.mul_left (T p)
    have hR3 : Summable fun k : ℕ => T p * T p ^ k := hT.mul_left (T p)
    simp_rw [hsplit]
    rw [hD3.tsum_add hR3, hS.tsum_mul_left, hT.tsum_mul_left]
    rfl
  have hDD : D p = T p * D p + T p * R p := hD1.trans hD2
  have hDe : (1 - T p) * D p = T p * R p := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add, add_comm]
    exact hDD
  have h := congrArg (fun X => R p * X) hDe
  simp only [← mul_assoc, R_mul hp, one_mul] at h
  rw [h]

theorem R_T : R p * T p = R p - 1 := by
  have e1 : R p - R p * T p = 1 := by rw [← R_mul hp, mul_sub, mul_one]
  exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp e1).symm

theorem hasSum_D_apply (f : L2R) : HasSum (fun k : ℕ => (k • T p ^ k) f) (D p f) :=
  ((summable_D hp).hasSum.mapL (ContinuousLinearMap.apply ℂ L2R f))

/-- **Domain invariance and the exact commutator (single prime).**
`f ∈ Dom(U)` implies `R_p f ∈ Dom(U)` and `U R_p f = R_p (U − A_p) f`. -/
theorem hasPos_R {f g : L2R} (h : HasPos f g) : HasPos (R p f) (R p (g - A p f)) := by
  set ℓ : ℂ := (lg p : ℂ) with hℓ
  let F : ℕ → L2R := fun n => ∑ k ∈ Finset.range n, (T p ^ k) f
  let G : ℕ → L2R := fun n => ∑ k ∈ Finset.range n, (T p ^ k) (g - ((k : ℂ) * ℓ) • f)
  have hFG : ∀ n, HasPos (F n) (G n) := fun n =>
    HasPos.sum _ _ _ fun k _ => hasPos_spread_pow (1 / 2) p h k
  have hF : Tendsto F atTop (𝓝 (R p f)) := (hasSum_R_apply hp f).tendsto_sum_nat
  have hterm : ∀ k : ℕ, (T p ^ k) (g - ((k : ℂ) * ℓ) • f)
      = (T p ^ k) g - ℓ • ((k • T p ^ k) f) := by
    intro k
    rw [map_sub, map_smul, sub_right_inj, smul_apply,
      ← Nat.cast_smul_eq_nsmul ℂ k, smul_smul, mul_comm]
  have hGs : HasSum (fun k : ℕ => (T p ^ k) (g - ((k : ℂ) * ℓ) • f))
      (R p g - ℓ • D p f) := by
    simp_rw [hterm]
    exact (hasSum_R_apply hp g).sub ((hasSum_D_apply hp f).const_smul ℓ)
  have hG : Tendsto G atTop (𝓝 (R p g - ℓ • D p f)) := hGs.tendsto_sum_nat
  have key := HasPos.of_tendsto hF hG hFG
  have e : R p g - ℓ • D p f = R p (g - A p f) := by
    have hRT := R_T hp
    simp only [A, D_eq hp, hRT, map_sub, map_smul, smul_apply, sub_apply,
      mul_apply_eq_comp, one_apply_eq_self,
      hℓ]
  rwa [e] at key

end

/-- The resolvents `R_p`, `R_q` commute. -/
theorem R_comm {p q : ℕ+} (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ)) : Commute (R p) (R q) := by
  have hc : Commute (1 - T p) (1 - T q) :=
    (Commute.one_right (1 - T p)).sub_right ((Commute.one_left (T q)).sub_left (T_comm p q))
  have hab : (1 - T p) * (1 - T q) = (1 - T q) * (1 - T p) := hc.eq
  have h1 : R p * (1 - T q) = (1 - T q) * R p := by
    calc R p * (1 - T q) = R p * (1 - T q) * ((1 - T p) * R p) := by rw [mul_R hp, mul_one]
      _ = R p * ((1 - T q) * (1 - T p)) * R p := by simp only [mul_assoc]
      _ = R p * ((1 - T p) * (1 - T q)) * R p := by rw [hab]
      _ = (R p * (1 - T p)) * (1 - T q) * R p := by simp only [mul_assoc]
      _ = (1 - T q) * R p := by rw [R_mul hp, one_mul]
  show R p * R q = R q * R p
  calc R p * R q = (R q * (1 - T q)) * (R p * R q) := by rw [R_mul hq, one_mul]
    _ = R q * ((1 - T q) * R p) * R q := by simp only [mul_assoc]
    _ = R q * (R p * (1 - T q)) * R q := by rw [h1]
    _ = R q * R p * ((1 - T q) * R q) := by simp only [mul_assoc]
    _ = R q * R p := by rw [mul_R hq, mul_one]

theorem A_comm_R {p q : ℕ+} (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ)) : Commute (A p) (R q) := by
  have hc : (R p - 1) * R q = R q * (R p - 1) :=
    ((R_comm hp hq).sub_left (Commute.one_left _)).eq
  show A p * R q = R q * A p
  refine ContinuousLinearMap.ext fun x => ?_
  have hx := congrArg (fun X => X x) hc
  simp only [mul_apply_eq_comp] at hx
  simp only [A, mul_apply_eq_comp, smul_apply, map_smul]
  rw [hx]

/-- Product of resolvents over a list of primes. -/
def Rl (l : List ℕ+) : L2R →L[ℂ] L2R := (l.map R).prod

/-- Sum of the von Mangoldt operators over a list of primes. -/
def Al (l : List ℕ+) : L2R →L[ℂ] L2R := (l.map A).sum

/-- **Domain invariance and the exact commutator (finite product).**
For a list `l` of primes, `f ∈ Dom(U)` implies `R_l f ∈ Dom(U)` and `U R_l f = R_l (U − A_l) f`. -/
theorem hasPos_Rl : ∀ (l : List ℕ+), (∀ p ∈ l, 1 < (p : ℕ)) → ∀ {f g : L2R}, HasPos f g →
    HasPos (Rl l f) (Rl l (g - Al l f)) := by
  intro l
  induction l with
  | nil =>
    intro _ f g h
    simpa [Rl, Al] using h
  | cons p l ih =>
    intro hl f g h
    have hp : 1 < (p : ℕ) := hl p (List.mem_cons_self ..)
    have hl' : ∀ q ∈ l, 1 < (q : ℕ) := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have h1 := hasPos_R hp (ih hl' h)
    have hcomm : Commute (A p) (Rl l) :=
      Commute.list_prod_right _ _ (by
        intro x hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact A_comm_R hp (hl' q hq))
    have hA : A p (Rl l f) = Rl l (A p f) := by
      have := congrArg (fun X => X f) hcomm.eq
      simpa only [mul_apply_eq_comp] using this
    have e : Rl l (g - Al l f) - A p (Rl l f) = Rl l (g - Al (p :: l) f) := by
      rw [hA, ← map_sub]
      congr 1
      simp only [Al, List.map_cons, List.sum_cons, add_apply]
      abel
    have hRl : Rl (p :: l) = R p * Rl l := by simp [Rl]
    rw [hRl, mul_apply_eq_comp, mul_apply_eq_comp, ← e]
    exact h1

end GppCommStabResolvent
