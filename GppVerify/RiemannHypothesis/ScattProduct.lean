/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.ScattTimeDelay
import GppVerify.RiemannHypothesis.CommStabLag

/-!
# Prime scattering, layer 4: the finite product `S_M^{pr}`, intertwining, and stabilization

For a list `l` of primes put `S_l = ∏_{p ∈ l} S_p`, `E_l = ∏_{p ∈ l} (I − T_p)⁻¹` and
`P_l = ∑_{p ∈ l} (A_p + A_p^*)`. With `l = (primesUpTo M).toList` these are `S_M^{pr}`, `E_M`
and `P_M^{lag}`. This module proves

* the `S_p` commute with each other and with every `A_q`, `A_q^*`, and `S_l` is unitary;
* the prime vacuum intertwining `S_l E_l^* = E_l`;
* the **finite-product Wigner–Smith identity** `HasPos f g → HasPos (S_l f) (S_l (g − P_l f))`,
  i.e. `S_l^* U S_l = U − P_l` on `Dom(U)`;
* the **quadratic-form identity** `⟪S_l f, U S_l f⟫ − ⟪f, U f⟫ = −⟪f, P_l f⟫` (with `U` encoded by
  `HasPos`), and its independence of `M` for `M ≥ ⌊e^L⌋` when the autocorrelation of `f` vanishes
  beyond `L`.
-/

noncomputable section

namespace GppScattProduct

open GppAlphaHalfShift GppCommStabPosition GppCommStabResolvent GppCommStabLag GppScattAdjoint
  GppScattCayley GppScattTimeDelay ContinuousLinearMap
open scoped InnerProductSpace

theorem Rs_Ts_comm {p q : ℕ+} (hp : 1 < (p : ℕ)) : Commute (Rs p) (Ts q) := by
  have h' : Commute (1 - Ts p) (Ts q) := (Commute.one_left _).sub_left (Ts_comm p q)
  exact inv_comm h'.eq (Rs_mul hp) (mul_Rs hp)

theorem Rs_R_comm {p q : ℕ+} (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ)) : Commute (Rs p) (R q) := by
  have h' : Commute (1 - Ts p) (R q) :=
    (Commute.one_left _).sub_left (R_Ts_comm hq).symm
  exact inv_comm h'.eq (Rs_mul hp) (mul_Rs hp)

theorem S_R_comm {p q : ℕ+} (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ)) : Commute (S q) (R p) := by
  have c1 : Commute (1 - Ts q) (R p) := (Commute.one_left _).sub_left (R_Ts_comm hp).symm
  exact c1.mul_left (R_comm hq hp)

theorem S_comm {p q : ℕ+} (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ)) : Commute (S p) (S q) := by
  have c1 : Commute (1 - Ts p) (1 - Ts q) :=
    (Commute.one_left _).sub_left ((Commute.one_right (Ts p)).sub_right (Ts_comm p q))
  have c2 : Commute (1 - Ts p) (R q) := (Commute.one_left _).sub_left (R_Ts_comm hq).symm
  have c3 : Commute (R p) (1 - Ts q) := (Commute.one_right _).sub_right (R_Ts_comm hp)
  have e1 : Commute (1 - Ts p) ((1 - Ts q) * R q) := c1.mul_right c2
  have e2 : Commute (R p) ((1 - Ts q) * R q) := c3.mul_right (R_comm hp hq)
  exact e1.mul_left e2

theorem S_Rs_comm {p q : ℕ+} (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ)) : Commute (S q) (Rs p) := by
  have c1 : Commute (1 - Ts q) (Rs p) := (Commute.one_left _).sub_left (Rs_Ts_comm hp).symm
  exact c1.mul_left (Rs_R_comm hp hq).symm

theorem S_A_comm {p q : ℕ+} (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ)) : Commute (S q) (A p) :=
  commute_smul_right ((S_R_comm hp hq).sub_right (Commute.one_right _))

theorem S_adjoint_A_comm {p q : ℕ+} (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ)) :
    Commute (S q) (ContinuousLinearMap.adjoint (A p)) := by
  rw [adjoint_A]
  exact commute_smul_right ((S_Rs_comm hp hq).sub_right (Commute.one_right _))

/-- `P_p = A_p + A_p^*`. -/
def Pp (p : ℕ+) : L2R →L[ℂ] L2R := A p + ContinuousLinearMap.adjoint (A p)

theorem S_Pp_comm {p q : ℕ+} (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ)) : Commute (S q) (Pp p) :=
  (S_A_comm hp hq).add_right (S_adjoint_A_comm hp hq)

/-- The finite product `S_l = ∏_{p ∈ l} S_p`. -/
def Sl (l : List ℕ+) : L2R →L[ℂ] L2R := (l.map S).prod

/-- `P_l = ∑_{p ∈ l} (A_p + A_p^*)`. -/
def Pl (l : List ℕ+) : L2R →L[ℂ] L2R := (l.map Pp).sum

/-- **`S_l` is unitary.** -/
theorem Sl_unitary : ∀ (l : List ℕ+), (∀ p ∈ l, 1 < (p : ℕ)) →
    ContinuousLinearMap.adjoint (Sl l) * Sl l = 1 ∧ Sl l * ContinuousLinearMap.adjoint (Sl l) = 1 := by
  intro l
  induction l with
  | nil =>
    intro _
    simp [Sl, adjoint_one']
  | cons p l ih =>
    intro hl
    have hp : 1 < (p : ℕ) := hl p (List.mem_cons_self ..)
    have ih' := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hu := S_unitary hp
    have e : Sl (p :: l) = S p * Sl l := by simp [Sl]
    rw [e, adjoint_mul']
    constructor
    · calc ContinuousLinearMap.adjoint (Sl l) * ContinuousLinearMap.adjoint (S p) * (S p * Sl l)
          = ContinuousLinearMap.adjoint (Sl l) *
              (ContinuousLinearMap.adjoint (S p) * S p) * Sl l := by simp only [mul_assoc]
        _ = 1 := by rw [hu.1, mul_one, ih'.1]
    · calc S p * Sl l * (ContinuousLinearMap.adjoint (Sl l) * ContinuousLinearMap.adjoint (S p))
          = S p * (Sl l * ContinuousLinearMap.adjoint (Sl l)) *
              ContinuousLinearMap.adjoint (S p) := by simp only [mul_assoc]
        _ = 1 := by rw [ih'.2, mul_one, hu.2]

theorem Sl_comm_Pp {p : ℕ+} (hp : 1 < (p : ℕ)) : ∀ (l : List ℕ+), (∀ q ∈ l, 1 < (q : ℕ)) →
    Commute (Sl l) (Pp p) := by
  intro l hl
  refine Commute.list_prod_left _ _ ?_
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact S_Pp_comm hp (hl q hq)

/-- **Prime vacuum intertwining.** `S_l E_l^* = E_l`, with `E_l = ∏_{p ∈ l} (I − T_p)⁻¹`. -/
theorem Sl_mul_adjoint_Rl : ∀ (l : List ℕ+), (∀ p ∈ l, 1 < (p : ℕ)) →
    Sl l * ContinuousLinearMap.adjoint (Rl l) = Rl l := by
  intro l
  induction l with
  | nil =>
    intro _
    simp [Sl, Rl, adjoint_one']
  | cons p l ih =>
    intro hl
    have hp : 1 < (p : ℕ) := hl p (List.mem_cons_self ..)
    have ih' := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have e : Sl (p :: l) = S p * Sl l := by simp [Sl]
    have e2 : Rl (p :: l) = R p * Rl l := by simp [Rl]
    have hc : Commute (Rl l) (Rs p) := by
      refine Commute.list_prod_left _ _ ?_
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact (Rs_R_comm hp (hl q (List.mem_cons_of_mem _ hq))).symm
    rw [e, e2, adjoint_mul']
    unfold Rs at hc
    calc S p * Sl l * (ContinuousLinearMap.adjoint (Rl l) * ContinuousLinearMap.adjoint (R p))
        = S p * (Sl l * ContinuousLinearMap.adjoint (Rl l)) * ContinuousLinearMap.adjoint (R p) := by
          simp only [mul_assoc]
      _ = S p * Rl l * ContinuousLinearMap.adjoint (R p) := by rw [ih']
      _ = S p * (Rl l * ContinuousLinearMap.adjoint (R p)) := by rw [mul_assoc]
      _ = S p * (ContinuousLinearMap.adjoint (R p) * Rl l) := by rw [hc.eq]
      _ = (S p * Rs p) * Rl l := by rw [← mul_assoc]; rfl
      _ = R p * Rl l := by rw [S_mul_Rs hp]

/-- **Finite-product Wigner–Smith identity (relation form).**
`HasPos f g → HasPos (S_l f) (S_l (g − P_l f))`, i.e. `S_l^* U S_l = U − P_l` on `Dom(U)`. -/
theorem wigner_smith_Sl : ∀ (l : List ℕ+), (∀ p ∈ l, 1 < (p : ℕ)) → ∀ {f g : L2R},
    HasPos f g → HasPos (Sl l f) (Sl l (g - Pl l f)) := by
  intro l
  induction l with
  | nil =>
    intro _ f g h
    simpa [Sl, Pl] using h
  | cons p l ih =>
    intro hl f g h
    have hp : 1 < (p : ℕ) := hl p (List.mem_cons_self ..)
    have hl' : ∀ q ∈ l, 1 < (q : ℕ) := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have h1 := wigner_smith hp (ih hl' h)
    have e : Sl (p :: l) = S p * Sl l := by simp [Sl]
    have e2 : Pl (p :: l) = Pp p + Pl l := by simp [Pl]
    have hcm : ∀ x : L2R, Pp p (Sl l x) = Sl l (Pp p x) := fun x => by
      have := congrArg (fun X => X x) (Sl_comm_Pp hp l hl').eq
      simpa [mul_apply_eq_comp] using this.symm
    have hPp : Pp p = A p + ContinuousLinearMap.adjoint (A p) := rfl
    have e3 : S p (Sl l (g - Pl l f) - (A p + ContinuousLinearMap.adjoint (A p)) (Sl l f))
        = Sl (p :: l) (g - Pl (p :: l) f) := by
      rw [← hPp, hcm, e, e2, mul_apply_eq_comp, ← map_sub]
      congr 2
      rw [add_apply]
      abel
    rw [e3] at h1
    rw [e, mul_apply_eq_comp]
    exact h1

theorem primes_gt_one (M : ℕ) : ∀ p ∈ (primesUpTo M).toList, 1 < (p : ℕ) := fun _ hp =>
  one_lt_of_mem (Finset.mem_toList.mp hp)

/-- `S_M^{pr} = ∏_{p ≤ M} S_p`. -/
def SM (M : ℕ) : L2R →L[ℂ] L2R := Sl (primesUpTo M).toList

/-- `E_M = ∏_{p ≤ M} (I − T_p)⁻¹`. -/
def EM (M : ℕ) : L2R →L[ℂ] L2R := Rl (primesUpTo M).toList

theorem PM_eq_Pl (M : ℕ) : PM M = Pl (primesUpTo M).toList := by
  have hl : ((primesUpTo M).toList.map Pp).sum = ∑ p ∈ primesUpTo M, Pp p :=
    Finset.sum_map_toList _ _
  unfold PM AM Pl
  rw [hl]
  unfold Pp
  rw [Finset.sum_add_distrib, map_sum]

theorem SM_unitary (M : ℕ) :
    ContinuousLinearMap.adjoint (SM M) * SM M = 1 ∧
      SM M * ContinuousLinearMap.adjoint (SM M) = 1 :=
  Sl_unitary _ (primes_gt_one M)

/-- **Prime vacuum intertwining:** `S_M^{pr} (E_M)^* = E_M`. -/
theorem SM_mul_adjoint_EM (M : ℕ) : SM M * ContinuousLinearMap.adjoint (EM M) = EM M :=
  Sl_mul_adjoint_Rl _ (primes_gt_one M)

/-- **`(S_M^{pr})^* U S_M^{pr} − U = −P_M^{lag}` on `Dom(U)`, in relation form.** -/
theorem wigner_smith_SM (M : ℕ) {f g : L2R} (h : HasPos f g) :
    HasPos (SM M f) (SM M (g - PM M f)) := by
  rw [PM_eq_Pl]
  exact wigner_smith_Sl _ (primes_gt_one M) h

/-- **Quadratic-form identity.** `⟪S_M f, U S_M f⟫ − ⟪f, U f⟫ = −⟪f, P_M f⟫`. -/
theorem inner_SM_sub (M : ℕ) {f g y : L2R} (h : HasPos f g) (hy : HasPos (SM M f) y) :
    ⟪SM M f, y⟫_ℂ - ⟪f, g⟫_ℂ = -⟪f, PM M f⟫_ℂ := by
  have hyeq : y = SM M (g - PM M f) := hy.unique (wigner_smith_SM M h)
  have hu := (SM_unitary M).1
  have hf : ContinuousLinearMap.adjoint (SM M) (SM M f) = f := by
    have := congrArg (fun X => X f) hu
    simpa [mul_apply_eq_comp] using this
  have key : ⟪SM M f, SM M (g - PM M f)⟫_ℂ = ⟪f, g - PM M f⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hf]
  rw [hyeq, key, inner_sub_right]
  ring

/-- **Stabilization.** If the autocorrelation of `f` vanishes beyond `L`, the quadratic-form
increment `⟪S_M f, U S_M f⟫ − ⟪f, U f⟫` is independent of `M` for `M ≥ ⌊e^L⌋`. -/
theorem inner_SM_stable {L : ℝ} {f g : L2R} (hf : AutoVanish L f) (h : HasPos f g) {M M' : ℕ}
    (hM : ⌊Real.exp L⌋₊ ≤ M) (hMM' : M ≤ M') {y y' : L2R} (hy : HasPos (SM M f) y)
    (hy' : HasPos (SM M' f) y') :
    ⟪SM M' f, y'⟫_ℂ - ⟪f, g⟫_ℂ = ⟪SM M f, y⟫_ℂ - ⟪f, g⟫_ℂ := by
  rw [inner_SM_sub M' h hy', inner_SM_sub M h hy, inner_PM_stable hf hM hMM']

end GppScattProduct
