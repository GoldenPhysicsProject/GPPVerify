/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1SieveTail

/-!
# Theta-kernel Euler sieve, layer 7: the remainder `K_N − |g₁⟩⟨g₁|`

`R_N = Q_N − E₁` is the coordinate restriction to `{n ≠ 1 : gcd(P_N, n) = 1}`, a self-adjoint
idempotent on `ℓ²`.  The sieved kernel splits as
`K_N = |g₁⟩⟨g₁| + (R_N T)† (R_N T)`, and for `primorial B ≤ N`, `B ≤ N` every index in the range
of `R_N` exceeds `primorial B` and is coprime to it, so
`‖K_N − |g₁⟩⟨g₁|‖ = ‖R_N T‖² ≤ (φ(b)/b) · C`, `b = primorial B`.
-/

noncomputable section

namespace GppPhiG1SieveNorm

open GppPhiG1Gram GppPhiG1Operator GppPhiG1SieveAlgebra GppPhiG1SieveKernel GppPhiG1SieveTail
  GppPhiG1Schur GppPhiG1SieveOrder

/-- The unit vector `e₁ ∈ ℓ²`. -/
def e1 : L2seq := lp.single 2 (1 : ℕ+) (1 : ℂ)

/-- The coordinate projection onto `e₁`. -/
def E1 : L2seq →L[ℂ] L2seq := (innerSL ℂ e1).smulRight e1

theorem E1_apply (a : L2seq) (n : ℕ+) : E1 a n = if n = 1 then a 1 else 0 := by
  have h : E1 a = inner ℂ e1 a • e1 := rfl
  rw [h, lp.coeFn_smul, Pi.smul_apply]
  have hi : inner ℂ e1 a = a 1 := by
    unfold e1
    rw [lp.inner_single_left]
    simp
  rw [hi]
  unfold e1
  rw [lp.single_apply]
  by_cases hn : n = 1
  · subst hn; simp
  · simp [hn]

/-- The remainder restriction `R_N = Q_N − E₁`. -/
def Rsel (N : ℕ) : L2seq →L[ℂ] L2seq := Qsieve N - E1

theorem Rsel_apply (N : ℕ) (a : L2seq) (n : ℕ+) :
    Rsel N a n = if Nat.Coprime (primorial N) (n : ℕ) ∧ n ≠ 1 then a n else 0 := by
  have h : Rsel N a = Qsieve N a - E1 a := rfl
  rw [h, lp.coeFn_sub, Pi.sub_apply, Qsieve_apply, E1_apply]
  by_cases hn : n = 1
  · subst hn; simp
  · by_cases hc : Nat.Coprime (primorial N) (n : ℕ) <;> simp [hn, hc]

theorem Rsel_idem (N : ℕ) : (Rsel N).comp (Rsel N) = Rsel N := by
  ext a n
  simp only [ContinuousLinearMap.comp_apply]
  rw [Rsel_apply, Rsel_apply]
  by_cases h : Nat.Coprime (primorial N) (n : ℕ) ∧ n ≠ 1 <;> simp [h]

theorem Rsel_selfAdjoint (N : ℕ) : ContinuousLinearMap.adjoint (Rsel N) = Rsel N := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro a b
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (Rsel N a) b
  have h2 := lp.hasSum_inner (𝕜 := ℂ) a (Rsel N b)
  refine h1.unique ?_
  convert h2 using 1
  funext n
  rw [Rsel_apply, Rsel_apply]
  split_ifs <;> simp_all

/-- The vacuum rank-one operator `|g₁⟩⟨g₁| = Φ E₁ Φ†`. -/
def vac : H →L[ℂ] H := Phi.comp (E1.comp T)

/-- `|g₁⟩⟨g₁| x = ⟪g₁, x⟫ g₁`. -/
theorem vac_apply (x : H) : vac x = inner ℂ (gL 1) x • gL 1 := by
  have h : E1 (T x) = inner ℂ e1 (T x) • e1 := rfl
  show Phi (E1 (T x)) = _
  rw [h, map_smul]
  have hi : inner ℂ e1 (T x) = inner ℂ (gL 1) x := by
    unfold e1
    rw [lp.inner_single_left]
    simp [T_apply]
  rw [hi]
  unfold e1
  rw [Phi_single]

/-- **Splitting.** `K_N − |g₁⟩⟨g₁| = Φ R_N Φ†`. -/
theorem Ksieve_sub_vac (N : ℕ) :
    Ksieve N - vac = Phi.comp ((Rsel N).comp T) := by
  rw [Ksieve_eq]
  ext x
  simp [vac, Rsel]

/-- `K_N − |g₁⟩⟨g₁| = (R_N T)† (R_N T)`. -/
theorem Ksieve_sub_vac_eq (N : ℕ) :
    Ksieve N - vac =
      (ContinuousLinearMap.adjoint ((Rsel N).comp T)).comp ((Rsel N).comp T) := by
  have hadj : ContinuousLinearMap.adjoint ((Rsel N).comp T) = Phi.comp (Rsel N) := by
    rw [ContinuousLinearMap.adjoint_comp, Rsel_selfAdjoint]
    rfl
  rw [Ksieve_sub_vac, hadj]
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  have h := congrArg (fun A => A (T x)) (Rsel_idem N)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h]

/-- Indices surviving `R_N` lie in the tail of `primorial B`. -/
theorem tail_of_mask {B N : ℕ} (hBN : B ≤ N) (hbN : primorial B ≤ N) (n : ℕ+)
    (hc : Nat.Coprime (primorial N) (n : ℕ)) (h1 : n ≠ 1) : Tail (primorial B) n := by
  have hn1 : (n : ℕ) ≠ 1 := fun h => h1 (PNat.coe_eq_one_iff.mp h)
  have hp : (n : ℕ).minFac.Prime := Nat.minFac_prime hn1
  have hgt : N < (n : ℕ).minFac := by
    by_contra hle
    rw [not_lt] at hle
    have hd : (n : ℕ).minFac ∣ primorial N := (Nat.Prime.dvd_primorial_iff hp).mpr hle
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc hd (Nat.minFac_dvd _))
  refine ⟨lt_of_le_of_lt hbN (lt_of_lt_of_le hgt (Nat.minFac_le n.pos)), ?_⟩
  exact Nat.Coprime.coprime_dvd_left (primorial_dvd_primorial hBN) hc

/-- **The remainder bound.** For `B ≤ N` and `primorial B ≤ N`,
`‖R_N T x‖² ≤ (φ(b)/b) C ‖x‖²` with `b = primorial B`. -/
theorem norm_RT_sq_le {B N : ℕ} (hBN : B ≤ N) (hbN : primorial B ≤ N) (x : H) :
    ‖Rsel N (T x)‖ ^ 2 ≤
      (((Nat.totient (primorial B) : ℝ) / (primorial B : ℕ)) * schurC) * ‖x‖ ^ 2 := by
  have hb : 0 < primorial B := primorial_pos B
  set y : L2seq := Rsel N (T x) with hy
  have hsum : Summable (fun n : ℕ+ => ‖y n‖ ^ 2) := by
    have := lp.hasSum_norm (p := 2) (by norm_num) y
    simpa using this.summable
  have hnorm : ‖y‖ ^ 2 = ∑' n : ℕ+, ‖y n‖ ^ 2 := by
    have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
    simpa using this
  rw [hnorm]
  refine hsum.tsum_le_of_sum_le fun s => ?_
  classical
  have hs : ∑ n ∈ s, ‖y n‖ ^ 2 =
      ∑ n ∈ s.filter (fun n : ℕ+ => Nat.Coprime (primorial N) (n : ℕ) ∧ n ≠ 1), ‖inner ℂ (gL n) x‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hy, Rsel_apply]
    split_ifs <;> simp_all [T_apply]
  rw [hs]
  exact bessel_tail hb _ (fun n hn => by
    obtain ⟨_, hn2⟩ := Finset.mem_filter.mp hn
    exact tail_of_mask hBN hbN n hn2.1 hn2.2) x

/-- **Norm bound on the remainder.** For `B ≤ N` and `primorial B ≤ N`,
`‖K_N − |g₁⟩⟨g₁|‖ ≤ (φ(b)/b) · C`, `b = primorial B`, with the exact Schur constant `C`. -/
theorem norm_Ksieve_sub_vac_le {B N : ℕ} (hBN : B ≤ N) (hbN : primorial B ≤ N) :
    ‖Ksieve N - vac‖ ≤ ((Nat.totient (primorial B) : ℝ) / (primorial B : ℕ)) * schurC := by
  set κC : ℝ := ((Nat.totient (primorial B) : ℝ) / (primorial B : ℕ)) * schurC with hκC
  have hκ0 : 0 ≤ κC := mul_nonneg (by positivity) schurC_nonneg
  rw [Ksieve_sub_vac_eq, ContinuousLinearMap.norm_adjoint_comp_self]
  have hle : ‖(Rsel N).comp T‖ ≤ Real.sqrt κC := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    show ‖Rsel N (T x)‖ ≤ _
    have h := norm_RT_sq_le hBN hbN x
    calc ‖Rsel N (T x)‖ = Real.sqrt (‖Rsel N (T x)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (κC * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h
      _ = Real.sqrt κC * ‖x‖ := by rw [Real.sqrt_mul hκ0, Real.sqrt_sq (norm_nonneg _)]
  calc ‖(Rsel N).comp T‖ * ‖(Rsel N).comp T‖ ≤ Real.sqrt κC * Real.sqrt κC :=
        mul_self_le_mul_self (norm_nonneg _) hle
    _ = κC := Real.mul_self_sqrt hκ0

end GppPhiG1SieveNorm
