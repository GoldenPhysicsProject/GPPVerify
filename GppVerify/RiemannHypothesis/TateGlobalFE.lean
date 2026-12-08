/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.TateGlobalZeta
import GppVerify.RiemannHypothesis.AdelicFiniteDuality
import Mathlib.NumberTheory.LSeries.AbstractFuncEq

/-!
# Continuation and functional equation of the Tate zeta integral of `φ ⊗ 1_{∏ℤ_v}`

For `φ : 𝓢(ℝ, ℂ)`, the theta function `θ_φ(x) = Σ_{n ∈ ℤ} φ(n x)` satisfies `θ_φ(1/x) = x θ_{𝓕φ}(x)`
(the adelic Poisson summation `adelicPoissonScaled` at the idele `(1/x, 1)`, with `1_{∏ℤ_v}` self-dual)
and `θ_φ(x) − φ(0) = O(x^{-R})` at `∞`. These are the hypotheses of Mathlib's `WeakFEPair`
(`Mathlib/NumberTheory/LSeries/AbstractFuncEq.lean`), which delivers the meromorphic continuation, the
functional equation and the explicit poles.

* `theta`, `theta_summable`, `theta_sub_eq`: `θ_φ`, and `θ_φ(x) − φ(0)` as the sum over `n ≠ 0`.
* `coset_sum_bound`: for `ρ ∈ ℚ`, `N ≥ 1`, `R ≥ 2`, `Σ_{m, ρ+Nm ≠ 0} φ(x(ρ + N m)) = O(x^{-R})` uniformly
  in `x > 0` (via the numerators `coordNum ρ N m` and `Real.summable_abs_int_rpow`).
* `theta_sub_bound`, `theta_sub_isBigO`: the decay of `θ_φ(x) − φ(0)` at `∞`.
* `theta_continuousOn`: `θ_φ` is continuous on `(0, ∞)`.
* **`theta_feq`**: `θ_φ(1/x) = x θ_{𝓕φ}(x)` for `x > 0`.
* `thetaPair φ : WeakFEPair ℂ`, and `tateLambda φ := (thetaPair φ).Λ`.
* **`tateZeta_eq_tateLambda`**: for `Re s > 1`, `tateZeta (φ ⊗ 1_{∏ℤ_v}) s = tateLambda φ s`; and
  `tateZeta_dual_eq_tateLambdaDual` for `𝓕φ`.
* **`tateLambda_functional_equation`**: `Λ_φ(1 − s) = Λ_{𝓕φ}(s)`.
* **`tateLambda_eq`**: `Λ_φ(s) = Λ₀(s) − φ(0)/s − 𝓕φ(0)/(1 − s)` with `Λ₀` entire
  (`differentiable_tateLambda₀`); `differentiableAt_tateLambda` off `{0, 1}`;
  `tateLambda_residue_one` (`𝓕φ(0)`) and `tateLambda_residue_zero` (`−φ(0)`).

The same pair covers every Schwartz `φ`; for even `φ` and the Gaussian this is the classical
completed zeta function. No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Asymptotics Topology Complex GppIdeleQ GlobalTate.Poisson GlobalTate.Meyer
open scoped SchwartzMap FourierTransform

namespace GlobalTate.Theta

/-- Schwartz decay in the form `‖φ y‖ ≤ C |y|^{-R}`. -/
theorem schwartz_decay_rpow (φ : 𝓢(ℝ, ℂ)) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, y ≠ 0 → ‖φ y‖ ≤ C * |y| ^ (-(R : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := φ.decay R 0
  refine ⟨C, hC0.le, fun y hy => ?_⟩
  have h := hC y
  have hy' : 0 < |y| := abs_pos.2 hy
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  rw [Real.rpow_neg hy'.le, Real.rpow_natCast]
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hy' R)]
  linarith [mul_comm (|y| ^ R) ‖φ y‖]


/-- The integer numerator of the `m`-th point `ρ + N m` of the coset, over the denominator of `ρ`. -/
def coordNum (ρ : ℚ) (N : ℕ) (m : ℤ) : ℤ := ρ.num + (ρ.den * N : ℕ) * m

theorem coordNum_injective {ρ : ℚ} {N : ℕ} (hN : N ≠ 0) : Function.Injective (coordNum ρ N) := by
  intro a b h
  have hpos : (0 : ℤ) < ((ρ.den * N : ℕ) : ℤ) := by
    have : 0 < ρ.den * N := Nat.mul_pos ρ.den_pos (Nat.pos_of_ne_zero hN)
    exact_mod_cast this
  unfold coordNum at h
  have : ((ρ.den * N : ℕ) : ℤ) * a = ((ρ.den * N : ℕ) : ℤ) * b := by linarith
  exact mul_left_cancel₀ hpos.ne' this

theorem coset_point_eq (ρ : ℚ) (N : ℕ) (m : ℤ) :
    ((ρ : ℝ) + N * m) = (coordNum ρ N m : ℝ) / ρ.den := by
  have hd : (ρ.den : ℝ) ≠ 0 := by exact_mod_cast ρ.den_nz
  have hρ : (ρ : ℝ) = ρ.num / ρ.den := by exact_mod_cast (Rat.num_div_den ρ).symm
  unfold coordNum
  push_cast
  rw [hρ]
  field_simp

/-- **Decay of a coset sum away from the zero point.** For `φ` Schwartz, `ρ ∈ ℚ`, `N ≥ 1` and `R ≥ 2`,
`Σ_{m : ℤ, ρ + N m ≠ 0} φ(x(ρ + N m)) = O(x^{-R})` uniformly in `x > 0`. -/
theorem coset_sum_bound (φ : 𝓢(ℝ, ℂ)) (ρ : ℚ) {N : ℕ} (hN : N ≠ 0) {R : ℕ} (hR : 2 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 < x →
      Summable (fun m : ℤ => (if coordNum ρ N m = 0 then 0 else φ (x * ((ρ : ℝ) + N * m)))) ∧
      ‖∑' m : ℤ, (if coordNum ρ N m = 0 then 0 else φ (x * ((ρ : ℝ) + N * m)))‖ ≤ A * x ^ (-(R : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := schwartz_decay_rpow φ R
  have hsum : Summable (fun m : ℤ => |((coordNum ρ N m : ℤ) : ℝ)| ^ (-(R : ℝ))) :=
    (Real.summable_abs_int_rpow (by exact_mod_cast (by omega : 1 < R))).comp_injective
      (coordNum_injective hN)
  set T : ℝ := ∑' m : ℤ, |((coordNum ρ N m : ℤ) : ℝ)| ^ (-(R : ℝ)) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun m => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨C * (ρ.den : ℝ) ^ (R : ℝ) * T, by positivity, fun x hx => ?_⟩
  have hb : ∀ m : ℤ, ‖(if coordNum ρ N m = 0 then 0 else φ (x * ((ρ : ℝ) + N * m)))‖ ≤
      (C * (ρ.den : ℝ) ^ (R : ℝ) * x ^ (-(R : ℝ))) * |((coordNum ρ N m : ℤ) : ℝ)| ^ (-(R : ℝ)) := by
    intro m
    by_cases h0 : coordNum ρ N m = 0
    · simp [h0]
      positivity
    · rw [if_neg h0]
      have hpt : x * ((ρ : ℝ) + N * m) ≠ 0 := by
        rw [coset_point_eq]
        have : ((coordNum ρ N m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h0
        have hd : (ρ.den : ℝ) ≠ 0 := by exact_mod_cast ρ.den_nz
        exact mul_ne_zero hx.ne' (div_ne_zero this hd)
      have h1 : 0 < |((coordNum ρ N m : ℤ) : ℝ)| := abs_pos.2 (by exact_mod_cast h0)
      have h2 : 0 < (ρ.den : ℝ) := by exact_mod_cast ρ.den_pos
      have key : |x * ((ρ : ℝ) + N * m)| ^ (-(R : ℝ)) =
          (ρ.den : ℝ) ^ (R : ℝ) * x ^ (-(R : ℝ)) * |((coordNum ρ N m : ℤ) : ℝ)| ^ (-(R : ℝ)) := by
        rw [coset_point_eq, abs_mul, abs_div, abs_of_pos hx, Nat.abs_cast,
          Real.mul_rpow hx.le (by positivity), Real.div_rpow (abs_nonneg _) h2.le]
        simp only [Real.rpow_neg hx.le, Real.rpow_neg h1.le, Real.rpow_neg h2.le]
        field_simp
      calc ‖φ (x * ((ρ : ℝ) + N * m))‖ ≤ C * |x * ((ρ : ℝ) + N * m)| ^ (-(R : ℝ)) := hC _ hpt
        _ = (C * (ρ.den : ℝ) ^ (R : ℝ) * x ^ (-(R : ℝ))) * |((coordNum ρ N m : ℤ) : ℝ)| ^ (-(R : ℝ)) := by
          rw [key]; ring
  have hg : Summable (fun m : ℤ => (C * (ρ.den : ℝ) ^ (R : ℝ) * x ^ (-(R : ℝ))) *
      |((coordNum ρ N m : ℤ) : ℝ)| ^ (-(R : ℝ))) := hsum.mul_left _
  refine ⟨Summable.of_norm_bounded hg hb, ?_⟩
  have := tsum_of_norm_bounded hg.hasSum hb
  refine this.trans (le_of_eq ?_)
  rw [tsum_mul_left]
  ring


/-- The theta function of a Schwartz function: `θ_φ(x) = Σ_{n ∈ ℤ} φ(n x)`. -/
noncomputable def theta (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ := ∑' n : ℤ, φ (x * n)

theorem theta_summable (φ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : x ≠ 0) : Summable (fun n : ℤ => φ (x * n)) := by
  have := summable_schwartz_int (SchwartzMap.affineComp φ x hx 0)
  simpa [SchwartzMap.affineComp_apply] using this

/-- `θ_φ(x) − φ(0)` is the sum over the nonzero integers. -/
theorem theta_sub_eq (φ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : x ≠ 0) :
    theta φ x - φ 0 = ∑' n : ℤ, (if coordNum 0 1 n = 0 then 0 else φ (x * ((((0 : ℚ)) : ℝ) + ((1 : ℕ) : ℝ) * n))) := by
  have h : ∀ n : ℤ, coordNum 0 1 n = n := by intro n; simp [coordNum]
  simp_rw [h]
  simp only [Rat.cast_zero, Nat.cast_one, one_mul, zero_add]
  unfold theta
  rw [(theta_summable φ hx).tsum_eq_add_tsum_ite 0]
  simp

/-- **Decay of `θ_φ(x) − φ(0)`**: `O(x^{-R})` uniformly for `x > 0`, any `R ≥ 2`. -/
theorem theta_sub_bound (φ : 𝓢(ℝ, ℂ)) {R : ℕ} (hR : 2 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 < x → ‖theta φ x - φ 0‖ ≤ A * x ^ (-(R : ℝ)) := by
  obtain ⟨A, hA0, hA⟩ := coset_sum_bound φ 0 (N := 1) one_ne_zero hR
  refine ⟨A, hA0, fun x hx => ?_⟩
  rw [theta_sub_eq φ hx.ne']
  exact (hA x hx).2


/-- The sum over the nonzero integers, `S_φ(x) = Σ_{n ≠ 0} φ(n x)`. -/
noncomputable def thetaTail (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  ∑' n : ℤ, (if n = 0 then 0 else φ (x * n))

theorem theta_eq_add_tail (φ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : x ≠ 0) : theta φ x = φ 0 + thetaTail φ x := by
  unfold theta thetaTail
  rw [(theta_summable φ hx).tsum_eq_add_tsum_ite 0]
  simp

theorem thetaTail_continuousOn (φ : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (thetaTail φ) (Ici a) := by
  obtain ⟨C, hC0, hC⟩ := schwartz_decay_rpow φ 2
  have hs : Summable (fun m : ℤ => C * a ^ (-(2 : ℝ)) * |(m : ℝ)| ^ (-(2 : ℝ))) :=
    (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)).mul_left _
  refine continuousOn_tsum (fun m => ?_) hs (fun m x hx => ?_)
  · by_cases hm : m = 0
    · simp [hm]; exact continuousOn_const
    · simp only [hm, if_false]
      exact (φ.continuous.comp (continuous_id.mul continuous_const)).continuousOn
  · have hx' : 0 < x := lt_of_lt_of_le ha hx
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, if_false]
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      have hpt : x * (m : ℝ) ≠ 0 := mul_ne_zero hx'.ne' hm'
      refine (hC _ hpt).trans ?_
      rw [abs_mul, abs_of_pos hx', Real.mul_rpow hx'.le (abs_nonneg _)]
      have hxa : x ^ (-(2 : ℝ)) ≤ a ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ha hx (by norm_num)
      have h0 : 0 ≤ |(m : ℝ)| ^ (-(2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
      calc C * (x ^ (-(2 : ℝ)) * |(m : ℝ)| ^ (-(2 : ℝ))) ≤ C * (a ^ (-(2 : ℝ)) * |(m : ℝ)| ^ (-(2 : ℝ))) := by
            gcongr
        _ = C * a ^ (-(2 : ℝ)) * |(m : ℝ)| ^ (-(2 : ℝ)) := by ring

theorem theta_continuousOn (φ : 𝓢(ℝ, ℂ)) : ContinuousOn (theta φ) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun x0 hx0 => ?_
  have hx0' : 0 < x0 := hx0
  have hc : ContinuousAt (thetaTail φ) x0 :=
    (thetaTail_continuousOn φ (half_pos hx0')).continuousAt (Ici_mem_nhds (half_lt_self hx0'))
  have heq : theta φ =ᶠ[𝓝 x0] fun x => φ 0 + thetaTail φ x := by
    filter_upwards [Ioi_mem_nhds hx0'] with x hx
    exact theta_eq_add_tail φ (ne_of_gt hx)
  exact (continuousAt_const.add hc).congr heq.symm


/-- The orbit sum of `φ ⊗ 1_{∏ℤ_v}` at the idele `(x, 1)` is `θ_φ(x)`. -/
theorem tsum_pureTensor_realIdele (φ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : x ≠ 0) :
    ∑' q : ℚ, pureTensor φ intIndicator (ideleToAdele (realIdele x hx) * GlobalTate.Poisson.principal q) = theta φ x := by
  have h := meyerAvg_pureTensor φ hx
  unfold meyerAvgIdele at h
  have h0 : pureTensor φ intIndicator 0 = φ 0 := by simp [pureTensor, intIndicator_zero]
  rw [h0] at h
  unfold theta
  have := sub_left_inj.1 (h.trans (by ring : _ = _ - φ 0))
  exact this

/-- `ideleNorm (x, 1) = |x|`. -/
theorem ideleNorm_realIdele (x : ℝ) (hx : x ≠ 0) : ideleNorm (realIdele x hx) = |x| := by
  simp [ideleNorm, realIdele, finNorm_one]

/-- **The functional equation of the theta function**: `θ_φ(1/x) = x · θ_{𝓕φ}(x)` for `x > 0`.
It is `adelicPoissonScaled` for `φ ⊗ 1_{∏ℤ_v}` at the idele `(1/x, 1)`, using that `1_{∏ℤ_v}` is its own
finite Fourier transform. -/
theorem theta_feq (φ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 0 < x) :
    theta φ (1 / x) = (x : ℂ) * theta (𝓕 φ : 𝓢(ℝ, ℂ)) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hx1 : 1 / x ≠ 0 := one_div_ne_zero hx0
  have hf : pureTensor φ intIndicator ∈ AdelicSchwartz := pureTensor_mem isSchwartzBruhat_intIndicator
  have hP := adelicPoissonScaled _ hf (realIdele (1 / x) hx1)
  rw [tsum_pureTensor_realIdele φ hx1, ideleNorm_realIdele, abs_of_pos (one_div_pos.2 hx)] at hP
  have hinv : (realIdele (1 / x) hx1)⁻¹ = realIdele x hx0 := by
    ext <;> simp [realIdele]
  rw [hinv] at hP
  have hF : ∀ q : ℚ, adelicFourier (pureTensor φ intIndicator) (ideleToAdele (realIdele x hx0) * GlobalTate.Poisson.principal q) =
      pureTensor (𝓕 φ : 𝓢(ℝ, ℂ)) intIndicator (ideleToAdele (realIdele x hx0) * GlobalTate.Poisson.principal q) := by
    intro q
    have : ideleToAdele (realIdele x hx0) * GlobalTate.Poisson.principal q = ((x * (q : ℝ), algebraMap ℚ Af q) : AQ) := by
      rw [ideleToAdele_realIdele]
      ext <;> simp [principal_fst, principal_snd]
    rw [this, adelicFourier_pureTensor, finFourierIntegralSelfDual]
    rfl
  simp_rw [hF] at hP
  rw [tsum_pureTensor_realIdele (𝓕 φ : 𝓢(ℝ, ℂ)) hx0] at hP
  rw [hP]
  field_simp


/-- `θ_φ(x) − φ(0) = O(x^r)` at `∞` for every real `r`. -/
theorem theta_sub_isBigO (φ : 𝓢(ℝ, ℂ)) (r : ℝ) :
    (fun x : ℝ => theta φ x - φ 0) =O[atTop] (fun x : ℝ => x ^ r) := by
  set R : ℕ := max 2 ⌈-r⌉₊ with hR
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRr : -(R : ℝ) ≤ r := by
    have : -r ≤ (⌈-r⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈-r⌉₊ : ℝ) ≤ R := by exact_mod_cast le_max_right 2 ⌈-r⌉₊
    linarith
  obtain ⟨A, hA0, hA⟩ := theta_sub_bound φ hR2
  refine IsBigO.of_bound A ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  refine (hA x hx0).trans ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le r)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hRr) hA0

/-- **The weak FE-pair of a Schwartz function**: `f = θ_φ`, `g = θ_{𝓕φ}`, `k = 1`, `ε = 1`,
`f₀ = φ(0)`, `g₀ = 𝓕φ(0)`. -/
noncomputable def thetaPair (φ : 𝓢(ℝ, ℂ)) : WeakFEPair ℂ where
  f := theta φ
  g := theta (𝓕 φ : 𝓢(ℝ, ℂ))
  k := 1
  ε := 1
  f₀ := φ 0
  g₀ := (𝓕 φ : 𝓢(ℝ, ℂ)) 0
  hf_int := (theta_continuousOn φ).locallyIntegrableOn measurableSet_Ioi
  hg_int := (theta_continuousOn (𝓕 φ : 𝓢(ℝ, ℂ))).locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := one_ne_zero
  h_feq := fun x hx => by
    have := theta_feq φ hx
    simpa [Real.rpow_one] using this
  hf_top := theta_sub_isBigO φ
  hg_top := theta_sub_isBigO (𝓕 φ : 𝓢(ℝ, ℂ))


/-- The averaging map of `φ ⊗ 1_{∏ℤ_v}` is `θ_φ − φ(0)` on `(0, ∞)`. -/
theorem meyerReal_pureTensor (φ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 0 < x) :
    GlobalTate.Zeta.meyerReal (pureTensor φ intIndicator) x = theta φ x - φ 0 := by
  rw [GlobalTate.Zeta.meyerReal_eq _ hx.ne', meyerAvg_pureTensor]
  rfl

/-- The Mellin transform of `θ_φ − φ(0)` is the Tate zeta integral of `φ ⊗ 1_{∏ℤ_v}`. -/
theorem tateZeta_eq_mellin_theta (φ : 𝓢(ℝ, ℂ)) (s : ℂ) :
    GlobalTate.Zeta.tateZeta (pureTensor φ intIndicator) s = mellin (fun x => theta φ x - φ 0) s := by
  unfold GlobalTate.Zeta.tateZeta mellin
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [meyerReal_pureTensor φ hx]

/-- The continued Tate zeta function of `φ ⊗ 1_{∏ℤ_v}` (`Λ` of `thetaPair φ`). -/
noncomputable def tateLambda (φ : 𝓢(ℝ, ℂ)) : ℂ → ℂ := (thetaPair φ).Λ

/-- The continued Tate zeta function of `𝓕φ ⊗ 1_{∏ℤ_v}` (`Λ` of the symmetric pair). -/
noncomputable def tateLambdaDual (φ : 𝓢(ℝ, ℂ)) : ℂ → ℂ := (thetaPair φ).symm.Λ

/-- **Continuation:** for `Re s > 1`, the continued function is the Tate zeta integral. -/
theorem tateZeta_eq_tateLambda (φ : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 1 < s.re) :
    GlobalTate.Zeta.tateZeta (pureTensor φ intIndicator) s = tateLambda φ s := by
  have h := (thetaPair φ).hasMellin (s := s) (by simpa [thetaPair] using hs)
  rw [tateZeta_eq_mellin_theta]
  exact h.2

theorem tateZeta_dual_eq_tateLambdaDual (φ : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 1 < s.re) :
    GlobalTate.Zeta.tateZeta (pureTensor (𝓕 φ : 𝓢(ℝ, ℂ)) intIndicator) s = tateLambdaDual φ s := by
  have h := (thetaPair φ).symm.hasMellin (s := s) (by simpa [thetaPair] using hs)
  rw [tateZeta_eq_mellin_theta]
  exact h.2

/-- **Functional equation:** `Λ_φ(1 − s) = Λ_{𝓕φ}(s)`. -/
theorem tateLambda_functional_equation (φ : 𝓢(ℝ, ℂ)) (s : ℂ) :
    tateLambda φ (1 - s) = tateLambdaDual φ s := by
  have h := (thetaPair φ).functional_equation s
  simpa [tateLambda, tateLambdaDual, thetaPair] using h

/-- **The pole terms are explicit:** `Λ_φ(s) = Λ₀(s) − φ(0)/s − 𝓕φ(0)/(1 − s)` with `Λ₀` entire. -/
theorem tateLambda_eq (φ : 𝓢(ℝ, ℂ)) (s : ℂ) :
    tateLambda φ s = (thetaPair φ).Λ₀ s - φ 0 / s - (𝓕 φ : 𝓢(ℝ, ℂ)) 0 / (1 - s) := by
  simp [tateLambda, WeakFEPair.Λ, thetaPair, div_eq_inv_mul]

theorem differentiable_tateLambda₀ (φ : 𝓢(ℝ, ℂ)) : Differentiable ℂ (thetaPair φ).Λ₀ :=
  (thetaPair φ).differentiable_Λ₀

theorem differentiableAt_tateLambda (φ : 𝓢(ℝ, ℂ)) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (tateLambda φ) s :=
  (thetaPair φ).differentiableAt_Λ (Or.inl h0) (Or.inl (by simpa [thetaPair] using h1))


/-- The residue at `s = 1` is `𝓕φ(0) = ∫ φ`. -/
theorem tateLambda_residue_one (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun s : ℂ => (s - 1) * tateLambda φ s) (𝓝[≠] 1) (𝓝 ((𝓕 φ : 𝓢(ℝ, ℂ)) 0)) := by
  have h := (thetaPair φ).Λ_residue_k
  simpa [thetaPair, tateLambda] using h

/-- The residue at `s = 0` is `−φ(0)`. -/
theorem tateLambda_residue_zero (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun s : ℂ => s * tateLambda φ s) (𝓝[≠] 0) (𝓝 (-φ 0)) := by
  have h := (thetaPair φ).Λ_residue_zero
  simpa [thetaPair, tateLambda] using h

end GlobalTate.Theta

#print axioms GlobalTate.Theta.coset_sum_bound
#print axioms GlobalTate.Theta.theta_sub_bound
#print axioms GlobalTate.Theta.theta_sub_isBigO
#print axioms GlobalTate.Theta.theta_continuousOn
#print axioms GlobalTate.Theta.theta_feq
#print axioms GlobalTate.Theta.thetaPair
#print axioms GlobalTate.Theta.tateZeta_eq_tateLambda
#print axioms GlobalTate.Theta.tateZeta_dual_eq_tateLambdaDual
#print axioms GlobalTate.Theta.tateLambda_functional_equation
#print axioms GlobalTate.Theta.tateLambda_eq
#print axioms GlobalTate.Theta.differentiableAt_tateLambda
#print axioms GlobalTate.Theta.tateLambda_residue_one
#print axioms GlobalTate.Theta.tateLambda_residue_zero
