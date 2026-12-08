/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.TateGlobalFE
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The Gaussian Tate zeta integral is the completed Riemann zeta function

The Gaussian `x ↦ e^{-π x²}` is built as an element `gaussianSchwartz : 𝓢(ℝ, ℂ)` (iterated derivatives
are polynomials times the Gaussian, which decay faster than any power).  Its Mellin transform is
`mellin_gauss : ∫_0^∞ x^{s-1} e^{-π x²} dx = ½ π^{-s/2} Γ(s/2)` (`Re s > 0`).

* **`tateZeta_gaussian`**: for `Re s > 1`, the Tate zeta integral of `gaussian ⊗ 1_{∏ℤ_v}` equals
  Mathlib's `completedRiemannZeta s`.
* **`tateLambda_gaussian`**: the continued function `tateLambda gaussianSchwartz` equals
  `completedRiemannZeta` on `ℂ ∖ {0, 1}` (identity theorem on the connected open set).

Hence the functional equation and the poles of `TateGlobalFE` specialise to the classical ones.
-/

open Complex Polynomial Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace GlobalTate.Gaussian


/-- The Gaussian `x ↦ e^{-π x²}` as a complex-valued function on `ℝ`. -/
noncomputable def gauss (x : ℝ) : ℂ := ((Real.exp (-(Real.pi * x ^ 2)) : ℝ) : ℂ)

theorem hasDerivAt_gauss (x : ℝ) :
    HasDerivAt gauss (((-(2 * Real.pi * x)) * Real.exp (-(Real.pi * x ^ 2)) : ℝ) : ℂ) x := by
  have h0 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h1 := (h0.const_mul Real.pi).neg
  have h3 := h1.exp.ofReal_comp
  have hf : gauss = fun y : ℝ => ((Real.exp ((-(fun y : ℝ => Real.pi * y ^ 2)) y) : ℝ) : ℂ) := by
    funext y; simp [gauss]
  rw [hf]
  convert h3 using 1
  simp only [Pi.neg_apply]
  push_cast; ring


/-- Iterated derivatives of the Gaussian are polynomials times the Gaussian. -/
theorem iteratedDeriv_gauss (n : ℕ) :
    ∃ P : Polynomial ℂ, ∀ x : ℝ, iteratedDeriv n gauss x = P.eval (x : ℂ) * gauss x := by
  induction n with
  | zero => exact ⟨1, fun x => by simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨Polynomial.derivative P - (2 * (Real.pi : ℂ)) • (Polynomial.X * P), fun x => ?_⟩
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n gauss = fun x : ℝ => P.eval (x : ℂ) * gauss x := funext hP
    rw [hfun]
    have h1 : HasDerivAt (fun y : ℝ => P.eval (y : ℂ)) ((Polynomial.derivative P).eval (x : ℂ)) x :=
      (Polynomial.hasDerivAt P (x : ℂ)).comp_ofReal
    have h2 : HasDerivAt (fun y : ℝ => P.eval (y : ℂ) * gauss y)
        ((Polynomial.derivative P).eval (x : ℂ) * gauss x +
          P.eval (x : ℂ) * ((-(2 * Real.pi * x) * Real.exp (-(Real.pi * x ^ 2)) : ℝ) : ℂ)) x :=
      h1.mul (hasDerivAt_gauss x)
    rw [h2.deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_X,
      smul_eq_mul]
    push_cast
    have hg : Complex.exp (-((Real.pi : ℂ) * (x : ℂ) ^ 2)) = gauss x := by
      unfold gauss; push_cast; rfl
    rw [hg]
    ring


/-- `|x|^m e^{-π x²}` is bounded. -/
theorem pow_mul_exp_neg_sq_bdd (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |x| ^ m * Real.exp (-(Real.pi * x ^ 2)) ≤ M := by
  refine ⟨1 + (m.factorial : ℝ) / Real.pi ^ m, by positivity, fun x => ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hE : Real.exp (-(Real.pi * x ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
  have hE0 : 0 < Real.exp (-(Real.pi * x ^ 2)) := Real.exp_pos _
  have h1 : |x| ^ m ≤ 1 + (x ^ 2) ^ m := by
    rcases le_total |x| 1 with h | h
    · have : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) h
      have : 0 ≤ (x ^ 2) ^ m := by positivity
      linarith
    · have : |x| ^ m ≤ |x| ^ (2 * m) := pow_le_pow_right₀ h (by omega)
      have h2 : |x| ^ (2 * m) = (x ^ 2) ^ m := by
        rw [pow_mul, sq_abs]
      have : 0 ≤ 1 := by norm_num
      linarith
  have h3 : (x ^ 2) ^ m * Real.exp (-(Real.pi * x ^ 2)) ≤ (m.factorial : ℝ) / Real.pi ^ m := by
    have hx2 : 0 ≤ Real.pi * x ^ 2 := by positivity
    have h := Real.pow_div_factorial_le_exp (Real.pi * x ^ 2) hx2 m
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [div_le_iff₀ hf] at h
    have hpm : 0 < Real.pi ^ m := pow_pos hpi m
    rw [le_div_iff₀ hpm]
    have e : Real.exp (-(Real.pi * x ^ 2)) * Real.exp (Real.pi * x ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    calc (x ^ 2) ^ m * Real.exp (-(Real.pi * x ^ 2)) * Real.pi ^ m
        = (Real.pi * x ^ 2) ^ m * Real.exp (-(Real.pi * x ^ 2)) := by rw [mul_pow]; ring
      _ ≤ (Real.exp (Real.pi * x ^ 2) * m.factorial) * Real.exp (-(Real.pi * x ^ 2)) :=
          mul_le_mul_of_nonneg_right h hE0.le
      _ = m.factorial := by nlinarith [e]
  calc |x| ^ m * Real.exp (-(Real.pi * x ^ 2))
      ≤ (1 + (x ^ 2) ^ m) * Real.exp (-(Real.pi * x ^ 2)) := mul_le_mul_of_nonneg_right h1 hE0.le
    _ = Real.exp (-(Real.pi * x ^ 2)) + (x ^ 2) ^ m * Real.exp (-(Real.pi * x ^ 2)) := by ring
    _ ≤ 1 + (m.factorial : ℝ) / Real.pi ^ m := add_le_add hE h3


/-- `|x|^k |P(x)| e^{-π x²}` is bounded for every polynomial `P`. -/
theorem poly_mul_exp_neg_sq_bdd (P : Polynomial ℂ) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |x| ^ k * ‖P.eval (x : ℂ)‖ * Real.exp (-(Real.pi * x ^ 2)) ≤ C := by
  choose M hM0 hM using pow_mul_exp_neg_sq_bdd
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * M (k + i), fun x => ?_⟩
  have hE0 : 0 ≤ Real.exp (-(Real.pi * x ^ 2)) := (Real.exp_pos _).le
  have hnorm : ‖P.eval (x : ℂ)‖ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * |x| ^ i := by
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc |x| ^ k * ‖P.eval (x : ℂ)‖ * Real.exp (-(Real.pi * x ^ 2))
      ≤ |x| ^ k * (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * |x| ^ i) *
          Real.exp (-(Real.pi * x ^ 2)) := by
        gcongr
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * (|x| ^ (k + i) * Real.exp (-(Real.pi * x ^ 2))) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add]; ring
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * M (k + i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM _ x) (norm_nonneg _)


theorem contDiff_gauss : ContDiff ℝ (⊤ : ℕ∞) gauss := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.exp (-(Real.pi * x ^ 2))) :=
    Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_id.pow 2)).neg)
  exact Complex.ofRealCLM.contDiff.comp h

theorem gauss_decay (k n : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n gauss x‖ ≤ C := by
  obtain ⟨P, hP⟩ := iteratedDeriv_gauss n
  obtain ⟨C, hC⟩ := poly_mul_exp_neg_sq_bdd P k
  refine ⟨C, fun x => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hP, norm_mul]
  have hg : ‖gauss x‖ = Real.exp (-(Real.pi * x ^ 2)) := by
    unfold gauss; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hg, Real.norm_eq_abs]
  calc |x| ^ k * (‖P.eval (x : ℂ)‖ * Real.exp (-(Real.pi * x ^ 2)))
      = |x| ^ k * ‖P.eval (x : ℂ)‖ * Real.exp (-(Real.pi * x ^ 2)) := by ring
    _ ≤ C := hC x

/-- The Gaussian `e^{-π x²}` as a Schwartz function. -/
noncomputable def gaussianSchwartz : 𝓢(ℝ, ℂ) where
  toFun := gauss
  smooth' := contDiff_gauss
  decay' := gauss_decay

@[simp] theorem gaussianSchwartz_apply (x : ℝ) : gaussianSchwartz x = gauss x := rfl



theorem mellin_exp_neg_pi (z : ℂ) (hz : 0 < z.re) :
    mellin (fun t : ℝ => ((Real.exp (-(Real.pi * t)) : ℝ) : ℂ)) z =
      (Real.pi : ℂ) ^ (-z) * Complex.Gamma z := by
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := z) (r := Real.pi) hz Real.pi_pos
  unfold mellin
  have e : (1 / (Real.pi : ℂ)) ^ z = (Real.pi : ℂ) ^ (-z) := by
    rw [one_div, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne),
      Complex.cpow_neg]
  rw [← e]
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp only [smul_eq_mul]
  push_cast
  rfl

/-- The Mellin transform of `e^{-π x²}`: `½ π^{-s/2} Γ(s/2)`. -/
theorem mellin_gauss (s : ℂ) (hs : 0 < s.re) :
    mellin (fun x : ℝ => ((Real.exp (-(Real.pi * x ^ 2)) : ℝ) : ℂ)) s =
      (1 / 2 : ℂ) * ((Real.pi : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2)) := by
  have h := mellin_comp_rpow (fun t : ℝ => ((Real.exp (-(Real.pi * t)) : ℝ) : ℂ)) s 2
  have hf : (fun x : ℝ => ((Real.exp (-(Real.pi * x ^ 2)) : ℝ) : ℂ)) =
      fun t : ℝ => (fun t : ℝ => ((Real.exp (-(Real.pi * t)) : ℝ) : ℂ)) (t ^ (2 : ℝ)) := by
    funext x; simp
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [hf, h, h2, mellin_exp_neg_pi (s / 2) (by simpa using hs)]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.real_smul]
  push_cast
  ring


theorem gaussianSchwartz_even (x : ℝ) : gaussianSchwartz (-x) = gaussianSchwartz x := by
  simp [gauss]

/-- For `Re s > 1`: `Z(gaussian ⊗ 1_{∏ℤ_v}, s) = Λ(s)` (the completed Riemann zeta function). -/
theorem tateZeta_gaussian {s : ℂ} (hs : 1 < s.re) :
    GlobalTate.Zeta.tateZeta (GlobalTate.Poisson.pureTensor gaussianSchwartz GlobalTate.Poisson.intIndicator) s =
      completedRiemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  rw [GlobalTate.Zeta.tateZeta_pureTensor_even gaussianSchwartz gaussianSchwartz_even hs]
  have hm : mellin (fun x : ℝ => gaussianSchwartz x) s =
      (1 / 2 : ℂ) * ((Real.pi : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2)) :=
    mellin_gauss s (by linarith)
  rw [hm]
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hz : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hG]
  rw [hz, Gammaℝ, neg_div]
  ring

theorem tateLambda_gaussian {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    GlobalTate.Theta.tateLambda gaussianSchwartz s = completedRiemannZeta s := by
  set U : Set ℂ := ({0, 1} : Set ℂ)ᶜ with hU
  have hUo : IsOpen U := (Set.toFinite _).isClosed.isOpen_compl
  have hUp : IsPreconnected U := by
    have hc : Set.Countable ({0, 1} : Set ℂ) := (Set.toFinite _).countable
    exact (Set.Countable.isConnected_compl_of_one_lt_rank
      (by simp [rank_real_complex]) hc).isPreconnected
  have hmem : ∀ z : ℂ, z ∈ U ↔ z ≠ 0 ∧ z ≠ 1 := by
    intro z; simp [hU, not_or]
  have hf : AnalyticOnNhd ℂ (GlobalTate.Theta.tateLambda gaussianSchwartz) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    obtain ⟨a, b⟩ := (hmem z).1 hz
    exact (GlobalTate.Theta.differentiableAt_tateLambda gaussianSchwartz a b).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ completedRiemannZeta U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    obtain ⟨a, b⟩ := (hmem z).1 hz
    exact (differentiableAt_completedZeta a b).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ U := (hmem 2).2 ⟨two_ne_zero, by norm_num⟩
  have hev : GlobalTate.Theta.tateLambda gaussianSchwartz =ᶠ[𝓝 (2 : ℂ)] completedRiemannZeta := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    rw [← GlobalTate.Theta.tateZeta_eq_tateLambda gaussianSchwartz hz]
    exact tateZeta_gaussian hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hUp h2 hev ((hmem s).2 ⟨h0, h1⟩)

end GlobalTate.Gaussian

#print axioms GlobalTate.Gaussian.gaussianSchwartz
#print axioms GlobalTate.Gaussian.mellin_gauss
#print axioms GlobalTate.Gaussian.tateZeta_gaussian
#print axioms GlobalTate.Gaussian.tateLambda_gaussian
