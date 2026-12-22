/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.SieveRate
import GppVerify.RiemannHypothesis.FourierMult
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The Fourier transform of the vacuum `h = V g₁`

`h(u) = e^{u/2} e^{-π e^{2u}}` is the image of the Gaussian `g₁(x) = e^{-πx²}` under the logarithmic
isometry `V`. Its Fourier transform is the Gamma factor
`𝓕h(ξ) = ½ π^{-(1/4 − iπξ)} Γ(1/4 − iπξ)`,
by the substitution `t = e^{2u}` and `∫₀^∞ t^{a-1} e^{-πt} dt = π^{-a} Γ(a)`.

The nonvanishing `𝓕h(ξ) ≠ 0` and the conjugation law `𝓕h(−ξ) = conj 𝓕h(ξ)` follow from
`Γ ≠ 0` on `Re > 0` and `Γ(conj s) = conj Γ(s)`.
-/

noncomputable section

namespace GppArchVacuum

open MeasureTheory Set FourierTransform Complex GppAlphaHalfShift GppFourierMult GppSieveRate

/-- The exponential-substitution integral, in the form `∫_ℝ e^{2ua} e^{-π e^{2u}} du`. -/
theorem integral_exp_gauss {a : ℂ} (ha : 0 < a.re) :
    ∫ u : ℝ, Complex.exp (2 * u * a) * Complex.exp (-(Real.pi * Real.exp (2 * u) : ℝ)) =
      (1 / 2 : ℂ) * ((1 / (Real.pi : ℂ)) ^ a * Complex.Gamma a) := by
  have hf' : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt (fun u : ℝ => Real.exp (2 * u))
      (2 * Real.exp (2 * u)) univ u := fun u _ => by
    have h := (Real.hasDerivAt_exp (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)
    exact (h.congr_deriv (by simp; ring)).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => Real.exp (2 * u)) univ := fun x _ y _ h => by
    have := Real.exp_injective h
    linarith
  have himg : (fun u : ℝ => Real.exp (2 * u)) '' univ = Ioi 0 := by
    ext t
    simp only [mem_image, mem_univ, true_and, mem_Ioi]
    constructor
    · rintro ⟨u, rfl⟩
      exact Real.exp_pos _
    · intro ht
      exact ⟨Real.log t / 2, by rw [mul_div_cancel₀ _ (two_ne_zero), Real.exp_log ht]⟩
  have key := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hf' hinj
    (fun t : ℝ => (t : ℂ) ^ (a - 1) * Complex.exp (-(Real.pi * t : ℝ)))
  rw [himg, Measure.restrict_univ] at key
  have hmain := integral_cpow_mul_exp_neg_mul_Ioi ha Real.pi_pos
  have hconv : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-(Real.pi * t : ℝ)) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-((Real.pi : ℂ) * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp
  rw [hconv, hmain] at key
  have hrw : ∀ u : ℝ, |2 * Real.exp (2 * u)| •
      ((Real.exp (2 * u) : ℝ) ^ (a - 1) * Complex.exp (-(Real.pi * Real.exp (2 * u) : ℝ)) : ℂ) =
      2 * (Complex.exp (2 * u * a) * Complex.exp (-(Real.pi * Real.exp (2 * u) : ℝ))) := by
    intro u
    rw [abs_of_pos (by positivity), Complex.real_smul]
    have hl : (Real.exp (2 * u) : ℂ) ^ (a - 1) = Complex.exp (2 * u * (a - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne')]
      congr 1
      rw [← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      push_cast
      ring
    rw [hl]
    push_cast
    have e2 : Complex.exp (2 * u) * Complex.exp (2 * u * (a - 1)) = Complex.exp (2 * u * a) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [← e2]
    ring
  simp_rw [hrw] at key
  rw [integral_const_mul] at key
  rw [key]
  ring

/-- Integrability of `e^{2ua} e^{-π e^{2u}}` for `Re a > 0`. -/
theorem integrable_exp_gauss {a : ℂ} (ha : 0 < a.re) :
    Integrable fun u : ℝ => Complex.exp (2 * u * a) * Complex.exp (-(Real.pi * Real.exp (2 * u) : ℝ)) := by
  have hf' : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt (fun u : ℝ => Real.exp (2 * u))
      (2 * Real.exp (2 * u)) univ u := fun u _ => by
    have h := (Real.hasDerivAt_exp (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)
    exact (h.congr_deriv (by simp; ring)).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => Real.exp (2 * u)) univ := fun x _ y _ h => by
    have := Real.exp_injective h
    linarith
  have himg : (fun u : ℝ => Real.exp (2 * u)) '' univ = Ioi 0 := by
    ext t
    simp only [mem_image, mem_univ, true_and, mem_Ioi]
    constructor
    · rintro ⟨u, rfl⟩
      exact Real.exp_pos _
    · intro ht
      exact ⟨Real.log t / 2, by rw [mul_div_cancel₀ _ (two_ne_zero), Real.exp_log ht]⟩
  have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * Complex.exp (-(Real.pi * t : ℝ))) (Ioi 0) := by
    have h0 := Complex.GammaIntegral_convergent ha
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    rw [← mul_zero Real.pi, ← integrableOn_Ioi_comp_mul_left_iff _ _ hpi] at h0
    have h1 := (h0.const_mul (1 / (Real.pi : ℂ) ^ (a - 1)))
    refine IntegrableOn.congr_fun h1 (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
    rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le ht.le]
    have hne : (Real.pi : ℂ) ^ (a - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
      exact Or.inl (Complex.ofReal_ne_zero.mpr hpi.ne')
    rw [Complex.ofReal_neg]
    field_simp
    push_cast
    ring
  have hcomp := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hf' hinj _).mp
    (by rw [himg]; exact hint)
  rw [integrableOn_univ] at hcomp
  have hrw : ∀ u : ℝ, |2 * Real.exp (2 * u)| •
      ((Real.exp (2 * u) : ℝ) ^ (a - 1) * Complex.exp (-(Real.pi * Real.exp (2 * u) : ℝ)) : ℂ) =
      2 * (Complex.exp (2 * u * a) * Complex.exp (-(Real.pi * Real.exp (2 * u) : ℝ))) := by
    intro u
    rw [abs_of_pos (by positivity), Complex.real_smul]
    have hl : (Real.exp (2 * u) : ℂ) ^ (a - 1) = Complex.exp (2 * u * (a - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne')]
      congr 1
      rw [← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      push_cast
      ring
    rw [hl]
    push_cast
    have e2 : Complex.exp (2 * u) * Complex.exp (2 * u * (a - 1)) = Complex.exp (2 * u * a) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [← e2]
    ring
  simp_rw [hrw] at hcomp
  refine (hcomp.const_mul (1 / 2 : ℂ)).congr (Filter.Eventually.of_forall fun u => ?_)
  beta_reduce
  ring

/-! ### The Fourier transform of the vacuum -/

/-- The vacuum profile `h(u) = e^{u/2} e^{-π e^{2u}}` as a complex function. -/
def hfun (u : ℝ) : ℂ := ((Real.exp (u / 2) * Real.exp (-(Real.pi * Real.exp (2 * u))) : ℝ) : ℂ)

/-- The Gamma-factor exponent `a(ξ) = 1/4 − iπξ`. -/
def aex (ξ : ℝ) : ℂ := (1 / 4 : ℂ) - Complex.I * (Real.pi * ξ : ℝ)

theorem aex_re (ξ : ℝ) : (aex ξ).re = 1 / 4 := by
  simp [aex]

theorem hfun_eq (u : ℝ) : hfun u = Complex.exp (2 * u * ((1 : ℂ) / 4)) *
    Complex.exp (-(Real.pi * Real.exp (2 * u) : ℝ)) := by
  unfold hfun
  push_cast
  rw [← Complex.exp_add]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem hfun_integrable : Integrable hfun := by
  have h := integrable_exp_gauss (a := (1 : ℂ) / 4) (by norm_num)
  exact h.congr (Filter.Eventually.of_forall fun u => (hfun_eq u).symm)

/-- `𝓕 h (ξ) = ½ π^{-a(ξ)} Γ(a(ξ))`, with `a(ξ) = 1/4 − iπξ`. -/
def gam (ξ : ℝ) : ℂ := (1 / 2 : ℂ) * ((1 / (Real.pi : ℂ)) ^ aex ξ * Complex.Gamma (aex ξ))

theorem fourier_hfun (ξ : ℝ) : 𝓕 hfun ξ = gam ξ := by
  rw [Real.fourier_real_eq]
  have h1 : ∀ v : ℝ, (Real.fourierChar (-(v * ξ)) : Circle) • hfun v =
      Complex.exp (2 * v * aex ξ) * Complex.exp (-(Real.pi * Real.exp (2 * v) : ℝ)) := by
    intro v
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, hfun_eq, ← mul_assoc, ← Complex.exp_add]
    unfold aex
    congr 2
    push_cast
    ring
  simp_rw [h1]
  rw [integral_exp_gauss (by rw [aex_re]; norm_num)]
  rfl

theorem fourier_h : ((𝓕 (hV : L2R) : L2R) : ℝ → ℂ) =ᵐ[volume] gam := by
  have hmem : MemLp hfun 2 volume := (Lp.memLp hV).ae_eq (by
    filter_upwards [hV_ae] with u hu
    exact hu)
  have hto : hmem.toLp hfun = hV := by
    refine Lp.ext ?_
    filter_upwards [hmem.coeFn_toLp, hV_ae] with u h1 h2
    rw [h1, h2]
    rfl
  have := GppPlancherelPointwise.lpFourier_eq_fourierIntegral hfun_integrable hmem
  rw [hto] at this
  filter_upwards [this] with ξ hξ
  rw [hξ, fourier_hfun]

theorem gam_ne_zero (ξ : ℝ) : gam ξ ≠ 0 := by
  have hG : Complex.Gamma (aex ξ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [aex_re]; norm_num)
  have hpi : (1 / (Real.pi : ℂ)) ≠ 0 := one_div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  unfold gam
  exact mul_ne_zero (by norm_num) (mul_ne_zero (by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hpi) hG)

theorem aex_neg (ξ : ℝ) : aex (-ξ) = starRingEnd ℂ (aex ξ) := by
  apply Complex.ext <;> simp [aex]

theorem conj_cpow_pos {r : ℝ} (hr : 0 < r) (z : ℂ) :
    starRingEnd ℂ ((r : ℂ) ^ z) = (r : ℂ) ^ (starRingEnd ℂ z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), ← Complex.exp_conj, map_mul,
    ← Complex.ofReal_log hr.le, Complex.conj_ofReal]

theorem gam_neg (ξ : ℝ) : gam (-ξ) = starRingEnd ℂ (gam ξ) := by
  unfold gam
  rw [aex_neg, map_mul, map_mul, Complex.Gamma_conj]
  have h0 : (1 / (Real.pi : ℂ)) = ((1 / Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [h0, conj_cpow_pos (by positivity)]
  have : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
  rw [this]

end GppArchVacuum
