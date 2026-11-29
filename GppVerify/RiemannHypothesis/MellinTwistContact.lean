/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements from Heart of the Cosmos / Grok,
GPT/D2, audited by Touchstone and Turbo)
-/
import GppVerify.RiemannHypothesis.DigammaIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The scalar contact identity of the balanced Mellin twist

For `0 ≤ θ < 1/2` let `C_{∞,θ} = ½[ψ(1/4 + θ/2) + ψ(1/4 − θ/2)] − log π` (so `C_{∞,0} = ψ(1/4) − log π`)
and `w(t) = e^{−t/2} / (1 − e^{−2t})`. This file proves the scalar identity the twist turns on:

  `C_{∞,θ} − C_{∞,0} = −2 ∫₀^∞ w(t) (cosh θt − 1) dt`,

from Gauss's integral for `ψ` (`GppDigammaIntegral.digamma_eq_integral`) by the substitution `t = 2u`.
`θ < 1/2` is the convergence hypothesis: `w(t)(cosh θt − 1) ~ e^{−(1/2 − θ) t}` at infinity.

No positivity of any Weil form is claimed or used here, and no zero of `ζ`: the twisted Weil form
`W_θ` does **not** preserve positivity (the filed 2×2 example `r = 0.9`, `θ = 1/4`, where
`0.9 · cosh(1/2) = 1.0149 > 1`), so nothing in this file or the next one transports positivity from
`θ = 0` to `θ > 0`.
-/

open Complex Set MeasureTheory

noncomputable section

namespace GppMellinTwist

/-- `w(t) = e^{−t/2} / (1 − e^{−2t})`. -/
def w (t : ℝ) : ℝ := Real.exp (-t / 2) / (1 - Real.exp (-2 * t))

/-- `C_{∞,θ} = ½[ψ(1/4 + θ/2) + ψ(1/4 − θ/2)] − log π`, for real `θ` (real parts of `ψ`). -/
def cInf (θ : ℝ) : ℝ :=
  ((Complex.digamma ((1 / 4 + θ / 2 : ℝ) : ℂ)).re + (Complex.digamma ((1 / 4 - θ / 2 : ℝ) : ℂ)).re) / 2
    - Real.log Real.pi

/-- The Gauss integrand `(e^{−t} − e^{−x t}) / (1 − e^{−t})` for real `x`. -/
def gaussReal (x t : ℝ) : ℝ := (Real.exp (-t) - Real.exp (-x * t)) / (1 - Real.exp (-t))

theorem gaussReal_cast (x t : ℝ) :
    (Complex.exp (-(t : ℂ)) - Complex.exp (-(x : ℂ) * t)) / (1 - Complex.exp (-(t : ℂ))) =
      ((gaussReal x t : ℝ) : ℂ) := by
  simp [gaussReal, Complex.ofReal_exp]

theorem integrableOn_gaussReal {x : ℝ} (hx : 0 < x) :
    IntegrableOn (gaussReal x) (Ioi 0) := by
  have h := (GppDigammaIntegral.integrableOn_G (z := (x : ℂ)) (by simpa using hx.le)).sub
    (GppDigammaIntegral.integrableOn_exp_neg (a := (x : ℂ)) (by simpa using hx))
  have h2 : IntegrableOn (fun t : ℝ => ((gaussReal x t : ℝ) : ℂ)) (Ioi 0) := by
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht' : 0 < t := ht
    have hne : (1 - Complex.exp (-(t : ℂ))) ≠ 0 := by
      intro h0
      have h1 : Complex.exp (-(t : ℂ)) = 1 := by linear_combination -h0
      have hr : ‖Complex.exp (-(t : ℂ))‖ < 1 := by
        rw [Complex.norm_exp]
        have := Real.exp_lt_exp.2 (by linarith : -t < 0)
        simpa using this
      rw [h1] at hr
      simp at hr
    rw [← gaussReal_cast]
    simp only [Pi.sub_apply, GppDigammaIntegral.G]
    field_simp
    ring
  refine h2.re.congr ?_
  exact Filter.Eventually.of_forall (fun t => by simp)

theorem digamma_real_eq {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = -(Real.eulerMascheroniConstant : ℂ) +
      ((∫ t : ℝ in Ioi 0, gaussReal x t : ℝ) : ℂ) := by
  have h := GppDigammaIntegral.digamma_eq_integral (z := (x : ℂ)) (by simpa using hx)
  rw [h]
  congr 1
  simp_rw [gaussReal_cast]
  exact integral_ofReal

/-- The real Gauss combination at `1/4 ± θ/2` against `1/4`, pointwise: for `t > 0`,
`g_{1/4+θ/2}(t) + g_{1/4−θ/2}(t) − 2 g_{1/4}(t) = −2 e^{−t/4} (cosh(θ t/2) − 1) / (1 − e^{−t})`. -/
theorem gauss_combination (θ t : ℝ) :
    gaussReal (1 / 4 + θ / 2) t + gaussReal (1 / 4 - θ / 2) t - 2 * gaussReal (1 / 4) t =
      -2 * (Real.exp (-t / 4) * (Real.cosh (θ * t / 2) - 1) / (1 - Real.exp (-t))) := by
  unfold gaussReal
  have e1 : Real.exp (-(1 / 4 + θ / 2) * t) = Real.exp (-t / 4) * Real.exp (-(θ * t / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(1 / 4 - θ / 2) * t) = Real.exp (-t / 4) * Real.exp (θ * t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-(1 / 4 : ℝ) * t) = Real.exp (-t / 4) := by congr 1; ring
  rw [e1, e2, e3, Real.cosh_eq]
  ring

/-- The integrand in the variable `t = 2u`: `g(2u) = w(u) (cosh θu − 1)`. -/
theorem combination_eq_w (θ u : ℝ) :
    Real.exp (-(2 * u) / 4) * (Real.cosh (θ * (2 * u) / 2) - 1) / (1 - Real.exp (-(2 * u))) =
      w u * (Real.cosh (θ * u) - 1) := by
  unfold w
  have e1 : Real.exp (-(2 * u) / 4) = Real.exp (-u / 2) := by congr 1; ring
  have e2 : Real.exp (-(2 * u)) = Real.exp (-2 * u) := by congr 1; ring
  have e3 : θ * (2 * u) / 2 = θ * u := by ring
  rw [e1, e2, e3]
  ring

/-- **Convergence for `θ < 1/2`**: `t ↦ w(t) (cosh θt − 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_w_cosh {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) :
    IntegrableOn (fun t => w t * (Real.cosh (θ * t) - 1)) (Ioi 0) := by
  have hx1 : 0 < 1 / 4 + θ / 2 := by linarith
  have hx2 : 0 < 1 / 4 - θ / 2 := by linarith
  have hx0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-t / 4) * (Real.cosh (θ * t / 2) - 1) /
      (1 - Real.exp (-t))) (Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ => (-1 / 2 : ℝ) * (gaussReal (1 / 4 + θ / 2) t +
        gaussReal (1 / 4 - θ / 2) t - 2 * gaussReal (1 / 4) t)) (Ioi 0) :=
      (((integrableOn_gaussReal hx1).add (integrableOn_gaussReal hx2)).sub
        ((integrableOn_gaussReal hx0).const_mul 2)).const_mul (-1 / 2)
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    have := gauss_combination θ t
    simp only []
    rw [this]
    ring
  have := (integrableOn_Ioi_comp_mul_left_iff
    (fun t : ℝ => Real.exp (-t / 4) * (Real.cosh (θ * t / 2) - 1) / (1 - Real.exp (-t))) 0
    (a := 2) (by norm_num)).2 (by simpa using hg)
  refine this.congr_fun (fun u _ => combination_eq_w θ u) measurableSet_Ioi

/-- **The contact identity.** For `0 ≤ θ < 1/2`,
`C_{∞,θ} − C_{∞,0} = −2 ∫₀^∞ w(t) (cosh θt − 1) dt`. -/
theorem contact_identity {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) :
    cInf θ - cInf 0 = -2 * ∫ t in Ioi (0 : ℝ), w t * (Real.cosh (θ * t) - 1) := by
  have hx1 : 0 < 1 / 4 + θ / 2 := by linarith
  have hx2 : 0 < 1 / 4 - θ / 2 := by linarith
  have hx0 : (0 : ℝ) < 1 / 4 := by norm_num
  have h1 := digamma_real_eq hx1
  have h2 := digamma_real_eq hx2
  have h0 := digamma_real_eq hx0
  have hc0 : cInf 0 = (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi := by
    unfold cInf
    have : (1 / 4 + (0 : ℝ) / 2) = 1 / 4 := by ring
    have h' : (1 / 4 - (0 : ℝ) / 2) = 1 / 4 := by ring
    rw [this, h']
    ring
  have hI : ∫ t in Ioi (0 : ℝ), gaussReal (1 / 4 + θ / 2) t + gaussReal (1 / 4 - θ / 2) t
        - 2 * gaussReal (1 / 4) t =
      (∫ t in Ioi (0 : ℝ), gaussReal (1 / 4 + θ / 2) t) +
        (∫ t in Ioi (0 : ℝ), gaussReal (1 / 4 - θ / 2) t) -
        2 * ∫ t in Ioi (0 : ℝ), gaussReal (1 / 4) t := by
    have hA := integral_add (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun t => gaussReal (1 / 4 + θ / 2) t) (g := fun t => gaussReal (1 / 4 - θ / 2) t)
      (integrableOn_gaussReal hx1) (integrableOn_gaussReal hx2)
    have hS := integral_sub (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun t => gaussReal (1 / 4 + θ / 2) t + gaussReal (1 / 4 - θ / 2) t)
      (g := fun t => 2 * gaussReal (1 / 4) t)
      ((integrableOn_gaussReal hx1).add (integrableOn_gaussReal hx2))
      ((integrableOn_gaussReal hx0).const_mul 2)
    rw [hS, hA, integral_const_mul]
  have hscale : ∫ t in Ioi (0 : ℝ), Real.exp (-t / 4) * (Real.cosh (θ * t / 2) - 1) / (1 - Real.exp (-t))
      = 2 * ∫ u in Ioi (0 : ℝ), w u * (Real.cosh (θ * u) - 1) := by
    have := integral_comp_mul_left_Ioi'
      (fun t : ℝ => Real.exp (-t / 4) * (Real.cosh (θ * t / 2) - 1) / (1 - Real.exp (-t))) 0
      (b := 2) (by norm_num)
    simp only [mul_zero, smul_eq_mul] at this
    rw [← this]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    exact combination_eq_w θ u
  have hsum : (∫ t in Ioi (0 : ℝ), gaussReal (1 / 4 + θ / 2) t) +
        (∫ t in Ioi (0 : ℝ), gaussReal (1 / 4 - θ / 2) t) -
        2 * ∫ t in Ioi (0 : ℝ), gaussReal (1 / 4) t =
      -2 * (2 * ∫ u in Ioi (0 : ℝ), w u * (Real.cosh (θ * u) - 1)) := by
    rw [← hI, ← hscale, ← integral_const_mul (-2)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    exact gauss_combination θ t
  rw [hc0]
  unfold cInf
  rw [h1, h2, h0]
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  linarith [hsum]

end GppMellinTwist

#print axioms GppMellinTwist.contact_identity
