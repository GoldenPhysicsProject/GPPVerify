import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# Lower-bound Piece 4: the phase-mean identity

* `phase_mean_one`: **PROVED**. For `a : ℂ`, the mean over a full period of
  `‖1 - a * exp (φ * I)‖ ^ 2` is `1 + ‖a‖ ^ 2`.
* `phase_mean_prod`: **PROVED**. For finitely many independent uniform phases,
  the mean of the product is the product of the one-variable means.

This is the exact identity underlying the rationale for Conjecture D in
Heart's blueprint (Piece 4). The passage from a time average to the torus
average (Kronecker–Weyl), Mertens' theorem, and Conjecture D itself are not
formalized here.
-/

namespace GppLowerBoundPhaseMean

open MeasureTheory Set
open scoped Real

/-- Pointwise expansion of the squared norm: the cross term is
`-2 * (a.re * cos φ - a.im * sin φ)`. -/
lemma norm_sq_one_sub_mul_exp (a : ℂ) (φ : ℝ) :
    ‖1 - a * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2
      = (1 + ‖a‖ ^ 2) - 2 * (a.re * Real.cos φ - a.im * Real.sin φ) := by
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have ha : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, ha]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  nlinarith [hcs]

/-- **Piece 4a.** The phase mean of `‖1 - a * exp (φ * I)‖ ^ 2` over one full
period is `1 + ‖a‖ ^ 2`. -/
theorem phase_mean_one (a : ℂ) :
    (1 / (2 * Real.pi))
        * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ‖1 - a * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2
      = 1 + ‖a‖ ^ 2 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ‖1 - a * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2)
      = ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((1 + ‖a‖ ^ 2) - 2 * (a.re * Real.cos φ - a.im * Real.sin φ)) := by
    apply intervalIntegral.integral_congr
    intro φ _hφ
    exact norm_sq_one_sub_mul_exp a φ
  rw [hint]
  have hconst : IntervalIntegrable (fun _φ : ℝ => (1 + ‖a‖ ^ 2)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hcross : IntervalIntegrable
      (fun φ : ℝ => 2 * (a.re * Real.cos φ - a.im * Real.sin φ))
      volume 0 (2 * Real.pi) := by
    apply IntervalIntegrable.const_mul
    apply IntervalIntegrable.sub
    · exact (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi)).const_mul a.re
    · exact (Real.continuous_sin.intervalIntegrable 0 (2 * Real.pi)).const_mul a.im
  rw [intervalIntegral.integral_sub hconst hcross]
  have hcross_int :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          2 * (a.re * Real.cos φ - a.im * Real.sin φ)) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub
      ((Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi)).const_mul a.re)
      ((Real.continuous_sin.intervalIntegrable 0 (2 * Real.pi)).const_mul a.im)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos, integral_sin]
    simp [Real.sin_two_pi, Real.cos_two_pi]
  rw [hcross_int, sub_zero, intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  field_simp

/-- The uniform probability measure on `Ioc 0 (2π)` used in Piece 4b. -/
noncomputable def uniformPhase : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))

instance : IsFiniteMeasure uniformPhase := by
  unfold uniformPhase
  refine ⟨lt_top_iff_ne_top.mpr ?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    (measure_ne_top _ _)

/-- The one-variable mean against the uniform phase measure. -/
lemma integral_uniformPhase (a : ℂ) :
    ∫ φ, ‖1 - a * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 ∂uniformPhase
      = 1 + ‖a‖ ^ 2 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold uniformPhase
  rw [integral_smul_measure]
  have htoReal : (ENNReal.ofReal (2 * Real.pi))⁻¹.toReal = (2 * Real.pi)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpi.le]
  rw [htoReal, smul_eq_mul]
  have hIoc : (∫ φ, ‖1 - a * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2
        ∂(volume.restrict (Ioc 0 (2 * Real.pi))))
      = ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ‖1 - a * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hpi.le]
  rw [hIoc]
  have h := phase_mean_one a
  rw [one_div] at h
  calc (2 * Real.pi)⁻¹
        * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ‖1 - a * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2
      = 1 + ‖a‖ ^ 2 := h

/-- **Piece 4b.** For a finite family of independent uniform phases, the mean
of `∏ i, ‖1 - a i * exp (φ i * I)‖ ^ 2` under the product measure is
`∏ i, (1 + ‖a i‖ ^ 2)`. -/
theorem phase_mean_prod {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    ∫ φ, ∏ i, ‖1 - a i * Complex.exp ((φ i : ℂ) * Complex.I)‖ ^ 2
        ∂(Measure.pi fun _ => uniformPhase)
      = ∏ i, (1 + ‖a i‖ ^ 2) := by
  rw [integral_fintype_prod_eq_prod
    (fun i (φ : ℝ) => ‖1 - a i * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2)]
  exact Finset.prod_congr rfl fun i _hi => integral_uniformPhase (a i)

#print axioms phase_mean_one
#print axioms phase_mean_prod

end GppLowerBoundPhaseMean
