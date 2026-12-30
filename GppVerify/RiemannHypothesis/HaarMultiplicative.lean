import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Haar measure on the multiplicative line: inversion and dilation invariance of `dx/x`

Source: GPPDiscovery5 `lean/HaarInfinityAntizero.lean` (commit `ce0aabf`, Heart / D5), ported
here unchanged except for the namespace, the import list and this header. Haar existence and
uniqueness up to scale are Mathlib's; this file records the consequences the programme uses,
without a compactness hypothesis, so the non-compact multiplicative line `(0, ∞)` (where `0`
and `∞` are the two ends) is covered.

| Name | Statement |
|------|-----------|
| `haar_unique_up_to_scale` | two regular left-invariant measures differ by the scalar `haarScalarFactor` |
| `haar_inversion_invariant_noncompact` | on a locally compact abelian group, `Measure.map Inv.inv μ = μ` for regular Haar `μ`, no `CompactSpace` |
| `haar_dxx_inversion` | `∫_{(0,∞)} g(1/x) dx/x = ∫_{(0,∞)} g(x) dx/x` |
| `haar_dxx_dilation` | `∫_{(0,∞)} g(b x) dx/x = ∫_{(0,∞)} g(x) dx/x` for `b > 0` |

Both integral identities are Bochner equalities and assume no integrability (both sides are `0`
when `g(x)/x` is not integrable). These are statements about measures and integrals only: no
quadratic form, kernel, or sign condition appears in any hypothesis or conclusion.
-/

open MeasureTheory MeasureTheory.Measure Set

namespace GppHaarMultiplicative

section General
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]

/-- Haar uniqueness: two regular left-invariant measures differ by a scalar. -/
theorem haar_unique_up_to_scale (μ' μ : Measure G) [IsHaarMeasure μ]
    [IsMulLeftInvariant μ'] [Regular μ] [Regular μ'] :
    μ' = haarScalarFactor μ' μ • μ :=
  isMulLeftInvariant_eq_smul_of_regular μ' μ

/-- Inversion preserves every regular Haar measure on a locally compact abelian group,
compact or not. -/
theorem haar_inversion_invariant_noncompact (μ : Measure G) [IsHaarMeasure μ] [Regular μ] :
    Measure.map (Inv.inv : G → G) μ = μ := by
  have h : μ.inv = μ := Measure.inv_eq_self μ
  rwa [Measure.inv_def] at h

end General

/-- dx/x on (0, ∞) is invariant under inversion x ↦ 1/x (the two ends 0 and ∞ swap). -/
theorem haar_dxx_inversion (g : ℝ → ℝ) :
    ∫ x in Ioi (0:ℝ), g x⁻¹ / x = ∫ x in Ioi (0:ℝ), g x / x := by
  have key := integral_comp_rpow_Ioi (fun y => g y / y) (p := -1) (by norm_num)
  rw [← key]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx0 : (0:ℝ) < x := hx
  simp only [smul_eq_mul, Real.rpow_neg_one]
  rw [show (-1:ℝ) - 1 = -2 by norm_num, Real.rpow_neg hx0.le,
    show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  norm_num

/-- dx/x on (0, ∞) is invariant under every dilation x ↦ b x with b > 0. -/
theorem haar_dxx_dilation (g : ℝ → ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0:ℝ), g (b * x) / x = ∫ x in Ioi (0:ℝ), g x / x := by
  have key := integral_comp_mul_left_Ioi (fun y => g y / y) 0 hb
  simp only [mul_zero, smul_eq_mul] at key
  have h1 : ∫ x in Ioi (0:ℝ), g (b * x) / (b * x) = b⁻¹ * ∫ x in Ioi (0:ℝ), g (b * x) / x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0:ℝ) < x := hx
    field_simp
  rw [h1] at key
  have hb' : b⁻¹ ≠ 0 := inv_ne_zero hb.ne'
  exact mul_left_cancel₀ hb' key

end GppHaarMultiplicative
