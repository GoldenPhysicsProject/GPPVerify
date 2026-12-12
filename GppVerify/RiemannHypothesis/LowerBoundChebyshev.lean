import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Lower-bound Piece 8: the Chebyshev step of Lemma D2

* `chebyshev_bad_set_measure_le`: **PROVED**. Given a mean-square bound
  `(1 / (2 * T)) * ∫ t in (-T)..T, X t ^ 2 ≤ V` for a continuous `X`, the
  Lebesgue measure (`volume.real`) of the bad set
  `{t ∈ Icc (-T) T | A * sqrt V < |X t|}` is at most `2 * T / A ^ 2`.

The mean-square bound itself (the cited Montgomery–Vaughan mean value
theorem in Heart's blueprint, Piece 8) is carried as a hypothesis; it is
not formalized here.
-/

namespace GppLowerBoundChebyshev

open MeasureTheory Set

/-- **Piece 8 (Chebyshev step).** If `X : ℝ → ℝ` is continuous and its mean
square on `[-T, T]` is at most `V > 0`, then for every `A > 0` the bad set
where `|X t| > A * sqrt V` has Lebesgue measure at most `2 * T / A ^ 2`. -/
theorem chebyshev_bad_set_measure_le {T V A : ℝ} {X : ℝ → ℝ}
    (hT : 0 < T) (hV : 0 < V) (hA : 0 < A) (hX : Continuous X)
    (hmean : (1 / (2 * T)) * ∫ t in (-T)..T, X t ^ 2 ≤ V) :
    volume.real {t ∈ Icc (-T) T | A * Real.sqrt V < |X t|} ≤ 2 * T / A ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Icc (-T) T) with hμ
  set bad : Set ℝ := {t ∈ Icc (-T) T | A * Real.sqrt V < |X t|} with hbad
  set ge : Set ℝ := {t | A ^ 2 * V ≤ X t ^ 2} with hge
  have hbad_meas : MeasurableSet bad :=
    measurableSet_Icc.inter
      (measurableSet_lt measurable_const hX.abs.measurable)
  have hbad_sub_ge : bad ⊆ ge := by
    intro t ht
    have hlt : A * Real.sqrt V < |X t| := ht.2
    have hnonneg : 0 ≤ A * Real.sqrt V :=
      mul_nonneg hA.le (Real.sqrt_nonneg V)
    have hsq : (A * Real.sqrt V) ^ 2 = A ^ 2 * V := by
      rw [mul_pow, Real.sq_sqrt hV.le]
    have hprod : 0 < (|X t| - A * Real.sqrt V) * (|X t| + A * Real.sqrt V) :=
      mul_pos (sub_pos.mpr hlt)
        (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hnonneg hlt) hnonneg)
    simp only [hge, mem_ofPred_eq]
    nlinarith [hprod, sq_abs (X t), hsq]
  have hvol_eq : volume.real bad = μ.real bad := by
    unfold Measure.real
    congr 1
    rw [hμ, Measure.restrict_apply hbad_meas]
    congr 1
    exact (Set.inter_eq_left.mpr fun t ht => ht.1).symm
  have hmono : volume.real bad ≤ μ.real ge := by
    rw [hvol_eq]
    exact measureReal_mono hbad_sub_ge
  have hint : Integrable (fun t => X t ^ 2) μ :=
    (hX.pow 2).integrableOn_Icc
  have hmarkov : (A ^ 2 * V) * μ.real ge ≤ ∫ t, X t ^ 2 ∂μ :=
    mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun t => sq_nonneg (X t)) hint (A ^ 2 * V)
  have hint_eq : (∫ t, X t ^ 2 ∂μ) = ∫ t in (-T)..T, X t ^ 2 := by
    rw [hμ]
    show (∫ t in Icc (-T) T, X t ^ 2) = ∫ t in (-T)..T, X t ^ 2
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hint_le : (∫ t, X t ^ 2 ∂μ) ≤ 2 * T * V := by
    rw [hint_eq]
    have h2T : (0 : ℝ) < 2 * T := by positivity
    have h := mul_le_mul_of_nonneg_left hmean h2T.le
    rw [← mul_assoc] at h
    field_simp at h
    linarith [h]
  have hpos : 0 < A ^ 2 * V := mul_pos (pow_pos hA 2) hV
  have hkey : (A ^ 2 * V) * volume.real bad ≤ 2 * T * V :=
    le_trans (mul_le_mul_of_nonneg_left hmono hpos.le)
      (le_trans hmarkov hint_le)
  rw [le_div_iff₀ (pow_pos hA 2)]
  have hV' : V * (volume.real bad * A ^ 2) ≤ V * (2 * T) := by
    nlinarith [hkey]
  exact le_of_mul_le_mul_left hV' hV

#print axioms chebyshev_bad_set_measure_le

end GppLowerBoundChebyshev
