/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ECorrSewingGrowth
import GppVerify.RiemannHypothesis.RungOneReduction
import Mathlib.Tactic

/-!
# `e_corr`: evenness, continuity and logarithmic growth do not select `rhoBar`

The witness `w r = rhoBar r + cos r` satisfies `ECorrWeight`, is even, continuous and of
logarithmic growth, and is not a.e. equal to `rhoBar`.

Why `cos r` is invisible to the core: a `WindowCore` function is supported in `|y| ≤ L/2` with
`L < log 2 < 1`, so its autocorrelation at lag `1` vanishes (`y` and `y - 1` cannot both lie in the
support), and by the inversion formula `autocorr g v = (1/2π) ∫ ‖hline g r‖² cos(r v)` at `v = 1`
this says `∫ cos r · ‖hline f r‖² = 0` for every core `f`. So `cos` is in the annihilator class
(`GppECorrWeightUniqueness.ecorrWeight_iff_annihilator`).

Scope. Evenness, continuity and logarithmic growth together do not select `rhoBar` from the
annihilator class. The core sees only lags below `log 2`; a selecting condition must see data at or
beyond that. This is a statement about the class, not about any sewing operator.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing GppWindowCancellation
  GppArithmeticReflection GppPinCelestial GppECorrOperatorWeight GppECorrWeightUniqueness
  GppArchimedeanId GppECorrSewingGrowth

noncomputable section

namespace GppECorrEvenAnnihilator

/-- Core profiles have vanishing autocorrelation at lag `1`. -/
theorem autocorr_core_lag_one (f : WindowCore) : autocorr f.1 1 = 0 := by
  obtain ⟨_, _, L, hL, hsupp⟩ := f.2
  have hlog : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  unfold autocorr
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases h : L / 2 < |y|
  · simp [hsupp y h]
  · have h1 : |y| ≤ L / 2 := not_lt.mp h
    by_cases h' : L / 2 < |y - 1|
    · simp [hsupp (y - 1) h']
    · have h2 : |y - 1| ≤ L / 2 := not_lt.mp h'
      exfalso
      have htri : (1 : ℝ) ≤ |y| + |y - 1| := by
        have := abs_sub_abs_le_abs_sub (1 : ℝ) y
        have h3 : |(1 : ℝ)| - |y| ≤ |1 - y| := this
        rw [abs_sub_comm] at h3
        simp at h3
        linarith
      have hLpos : L < 1 := lt_trans hL hlog
      linarith

/-- `cos` is invisible to every core profile. -/
theorem cos_annihilator : Annihilator (fun r : ℝ => Real.cos r) := by
  intro f
  have h := autocorr_core_lag_one f
  rw [GppRungOneReduction.autocorr_eq_integral_cos f.2.1 1] at h
  have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  have h0 := (mul_eq_zero.1 h).resolve_left hpi
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)) h0
  simp only [mul_one]
  ring

theorem exists_ecorrWeight_even_continuous_logGrowth_not_ae_rhoBar :
    ∃ w : ℝ → ℝ, ECorrWeight w ∧ (∀ r : ℝ, w (-r) = w r) ∧ Continuous w ∧
      (∃ C : ℝ, ∀ r : ℝ, |w r| ≤ C + Real.log (2 + |r|)) ∧
      ¬ (w =ᵐ[MeasureTheory.volume] rhoBar) := by
  refine ⟨fun r => rhoBar r + Real.cos r, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ecorrWeight_iff_annihilator]
    · intro f
      have h := cos_annihilator f
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)) h
      simp only [add_sub_cancel_left]
    · intro f
      have h1 : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
        have hh := integrable_sq_rhoBar f.2.1
        refine hh.congr (Filter.Eventually.of_forall fun r => ?_)
        ring
      have h2 : Integrable (fun r : ℝ => Real.cos r * ‖hline f.1 r‖ ^ 2) := by
        refine Integrable.bdd_mul (c := 1)
          (GppArchimedeanFrequencySplit.integrable_sq f.2.1)
          Real.continuous_cos.aestronglyMeasurable ?_
        exact Filter.Eventually.of_forall fun r => by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one r
      refine (h1.add h2).congr (Filter.Eventually.of_forall fun r => ?_)
      simp only [Pi.add_apply]
      ring
  · intro r
    simp only [rhoBar_neg, Real.cos_neg]
  · exact rhoBar_continuous.add Real.continuous_cos
  · obtain ⟨C, hC⟩ := rhoBar_log_growth
    refine ⟨C + 1, fun r => ?_⟩
    have h1 := hC r
    have h2 := Real.abs_cos_le_one r
    calc |rhoBar r + Real.cos r| ≤ |rhoBar r| + |Real.cos r| := abs_add_le _ _
      _ ≤ C + 1 + Real.log (2 + |r|) := by linarith
  · intro hae
    have hne : ∀ r ∈ Set.Ioo (0 : ℝ) 1, rhoBar r + Real.cos r ≠ rhoBar r := by
      intro r hr h
      have hc : 0 < Real.cos r := by
        apply Real.cos_pos_of_mem_Ioo
        constructor <;> linarith [hr.1, hr.2, Real.pi_gt_three]
      linarith
    have hmeas : volume (Set.Ioo (0 : ℝ) 1) ≠ 0 := by simp
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆
        {r | ¬ ((fun r => rhoBar r + Real.cos r) r = rhoBar r)} := fun r hr => hne r hr
    exact hmeas (measure_mono_null hsub hae)

end GppECorrEvenAnnihilator

#print axioms GppECorrEvenAnnihilator.autocorr_core_lag_one
#print axioms GppECorrEvenAnnihilator.cos_annihilator
#print axioms GppECorrEvenAnnihilator.exists_ecorrWeight_even_continuous_logGrowth_not_ae_rhoBar
