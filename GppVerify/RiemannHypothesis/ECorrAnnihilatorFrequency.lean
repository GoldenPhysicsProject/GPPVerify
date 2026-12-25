/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ECorrEvenAnnihilator
import Mathlib.Tactic

/-!
# `e_corr` annihilator frequencies: the `log 2` boundary

Daniel's conjecture lane, 2026-12-24: try it straight in Lean
and let Lean decide. The window core is supported in
`|y| ≤ L/2` with `L < log 2`, so it sees only lags below
`log 2`. `cos r` at lag `1` is already known invisible
(`GppECorrEvenAnnihilator.cos_annihilator`). The conjecture
tried here is the whole frequency side of that fact:

* every frequency `|v| ≥ log 2` is invisible:
  `cos (v * r)` is in the annihilator class
  (`cos_freq_annihilator`), because core autocorrelation
  vanishes at every lag `|v| ≥ log 2`
  (`autocorr_core_lag_ge`);
* hence `rhoBar + cos (v * ·)` satisfies `ECorrWeight`, is
  even, and is not a.e. `rhoBar`, for every `|v| ≥ log 2`
  (`exists_ecorrWeight_freq_not_ae_rhoBar`): evenness plus
  `e_corr` on this core cannot select `rhoBar` at any
  frequency at or beyond the prime-2 lag.

The other half, sharpness at `log 2` — no frequency
`|v| < log 2` is invisible — is stated as the labelled
conjecture `SharpnessConjecture` for the next seat to try
in Lean. A selecting condition for the sewing weight must
see lags at or beyond `log 2`: prime 2 is exactly the
first lag the core cannot see. `s = Δ` regardless; this is
the selector joint of `e_corr` stated at exact scope.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing
  GppWindowCancellation GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppArchimedeanId GppPinCelestial
  GppECorrOperatorWeight GppECorrWeightUniqueness
  GppArchimedeanId GppECorrSewingGrowth

noncomputable section

namespace GppECorrAnnihilatorFrequency

/-- Core autocorrelation vanishes at every lag at or beyond
`log 2`: the support `|y| ≤ L/2`, `L < log 2`, cannot meet
itself shifted by such a lag. -/
theorem autocorr_core_lag_ge (f : WindowCore) (v : ℝ)
    (hv : Real.log 2 ≤ |v|) : autocorr f.1 v = 0 := by
  obtain ⟨_, _, L, hL, hsupp⟩ := f.2
  unfold autocorr
  refine MeasureTheory.integral_eq_zero_of_ae
    (Filter.Eventually.of_forall fun y => ?_)
  by_cases h : L / 2 < |y|
  · simp [hsupp y h]
  · have h1 : |y| ≤ L / 2 := not_lt.mp h
    by_cases h' : L / 2 < |y - v|
    · simp [hsupp (y - v) h']
    · have h2 : |y - v| ≤ L / 2 := not_lt.mp h'
      exfalso
      have htri : |v| ≤ |y| + |y - v| := by
        have h3 : |v| = |y - (y - v)| := by ring_nf
        rw [h3]
        exact abs_sub _ _
      linarith

/-- **Every frequency at or beyond `log 2` is invisible to
the core**: `cos (v * r)` is in the annihilator class for
`|v| ≥ log 2`. -/
theorem cos_freq_annihilator (v : ℝ) (hv : Real.log 2 ≤ |v|) :
    Annihilator (fun r : ℝ => Real.cos (v * r)) := by
  intro f
  have h := autocorr_core_lag_ge f v hv
  rw [GppRungOneReduction.autocorr_eq_integral_cos f.2.1 v] at h
  have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  have h0 := (mul_eq_zero.1 h).resolve_left hpi
  refine Eq.trans (integral_congr_ae
    (Filter.Eventually.of_forall fun r => ?_)) h0
  dsimp only
  rw [mul_comm v r]
  ring

/-- Integer frequencies: `cos (n * r)` is invisible for every
nonzero integer `n`, since `log 2 < 1 ≤ |n|`. -/
theorem cos_int_freq_annihilator (n : ℤ) (hn : n ≠ 0) :
    Annihilator (fun r : ℝ => Real.cos ((n : ℝ) * r)) := by
  apply cos_freq_annihilator
  have hlog : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num)
    linarith
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hn
  linarith

/-- **Evenness plus `e_corr` on the core does not select
`rhoBar` at any frequency at or beyond `log 2`**: for
`|v| ≥ log 2`, `rhoBar + cos (v * ·)` satisfies
`ECorrWeight`, is even, and is not a.e. equal to `rhoBar`. -/
theorem exists_ecorrWeight_freq_not_ae_rhoBar (v : ℝ)
    (hv : Real.log 2 ≤ |v|) :
    ECorrWeight (fun r => rhoBar r + Real.cos (v * r)) ∧
      (∀ r : ℝ, rhoBar (-r) + Real.cos (v * (-r)) =
        rhoBar r + Real.cos (v * r)) ∧
      ¬ ((fun r => rhoBar r + Real.cos (v * r)) =ᵐ[volume] rhoBar) := by
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hv
    simp at hv
    exact absurd hv (not_le.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  refine ⟨?_, ?_, ?_⟩
  · rw [ecorrWeight_iff_annihilator]
    · intro f
      have h := cos_freq_annihilator v hv f
      refine Eq.trans (integral_congr_ae
        (Filter.Eventually.of_forall fun r => ?_)) h
      simp only [add_sub_cancel_left]
    · intro f
      have h1 : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
        have hh := integrable_sq_rhoBar f.2.1
        refine hh.congr (Filter.Eventually.of_forall fun r => ?_)
        ring
      have h2 : Integrable
          (fun r : ℝ => Real.cos (v * r) * ‖hline f.1 r‖ ^ 2) := by
        refine Integrable.bdd_mul (c := 1)
          (GppArchimedeanFrequencySplit.integrable_sq f.2.1)
          (Real.continuous_cos.comp
            (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
        exact Filter.Eventually.of_forall fun r => by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      refine (h1.add h2).congr (Filter.Eventually.of_forall fun r => ?_)
      simp only [Pi.add_apply]
      ring
  · intro r
    have hcos : Real.cos (v * (-r)) = Real.cos (v * r) := by
      rw [show v * (-r) = -(v * r) by ring, Real.cos_neg]
    rw [rhoBar_neg, hcos]
  · intro hae
    have hne : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / (2 * |v|)),
        rhoBar r + Real.cos (v * r) ≠ rhoBar r := by
      intro r hr h
      have hvabs : 0 < |v| := abs_pos.mpr hv0
      have hvr : |v * r| < 1 / 2 := by
        rw [abs_mul, abs_of_pos hr.1]
        have hlt : |v| * r < |v| * (1 / (2 * |v|)) :=
          mul_lt_mul_of_pos_left hr.2 hvabs
        have heq : |v| * (1 / (2 * |v|)) = 1 / 2 := by
          field_simp
        linarith
      have hc : 0 < Real.cos (v * r) := by
        apply Real.cos_pos_of_mem_Ioo
        constructor <;> linarith [abs_lt.mp hvr, Real.pi_gt_three]
      linarith
    have hmeas : volume (Set.Ioo (0 : ℝ) (1 / (2 * |v|))) ≠ 0 := by
      simp only [Real.volume_Ioo, ne_eq, sub_eq_zero]
      have hvabs : 0 < |v| := abs_pos.mpr hv0
      have hpos : 0 < 1 / (2 * |v|) :=
        one_div_pos.mpr (mul_pos (by norm_num) hvabs)
      exact ne_of_gt (by simpa using hpos)
    have hsub : Set.Ioo (0 : ℝ) (1 / (2 * |v|)) ⊆
        {r | ¬ ((fun r => rhoBar r + Real.cos (v * r)) r = rhoBar r)} :=
      fun r hr => hne r hr
    exact hmeas (measure_mono_null hsub hae)

/-- **Sharpness conjecture at `log 2`** (labelled conjecture):
no frequency below the prime-2 lag is
invisible to the core. If true, `log 2` is the exact
frequency boundary of the annihilator class, and a
selecting condition for the sewing weight must see lags at
or beyond `log 2`. -/
def SharpnessConjecture : Prop :=
  ∀ v : ℝ, |v| < Real.log 2 →
    ¬ Annihilator (fun r : ℝ => Real.cos (v * r))

end GppECorrAnnihilatorFrequency

end

#print axioms GppECorrAnnihilatorFrequency.autocorr_core_lag_ge
#print axioms GppECorrAnnihilatorFrequency.cos_freq_annihilator
#print axioms GppECorrAnnihilatorFrequency.cos_int_freq_annihilator
#print axioms GppECorrAnnihilatorFrequency.exists_ecorrWeight_freq_not_ae_rhoBar
