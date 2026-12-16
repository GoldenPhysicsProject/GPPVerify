/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ECorrOperatorWeight
import GppVerify.RiemannHypothesis.BTSigmaSpectralTransform
import Mathlib.Tactic

/-!
# `e_corr` weight identification: the annihilator equivalence class

Core profiles are even in frequency, so every odd perturbation of
the weight is invisible to every core profile. Literal a.e.
uniqueness of the weight is therefore false
(`exists_ecorrWeight_not_ae_rhoBar`): `rhoBar + r / (1 + r ^ 2)`
satisfies `ECorrWeight` and is not a.e. equal to `rhoBar`.

The exact identified object is the annihilator equivalence class
(`ecorrWeight_iff_annihilator`): `ECorrWeight w` holds exactly when
`w - rhoBar` annihilates every core profile. Selecting `rhoBar`
itself is sewing-realization structure, not core-profile data.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing
  GppWindowCancellation GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppArchimedeanId GppPinCelestial
  GppECorrOperatorWeight

namespace GppECorrWeightUniqueness

/-- Core profiles are even in frequency. -/
theorem profile_even (g : ℝ → ℝ) (r : ℝ) :
    ‖hline g (-r)‖ ^ 2 = ‖hline g r‖ ^ 2 := by
  unfold hline
  have h := GppBTSigmaSpectralTransform.spectralTransform_conj g
    ((1 / 2 : ℂ) + r * Complex.I)
  have hconj : (starRingEnd ℂ) ((1 / 2 : ℂ) + r * Complex.I) =
      (1 / 2 : ℂ) + (-r : ℝ) * Complex.I := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      map_div₀, map_one, map_ofNat]
    push_cast
    ring
  rw [hconj] at h
  rw [← h]
  simp

/-- An odd perturbation integrates to zero against every core
profile, under integrability. -/
theorem odd_weight_invisible (u : ℝ → ℝ) (hu : ∀ r, u (-r) = -u r)
    (f : WindowCore)
    (hint : Integrable (fun r : ℝ => u r * ‖hline f.1 r‖ ^ 2)) :
    ∫ r : ℝ, u r * ‖hline f.1 r‖ ^ 2 = 0 := by
  have h := integral_neg_eq_self (fun r : ℝ => u r * ‖hline f.1 r‖ ^ 2) (μ := volume)
  have hfun : (fun r : ℝ => u (-r) * ‖hline f.1 (-r)‖ ^ 2) =
      fun r : ℝ => -(u r * ‖hline f.1 r‖ ^ 2) := by
    funext r
    rw [hu r, profile_even]
    ring
  rw [hfun, integral_neg] at h
  linarith

/-- The core-profile annihilator: perturbations invisible to every
core profile. -/
def Annihilator (u : ℝ → ℝ) : Prop :=
  ∀ f : WindowCore, ∫ r : ℝ, u r * ‖hline f.1 r‖ ^ 2 = 0

/-- **`e_corr` identifies exactly the annihilator class.** -/
theorem ecorrWeight_iff_annihilator (w : ℝ → ℝ)
    (hw : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2)) :
    ECorrWeight w ↔ Annihilator (fun r => w r - rhoBar r) := by
  rw [eCorrWeight_iff_integral_identity w hw]
  constructor
  · intro h f
    have hf := h f
    have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
    have hint0 : (∫ r : ℝ, (rhoBar r - w r) * ‖hline f.1 r‖ ^ 2) = 0 :=
      (mul_eq_zero.1 hf).resolve_left hpi
    have : (∫ r : ℝ, (w r - rhoBar r) * ‖hline f.1 r‖ ^ 2) =
        -∫ r : ℝ, (rhoBar r - w r) * ‖hline f.1 r‖ ^ 2 := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      ring
    rw [this, hint0, neg_zero]
  · intro h f
    have hf := h f
    have : (∫ r : ℝ, (rhoBar r - w r) * ‖hline f.1 r‖ ^ 2) =
        -∫ r : ℝ, (w r - rhoBar r) * ‖hline f.1 r‖ ^ 2 := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      ring
    rw [this, hf, neg_zero, mul_zero]

/-- **Literal a.e. uniqueness is false:** an odd perturbation of
`rhoBar` satisfies `ECorrWeight` without being a.e. equal to it. -/
theorem exists_ecorrWeight_not_ae_rhoBar :
    ∃ w : ℝ → ℝ, ECorrWeight w ∧ ¬ (w =ᵐ[volume] rhoBar) := by
  refine ⟨fun r => rhoBar r + r / (1 + r ^ 2), ?_, ?_⟩
  · rw [ecorrWeight_iff_annihilator]
    · intro f
      have hint : Integrable
          (fun r : ℝ => (r / (1 + r ^ 2)) * ‖hline f.1 r‖ ^ 2) := by
        refine Integrable.bdd_mul (c := 1)
          (GppArchimedeanFrequencySplit.integrable_sq f.2.1)
          ?_ ?_
        · exact ((continuous_id.div₀ (by fun_prop)
            (fun r => by positivity : ∀ r : ℝ, (1:ℝ) + r ^ 2 ≠ 0)).aestronglyMeasurable)
        · refine Filter.Eventually.of_forall fun r => ?_
          rw [Real.norm_eq_abs, abs_div]
          have h1 : (0:ℝ) < 1 + r ^ 2 := by positivity
          rw [abs_of_pos h1]
          rw [div_le_iff₀ h1]
          have h2 : |r| ≤ 1 + r ^ 2 := by
            nlinarith [sq_nonneg (|r| - 1), sq_abs r, abs_nonneg r]
          linarith
      have hodd : ∀ r : ℝ, (-r) / (1 + (-r) ^ 2) = -(r / (1 + r ^ 2)) := by
        intro r
        ring_nf
      have h := odd_weight_invisible (fun r => r / (1 + r ^ 2)) hodd f hint
      refine (integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)).trans h
      ring
    · intro f
      have h1 : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
        have hh := integrable_sq_rhoBar f.2.1
        refine hh.congr (Filter.Eventually.of_forall fun r => ?_)
        ring
      have h2 : Integrable
          (fun r : ℝ => (r / (1 + r ^ 2)) * ‖hline f.1 r‖ ^ 2) := by
        refine Integrable.bdd_mul (c := 1)
          (GppArchimedeanFrequencySplit.integrable_sq f.2.1)
          ?_ ?_
        · exact ((continuous_id.div₀ (by fun_prop)
            (fun r => by positivity : ∀ r : ℝ, (1:ℝ) + r ^ 2 ≠ 0)).aestronglyMeasurable)
        · refine Filter.Eventually.of_forall fun r => ?_
          rw [Real.norm_eq_abs, abs_div]
          have hpos : (0:ℝ) < 1 + r ^ 2 := by positivity
          rw [abs_of_pos hpos, div_le_iff₀ hpos]
          have h2 : |r| ≤ 1 + r ^ 2 := by
            nlinarith [sq_nonneg (|r| - 1), sq_abs r, abs_nonneg r]
          linarith
      refine (h1.add h2).congr (Filter.Eventually.of_forall fun r => ?_)
      simp only [Pi.add_apply]
      ring
  · intro hae
    have hpos : ∀ r ∈ Set.Ioo (0:ℝ) 1, (0:ℝ) < r / (1 + r ^ 2) := by
      intro r hr
      apply div_pos hr.1
      positivity
    have hne : ∀ r ∈ Set.Ioo (0:ℝ) 1,
        rhoBar r + r / (1 + r ^ 2) ≠ rhoBar r := by
      intro r hr h
      have := hpos r hr
      linarith
    have hmeas : volume (Set.Ioo (0:ℝ) 1) ≠ 0 := by
      simp
    have hsub : Set.Ioo (0:ℝ) 1 ⊆
        {r | ¬ (rhoBar r + r / (1 + r ^ 2) = rhoBar r)} := by
      intro r hr
      exact hne r hr
    have hnull : volume {r | ¬ ((fun r => rhoBar r + r / (1 + r ^ 2)) r
        = rhoBar r)} = 0 := hae
    exact hmeas (measure_mono_null hsub hnull)

end GppECorrWeightUniqueness

#print axioms GppECorrWeightUniqueness.profile_even
#print axioms GppECorrWeightUniqueness.odd_weight_invisible
#print axioms GppECorrWeightUniqueness.ecorrWeight_iff_annihilator
#print axioms GppECorrWeightUniqueness.exists_ecorrWeight_not_ae_rhoBar
