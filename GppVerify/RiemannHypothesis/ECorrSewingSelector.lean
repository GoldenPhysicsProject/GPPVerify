/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ECorrWeightUniqueness
import GppVerify.RiemannHypothesis.DigammaQuarterSech
import Mathlib.Tactic

/-!
# `e_corr` sewing selector: evenness as first structure

The annihilator class does not select `rhoBar`: odd perturbations
are invisible to core profiles. The first sewing structure is
evenness. `rhoBar` is even (`rhoBar_even`), the odd counterexample
is not (`odd_counterexample_not_even`), and every weight in the
class has an even representative in the class
(`exists_even_representative`) by symmetrization, which changes
nothing against even core profiles.

An even annihilator perturbation is consistent with core
profiles alone. The
remaining selector structure is the sewing side's own data
(analyticity and growth of the spectral density, two-packet
values), named here as the next layer.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing
  GppWindowCancellation GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppArchimedeanId GppPinCelestial
  GppECorrOperatorWeight GppECorrWeightUniqueness

namespace GppECorrSewingSelector

/-- `rhoBar` is even: the archimedean density is a function of
`|r|`. -/
theorem rhoBar_even (r : ℝ) : rhoBar (-r) = rhoBar r := by
  unfold rhoBar
  have hzq : GppArchimedeanFrequencySplit.zq (-r) = (starRingEnd ℂ) (GppArchimedeanFrequencySplit.zq r) := by
    unfold GppArchimedeanFrequencySplit.zq
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      map_div₀, map_one, map_ofNat]
    push_cast
    ring
  have hnp : ∀ m : ℕ, GppArchimedeanFrequencySplit.zq r ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp [GppArchimedeanFrequencySplit.zq] at hre
    have hm0 : (0:ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
    linarith
  rw [hzq, GppDigammaQuarterSech.digamma_conj hnp, Complex.conj_re]

/-- The odd counterexample weight is not even: evenness excludes
it. -/
theorem odd_counterexample_not_even :
    ¬ ∀ r : ℝ, rhoBar (-r) + (-r) / (1 + (-r) ^ 2) =
      rhoBar r + r / (1 + r ^ 2) := by
  intro h
  have h1 := h 1
  rw [rhoBar_even] at h1
  norm_num at h1

/-- Symmetrization: the even part of a weight. -/
noncomputable def evenPart (w : ℝ → ℝ) (r : ℝ) : ℝ := (w r + w (-r)) / 2

theorem evenPart_even (w : ℝ → ℝ) (r : ℝ) :
    evenPart w (-r) = evenPart w r := by
  unfold evenPart
  rw [neg_neg]
  ring

/-- The even part of `rhoBar` is `rhoBar`. -/
theorem evenPart_rhoBar : evenPart rhoBar = rhoBar := by
  funext r
  unfold evenPart
  rw [rhoBar_even]
  ring

/-- Every weight in the annihilator class has an even
representative in the class, under integrability: symmetrization
changes nothing against even core profiles. -/
theorem exists_even_representative (w : ℝ → ℝ)
    (hw : ECorrWeight w)
    (hint : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2))
    (hintE : ∀ f : WindowCore,
      Integrable (fun r : ℝ => evenPart w r * ‖hline f.1 r‖ ^ 2)) :
    ∃ w' : ℝ → ℝ, (∀ r, w' (-r) = w' r) ∧ ECorrWeight w' := by
  refine ⟨evenPart w, evenPart_even w, ?_⟩
  rw [ecorrWeight_iff_annihilator _ hintE]
  intro f
  have hann : Annihilator (fun r => w r - rhoBar r) :=
    (ecorrWeight_iff_annihilator w hint).1 hw
  have hf := hann f
  have hodd : ∀ r : ℝ,
      ((w r - rhoBar r) - (w (-r) - rhoBar (-r))) / 2 =
        -(((w (-r) - rhoBar (-r)) - (w r - rhoBar r)) / 2) := by
    intro r
    ring
  have hzero := odd_weight_invisible
    (fun r => ((w r - rhoBar r) - (w (-r) - rhoBar (-r))) / 2)
    (fun r => by
      show ((w (-r) - rhoBar (-r)) - (w (- -r) - rhoBar (- -r))) / 2 =
        -(((w r - rhoBar r) - (w (-r) - rhoBar (-r))) / 2)
      rw [neg_neg]
      ring) f
  have hsplit : (∫ r : ℝ, (evenPart w r - rhoBar r) *
        ‖hline f.1 r‖ ^ 2) =
      (∫ r : ℝ, (w r - rhoBar r) * ‖hline f.1 r‖ ^ 2) -
        ∫ r : ℝ, (((w r - rhoBar r) - (w (-r) - rhoBar (-r))) / 2) *
          ‖hline f.1 r‖ ^ 2 := by
    rw [← integral_sub]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      simp only []
      unfold evenPart
      rw [rhoBar_even r]
      ring
    · have hrho : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
        have hh := integrable_sq_rhoBar f.2.1
        refine hh.congr (Filter.Eventually.of_forall fun r => ?_)
        ring
      refine ((hint f).sub hrho).congr
        (Filter.Eventually.of_forall fun r => ?_)
      simp only [Pi.sub_apply]
      ring
    · refine ((hint f).sub (hintE f)).congr
        (Filter.Eventually.of_forall fun r => ?_)
      simp only [Pi.sub_apply]
      unfold evenPart
      rw [rhoBar_even r]
      ring
  rw [hsplit, hf, hzero, sub_zero]

end GppECorrSewingSelector

#print axioms GppECorrSewingSelector.rhoBar_even
#print axioms GppECorrSewingSelector.odd_counterexample_not_even
#print axioms GppECorrSewingSelector.evenPart_rhoBar
#print axioms GppECorrSewingSelector.exists_even_representative
