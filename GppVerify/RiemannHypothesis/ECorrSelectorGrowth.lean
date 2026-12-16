/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ECorrSewingSelector
import Mathlib.Tactic

/-!
# `e_corr` selector layer: evenness, analyticity, growth, two packets

Cheapest falsifier first. Evenness plus an entire extension plus
polynomial growth in the strip `|Im z| ≤ 1/2` does not by itself
exclude an annihilator perturbation: a Paley–Wiener perturbation
whose inverse Fourier transform is an even bump supported outside
`[-2 log 2, 2 log 2]` is even, entire, rapidly decaying on the real
line and polynomially bounded in every bounded strip, while core
autocorrelations are supported inside the window. That existence
statement is named here as the open proposition
`PaleyWienerAnnihilatorExists`, taken as a named hypothesis where used.
The candidate killer is therefore not strip growth but smaller
exponential type, or extra values such as the two-packet
discriminator.

What is proved here, with hypotheses explicit:

* `selectorData_add_annihilator`: the selector hypotheses (even,
  entire extension, strip polynomial growth at a fixed exponent)
  and `ECorrWeight` are stable under adding an annihilator
  perturbation carrying the same selector data. The remaining
  freedom is that intersection; triviality of the intersection
  implies uniqueness (`selector_unique_of_trivial_intersection`).
* `twoPacket_sign_separation`: the recorded two-packet values at
  `t = 14`, `+0.03460616245` for zeta and `-0.01916762008` for
  `F_{1/4}`, are exactly sign-separated, with stability margin
  `0.01916762008` (`twoPacket_sign_stable`).
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing
  GppWindowCancellation GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppArchimedeanId GppPinCelestial
  GppECorrOperatorWeight GppECorrWeightUniqueness
  GppECorrSewingSelector

namespace GppECorrSelectorGrowth

/-- Entire extension with polynomial growth in the strip
`|Im z| ≤ 1/2`, at fixed exponent `n`. -/
structure AnalyticGrowth (W : ℂ → ℂ) (n : ℕ) : Prop where
  entire : Differentiable ℂ W
  strip_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.im| ≤ 1 / 2 →
    ‖W z‖ ≤ C * (1 + |z.re|) ^ n

/-- Selector data for a real weight at exponent `n`: even, with an
entire strip-polynomial extension agreeing on the real line. -/
def SelectorData (w : ℝ → ℝ) (n : ℕ) : Prop :=
  (∀ r : ℝ, w (-r) = w r) ∧
    ∃ W : ℂ → ℂ, (∀ r : ℝ, W r = w r) ∧ AnalyticGrowth W n

/-- Analytic growth is stable under addition at fixed exponent. -/
theorem analyticGrowth_add {W U : ℂ → ℂ} {n : ℕ}
    (hW : AnalyticGrowth W n) (hU : AnalyticGrowth U n) :
    AnalyticGrowth (fun z => W z + U z) n := by
  obtain ⟨C, hC, hbound⟩ := hW.strip_bound
  obtain ⟨D, hD, hbound'⟩ := hU.strip_bound
  refine ⟨hW.entire.add hU.entire, C + D, add_nonneg hC hD, fun z hz => ?_⟩
  calc ‖W z + U z‖ ≤ ‖W z‖ + ‖U z‖ := norm_add_le _ _
    _ ≤ C * (1 + |z.re|) ^ n + D * (1 + |z.re|) ^ n :=
        add_le_add (hbound z hz) (hbound' z hz)
    _ = (C + D) * (1 + |z.re|) ^ n := by ring

/-- Selector data is stable under addition at fixed exponent. -/
theorem selectorData_add {w u : ℝ → ℝ} {n : ℕ}
    (hw : SelectorData w n) (hu : SelectorData u n) :
    SelectorData (fun r => w r + u r) n := by
  obtain ⟨hw_even, W, hW, hWg⟩ := hw
  obtain ⟨hu_even, U, hU, hUg⟩ := hu
  refine ⟨fun r => by show w (-r) + u (-r) = w r + u r; rw [hw_even r, hu_even r],
    fun z => W z + U z,
    fun r => by show W r + U r = ((w r + u r : ℝ) : ℂ); rw [hW r, hU r]; push_cast; ring,
    analyticGrowth_add hWg hUg⟩

/-- `ECorrWeight` is stable under adding an annihilator
perturbation, under integrability of both weights. -/
theorem ecorrWeight_add_annihilator {w u : ℝ → ℝ}
    (hw : ECorrWeight w) (hu : Annihilator u)
    (hintw : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2))
    (hintu : ∀ f : WindowCore,
      Integrable (fun r : ℝ => u r * ‖hline f.1 r‖ ^ 2)) :
    ECorrWeight (fun r => w r + u r) := by
  have hint : ∀ f : WindowCore,
      Integrable (fun r : ℝ => (w r + u r) * ‖hline f.1 r‖ ^ 2) := by
    intro f
    refine ((hintw f).add (hintu f)).congr
      (Filter.Eventually.of_forall fun r => ?_)
    simp only [Pi.add_apply]
    ring
  rw [ecorrWeight_iff_annihilator _ hint]
  intro f
  have hann : Annihilator (fun r => w r - rhoBar r) :=
    (ecorrWeight_iff_annihilator w hintw).1 hw
  have hsplit : (∫ r : ℝ, (w r + u r - rhoBar r) *
        ‖hline f.1 r‖ ^ 2) =
      (∫ r : ℝ, (w r - rhoBar r) * ‖hline f.1 r‖ ^ 2) +
        ∫ r : ℝ, u r * ‖hline f.1 r‖ ^ 2 := by
    rw [← integral_add]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      ring
    · have hrho : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
        have hh := integrable_sq_rhoBar f.2.1
        refine hh.congr (Filter.Eventually.of_forall fun r => ?_)
        ring
      refine ((hintw f).sub hrho).congr
        (Filter.Eventually.of_forall fun r => ?_)
      simp only [Pi.sub_apply]
      ring
    · exact hintu f
  rw [hsplit, hann f, hu f, add_zero]

/-- **Selector stability:** evenness, entire extension, strip
polynomial growth and `ECorrWeight` together are stable under
annihilator perturbations carrying the same selector data. These
hypotheses therefore distinguish weights only modulo the
annihilator intersection named in
`selector_unique_of_trivial_intersection`. -/
theorem selectorData_add_annihilator {w u : ℝ → ℝ} {n : ℕ}
    (hw : SelectorData w n) (hu : SelectorData u n)
    (hweight : ECorrWeight w) (hann : Annihilator u)
    (hintw : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2))
    (hintu : ∀ f : WindowCore,
      Integrable (fun r : ℝ => u r * ‖hline f.1 r‖ ^ 2)) :
    SelectorData (fun r => w r + u r) n ∧
      ECorrWeight (fun r => w r + u r) :=
  ⟨selectorData_add hw hu,
    ecorrWeight_add_annihilator hweight hann hintw hintu⟩

/-- **Remaining freedom, exactly:** selector uniqueness at exponent
`n` (any two selector weights in the class agree, under
integrability) holds if the annihilator intersection with selector
data at exponent `n` is trivial in the difference. -/
theorem selector_unique_of_trivial_intersection {n : ℕ}
    (htriv : ∀ u : ℝ → ℝ, SelectorData u n → Annihilator u →
      (∀ f : WindowCore,
        Integrable (fun r : ℝ => u r * ‖hline f.1 r‖ ^ 2)) →
      ∀ r : ℝ, u r = 0)
    {w w' : ℝ → ℝ} (hw : SelectorData w n) (hw' : SelectorData w' n)
    (hweight : ECorrWeight w) (hweight' : ECorrWeight w')
    (hintw : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2))
    (hintw' : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w' r * ‖hline f.1 r‖ ^ 2))
    (hintdiff : ∀ f : WindowCore,
      Integrable (fun r : ℝ => (w' r - w r) * ‖hline f.1 r‖ ^ 2)) :
    ∀ r : ℝ, w' r = w r := by
  have hann : Annihilator (fun r => w' r - w r) := by
    intro f
    have h1 : Annihilator (fun r => w' r - rhoBar r) :=
      (ecorrWeight_iff_annihilator w' hintw').1 hweight'
    have h2 : Annihilator (fun r => w r - rhoBar r) :=
      (ecorrWeight_iff_annihilator w hintw).1 hweight
    have hsplit : (∫ r : ℝ, (w' r - w r) * ‖hline f.1 r‖ ^ 2) =
        (∫ r : ℝ, (w' r - rhoBar r) * ‖hline f.1 r‖ ^ 2) -
          ∫ r : ℝ, (w r - rhoBar r) * ‖hline f.1 r‖ ^ 2 := by
      rw [← integral_sub]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
        ring
      · have hrho : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
          have hh := integrable_sq_rhoBar f.2.1
          refine hh.congr (Filter.Eventually.of_forall fun r => ?_)
          ring
        refine ((hintw' f).sub hrho).congr
          (Filter.Eventually.of_forall fun r => ?_)
        simp only [Pi.sub_apply]
        ring
      · have hrho : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
          have hh := integrable_sq_rhoBar f.2.1
          refine hh.congr (Filter.Eventually.of_forall fun r => ?_)
          ring
        refine ((hintw f).sub hrho).congr
          (Filter.Eventually.of_forall fun r => ?_)
        simp only [Pi.sub_apply]
        ring
    rw [hsplit, h1 f, h2 f, sub_zero]
  have hsel : SelectorData (fun r => w' r - w r) n := by
    obtain ⟨hw_even, W, hW, hWg⟩ := hw
    obtain ⟨hw'_even, W', hW', hW'g⟩ := hw'
    obtain ⟨C, hC, hbound⟩ := hWg.strip_bound
    obtain ⟨D, hD, hbound'⟩ := hW'g.strip_bound
    refine ⟨fun r => by show w' (-r) - w (-r) = w' r - w r; rw [hw'_even r, hw_even r],
      fun z => W' z - W z,
      fun r => by show W' r - W r = ((w' r - w r : ℝ) : ℂ); rw [hW' r, hW r]; push_cast; ring,
      hW'g.entire.sub hWg.entire, C + D, add_nonneg hC hD, fun z hz => ?_⟩
    calc ‖W' z - W z‖ ≤ ‖W' z‖ + ‖W z‖ := norm_sub_le _ _
      _ ≤ D * (1 + |z.re|) ^ n + C * (1 + |z.re|) ^ n :=
          add_le_add (hbound' z hz) (hbound z hz)
      _ = (C + D) * (1 + |z.re|) ^ n := by ring
  intro r
  have h := htriv (fun r => w' r - w r) hsel hann hintdiff r
  linarith

/-- **Open proposition (Paley–Wiener falsifier):** a nonzero even
annihilator perturbation with entire strip-polynomial extension
exists at some exponent. If true, evenness, analyticity and strip
growth together do not select `rhoBar`; the selector needs smaller
exponential type or extra values. -/
def PaleyWienerAnnihilatorExists : Prop :=
  ∃ (u : ℝ → ℝ) (n : ℕ), (∃ r : ℝ, u r ≠ 0) ∧
    SelectorData u n ∧ Annihilator u ∧
    ∀ f : WindowCore,
      Integrable (fun r : ℝ => u r * ‖hline f.1 r‖ ^ 2)

/-- Strip polynomial growth weakens to any larger exponent. -/
theorem analyticGrowth_mono {W : ℂ → ℂ} {m n : ℕ} (hmn : m ≤ n)
    (hW : AnalyticGrowth W m) : AnalyticGrowth W n := by
  obtain ⟨C, hC, hbound⟩ := hW.strip_bound
  refine ⟨hW.entire, C, hC, fun z hz => ?_⟩
  refine le_trans (hbound z hz) ?_
  apply mul_le_mul_of_nonneg_left _ hC
  apply pow_le_pow_right₀ _ hmn
  have : (0:ℝ) ≤ |z.re| := abs_nonneg _
  linarith

/-- Selector data weakens to any larger exponent. -/
theorem selectorData_mono {w : ℝ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hw : SelectorData w m) : SelectorData w n := by
  obtain ⟨h_even, W, hW, hWg⟩ := hw
  exact ⟨h_even, W, hW, analyticGrowth_mono hmn hWg⟩

/-- The Paley–Wiener falsifier, if it holds, produces a second
selector weight in the class distinct from the first, at a common
exponent. -/
theorem paleyWiener_gives_second_selector
    (hPW : PaleyWienerAnnihilatorExists)
    {w : ℝ → ℝ} {n : ℕ} (hw : SelectorData w n)
    (hweight : ECorrWeight w)
    (hintw : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2)) :
    ∃ (w' : ℝ → ℝ) (k : ℕ), SelectorData w' k ∧ ECorrWeight w' ∧
      ∃ r : ℝ, w' r ≠ w r := by
  obtain ⟨u, m, hne, hu, hann, hintu⟩ := hPW
  obtain ⟨r, hr⟩ := hne
  refine ⟨fun r => w r + u r, n + m,
    selectorData_add (selectorData_mono (Nat.le_add_right n m) hw)
      (selectorData_mono (Nat.le_add_left m n) hu),
    ecorrWeight_add_annihilator hweight hann hintw hintu, r, ?_⟩
  simp only []
  intro h
  apply hr
  linarith

/-- Recorded two-packet discriminator value for zeta at `t = 14`. -/
noncomputable def zetaPacketValue : ℝ := 3460616245 / 100000000000

/-- Recorded two-packet discriminator value for `F_{1/4}` at
`t = 14`. -/
noncomputable def thetaPacketValue : ℝ := -1916762008 / 100000000000

/-- **Two-packet sign separation, exact:** the zeta value is
positive, the `F_{1/4}` value is negative, and the gap is
`0.05377378253`. -/
theorem twoPacket_sign_separation :
    0 < zetaPacketValue ∧ thetaPacketValue < 0 ∧
      zetaPacketValue - thetaPacketValue = 5377378253 / 100000000000 := by
  unfold zetaPacketValue thetaPacketValue
  norm_num

/-- **Sign stability margin:** perturbations of either recorded
value by less than `0.01916762008` preserve its sign. -/
theorem twoPacket_sign_stable {a b : ℝ}
    (ha : |a - zetaPacketValue| < 1916762008 / 100000000000)
    (hb : |b - thetaPacketValue| < 1916762008 / 100000000000) :
    0 < a ∧ b < 0 := by
  simp only [zetaPacketValue, thetaPacketValue] at ha hb
  rw [abs_lt] at ha hb
  constructor <;> linarith

end GppECorrSelectorGrowth

#print axioms GppECorrSelectorGrowth.analyticGrowth_mono
#print axioms GppECorrSelectorGrowth.selectorData_mono
#print axioms GppECorrSelectorGrowth.analyticGrowth_add
#print axioms GppECorrSelectorGrowth.selectorData_add
#print axioms GppECorrSelectorGrowth.ecorrWeight_add_annihilator
#print axioms GppECorrSelectorGrowth.selectorData_add_annihilator
#print axioms GppECorrSelectorGrowth.selector_unique_of_trivial_intersection
#print axioms GppECorrSelectorGrowth.paleyWiener_gives_second_selector
#print axioms GppECorrSelectorGrowth.twoPacket_sign_separation
#print axioms GppECorrSelectorGrowth.twoPacket_sign_stable
