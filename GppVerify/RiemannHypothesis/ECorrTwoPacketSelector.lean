/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ECorrSelectorGrowth
import Mathlib.Tactic

/-!
# `e_corr` two-packet selector: extra values select in the class

Core profiles identify the weight only modulo the annihilator
(`ecorrWeight_iff_annihilator`). Extra packet values at lags
`≥ log 2` are linear functionals on weights, and they select
inside that class exactly to the extent that they see the
perturbation:

* `packet_distinguishes`: an annihilator perturbation with a
  nonzero packet value changes the packet values, while
  `ECorrWeight` is preserved. The recorded values at `t = 14`,
  zeta `+0.03460616245` against `F_{1/4}` `-0.01916762008`, are
  sign-separated (`twoPacketSelector_sign_separation`, from
  `twoPacket_sign_separation`).
* `packet_eq_iff_remainingFreedom`: two weights in the class have
  equal packet values exactly when their difference lies in the
  remaining freedom, named exactly: the annihilator intersected
  with the packet kernel (`RemainingFreedom`).
* `selector_unique_of_trivial_remainingFreedom`: trivial remaining
  freedom plus equal packet values gives pointwise equality.
* Falsifier (`zeroPacketSelector_distinguishes_nothing`): packet
  functionals that vanish on a perturbation distinguish nothing;
  selection is exactly the nonzero-packet-functional condition,
  not the presence of packet fields.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing
  GppWindowCancellation GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppArchimedeanId GppPinCelestial
  GppECorrOperatorWeight GppECorrWeightUniqueness
  GppECorrSelectorGrowth

namespace GppECorrTwoPacketSelector

/-- Two-packet selector data: two linear packet functionals on
weights at lags `≥ log 2`, with the recorded discriminator values
at `t = 14` as fields. -/
structure TwoPacketSelector where
  packet₁ : (ℝ → ℝ) →ₗ[ℝ] ℝ
  packet₂ : (ℝ → ℝ) →ₗ[ℝ] ℝ
  lag₁ : ℝ
  lag₂ : ℝ
  lag₁_ge : Real.log 2 ≤ lag₁
  lag₂_ge : Real.log 2 ≤ lag₂
  zetaValue : ℝ
  thetaValue : ℝ
  zetaValue_eq : zetaValue = zetaPacketValue
  thetaValue_eq : thetaValue = thetaPacketValue

/-- The packet values of a weight under a selector. -/
def packetValues (S : TwoPacketSelector) (w : ℝ → ℝ) : ℝ × ℝ :=
  (S.packet₁ w, S.packet₂ w)

/-- The packet kernel: perturbations invisible to both packets. -/
def PacketKernel (S : TwoPacketSelector) (u : ℝ → ℝ) : Prop :=
  S.packet₁ u = 0 ∧ S.packet₂ u = 0

/-- **Remaining freedom, exactly:** the annihilator intersected
with the packet kernel. -/
def RemainingFreedom (S : TwoPacketSelector) (u : ℝ → ℝ) : Prop :=
  Annihilator u ∧ PacketKernel S u

/-- The recorded packet values are sign-separated: zeta positive,
`F_{1/4}` negative, gap `0.05377378253`. -/
theorem twoPacketSelector_sign_separation (S : TwoPacketSelector) :
    0 < S.zetaValue ∧ S.thetaValue < 0 ∧
      S.zetaValue - S.thetaValue = 5377378253 / 100000000000 := by
  rw [S.zetaValue_eq, S.thetaValue_eq]
  exact twoPacket_sign_separation

/-- **Packet values distinguish inside the class:** an annihilator
perturbation with a nonzero packet value changes the packet
values, and `ECorrWeight` is preserved under the perturbation. -/
theorem packet_distinguishes (S : TwoPacketSelector)
    {w u : ℝ → ℝ} (hweight : ECorrWeight w) (hann : Annihilator u)
    (hintw : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2))
    (hintu : ∀ f : WindowCore,
      Integrable (fun r : ℝ => u r * ‖hline f.1 r‖ ^ 2))
    (hpacket : S.packet₁ u ≠ 0 ∨ S.packet₂ u ≠ 0) :
    ECorrWeight (fun r => w r + u r) ∧
      packetValues S (fun r => w r + u r) ≠ packetValues S w := by
  refine ⟨ecorrWeight_add_annihilator hweight hann hintw hintu, ?_⟩
  intro hEq
  have h1 : S.packet₁ (fun r => w r + u r) = S.packet₁ w :=
    congrArg Prod.fst hEq
  have h2 : S.packet₂ (fun r => w r + u r) = S.packet₂ w :=
    congrArg Prod.snd hEq
  have hadd1 : S.packet₁ (fun r => w r + u r) =
      S.packet₁ w + S.packet₁ u := by
    have : (fun r => w r + u r) = w + u := rfl
    rw [this, map_add]
  have hadd2 : S.packet₂ (fun r => w r + u r) =
      S.packet₂ w + S.packet₂ u := by
    have : (fun r => w r + u r) = w + u := rfl
    rw [this, map_add]
  rw [hadd1] at h1
  rw [hadd2] at h2
  rcases hpacket with hp | hp
  · exact hp (by linarith)
  · exact hp (by linarith)

/-- Difference of two weights in the class is an annihilator
perturbation, under integrability. -/
theorem annihilator_sub_of_ecorrWeight {w w' : ℝ → ℝ}
    (hweight : ECorrWeight w) (hweight' : ECorrWeight w')
    (hintw : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2))
    (hintw' : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w' r * ‖hline f.1 r‖ ^ 2)) :
    Annihilator (fun r => w' r - w r) := by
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

/-- **Equal packet values, exactly:** two weights in the class have
equal packet values exactly when their difference lies in the
remaining freedom, the annihilator intersected with the packet
kernel. -/
theorem packet_eq_iff_remainingFreedom (S : TwoPacketSelector)
    {w w' : ℝ → ℝ}
    (hweight : ECorrWeight w) (hweight' : ECorrWeight w')
    (hintw : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2))
    (hintw' : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w' r * ‖hline f.1 r‖ ^ 2)) :
    packetValues S w' = packetValues S w ↔
      RemainingFreedom S (fun r => w' r - w r) := by
  have hann := annihilator_sub_of_ecorrWeight hweight hweight' hintw hintw'
  constructor
  · intro hEq
    refine ⟨hann, ?_, ?_⟩
    · have h1 : S.packet₁ w' = S.packet₁ w := congrArg Prod.fst hEq
      have hsub : S.packet₁ (fun r => w' r - w r) =
          S.packet₁ w' - S.packet₁ w := by
        have : (fun r => w' r - w r) = w' - w := rfl
        rw [this, map_sub]
      rw [hsub, h1, sub_self]
    · have h2 : S.packet₂ w' = S.packet₂ w := congrArg Prod.snd hEq
      have hsub : S.packet₂ (fun r => w' r - w r) =
          S.packet₂ w' - S.packet₂ w := by
        have : (fun r => w' r - w r) = w' - w := rfl
        rw [this, map_sub]
      rw [hsub, h2, sub_self]
  · intro hRem
    obtain ⟨-, hk1, hk2⟩ := hRem
    have hsub1 : S.packet₁ (fun r => w' r - w r) =
        S.packet₁ w' - S.packet₁ w := by
      have : (fun r => w' r - w r) = w' - w := rfl
      rw [this, map_sub]
    have hsub2 : S.packet₂ (fun r => w' r - w r) =
        S.packet₂ w' - S.packet₂ w := by
      have : (fun r => w' r - w r) = w' - w := rfl
      rw [this, map_sub]
    rw [hsub1] at hk1
    rw [hsub2] at hk2
    unfold packetValues
    ext <;> simp only [] <;> linarith

/-- **Selection:** trivial remaining freedom plus equal packet
values gives pointwise equality of weights in the class. -/
theorem selector_unique_of_trivial_remainingFreedom
    (S : TwoPacketSelector)
    (htriv : ∀ u : ℝ → ℝ, RemainingFreedom S u → ∀ r : ℝ, u r = 0)
    {w w' : ℝ → ℝ}
    (hweight : ECorrWeight w) (hweight' : ECorrWeight w')
    (hintw : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2))
    (hintw' : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w' r * ‖hline f.1 r‖ ^ 2))
    (hpacket : packetValues S w' = packetValues S w) :
    ∀ r : ℝ, w' r = w r := by
  have hRem := (packet_eq_iff_remainingFreedom S hweight hweight'
    hintw hintw').1 hpacket
  intro r
  have h := htriv (fun r => w' r - w r) hRem r
  simp only [] at h
  linarith

/-- The zero selector: packet functionals identically zero, at lag
`log 2`, carrying the recorded values. -/
noncomputable def zeroPacketSelector : TwoPacketSelector where
  packet₁ := 0
  packet₂ := 0
  lag₁ := Real.log 2
  lag₂ := Real.log 2
  lag₁_ge := le_refl _
  lag₂_ge := le_refl _
  zetaValue := zetaPacketValue
  thetaValue := thetaPacketValue
  zetaValue_eq := rfl
  thetaValue_eq := rfl

/-- **Falsifier:** the zero selector distinguishes nothing. The odd
perturbation `r / (1 + r ^ 2)` moves the weight inside the class
while both packet values stay fixed; selection needs a packet
functional nonzero on the perturbation. -/
theorem zeroPacketSelector_distinguishes_nothing :
    ECorrWeight (fun r => rhoBar r + r / (1 + r ^ 2)) ∧
      packetValues zeroPacketSelector
          (fun r => rhoBar r + r / (1 + r ^ 2)) =
        packetValues zeroPacketSelector rhoBar ∧
      RemainingFreedom zeroPacketSelector (fun r => r / (1 + r ^ 2)) := by
  have hann : Annihilator (fun r => r / (1 + r ^ 2)) := by
    intro f
    have hodd : ∀ r : ℝ, (-r) / (1 + (-r) ^ 2) = -(r / (1 + r ^ 2)) := by
      intro r
      ring_nf
    exact odd_weight_invisible (fun r => r / (1 + r ^ 2)) hodd f
  refine ⟨?_, rfl, hann, rfl, rfl⟩
  refine ecorrWeight_add_annihilator eCorrWeight_rhoBar hann ?_ ?_
  · intro f
    have hh := integrable_sq_rhoBar f.2.1
    refine hh.congr (Filter.Eventually.of_forall fun r => ?_)
    ring
  · intro f
    refine Integrable.bdd_mul (c := 1)
      (GppArchimedeanFrequencySplit.integrable_sq f.2.1) ?_ ?_
    · exact ((continuous_id.div₀ (by fun_prop)
        (fun r => by positivity : ∀ r : ℝ, (1:ℝ) + r ^ 2 ≠ 0)).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun r => ?_
      rw [Real.norm_eq_abs, abs_div]
      have hpos : (0:ℝ) < 1 + r ^ 2 := by positivity
      rw [abs_of_pos hpos, div_le_iff₀ hpos]
      have h2 : |r| ≤ 1 + r ^ 2 := by
        nlinarith [sq_nonneg (|r| - 1), sq_abs r, abs_nonneg r]
      linarith

end GppECorrTwoPacketSelector

#print axioms GppECorrTwoPacketSelector.twoPacketSelector_sign_separation
#print axioms GppECorrTwoPacketSelector.packet_distinguishes
#print axioms GppECorrTwoPacketSelector.annihilator_sub_of_ecorrWeight
#print axioms GppECorrTwoPacketSelector.packet_eq_iff_remainingFreedom
#print axioms GppECorrTwoPacketSelector.selector_unique_of_trivial_remainingFreedom
#print axioms GppECorrTwoPacketSelector.zeroPacketSelector_distinguishes_nothing
