/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ECorrTwoPacketSelector
import Mathlib.Tactic

/-!
# `e_corr` concrete packet functionals from core profiles

Concrete packets, not abstract functionals: at lag `a`, against a
core profile,

`concretePacket f a w = ∫ r, w r * ‖hline f.1 r‖ ^ 2 * cos (a * r)`.

Falsifier first. The kernel is even in frequency (core profile
even, cosine even), so concrete packets do **not** separate the
odd annihilator perturbation `r / (1 + r ^ 2)`
(`concretePacket_odd_invisible`): that perturbation moves the
weight inside the class and every concrete packet value stays
fixed. What concrete packets do separate is a cosine perturbation
at their own lag (`concretePacket_cos_pos`, under the named
visibility hypothesis), and in general exactly those annihilator
perturbations with a nonzero concrete packet value
(`concretePacket_distinguishes`). Paley–Wiener perturbations are
separated exactly under that nonzero-value condition, named, not
assumed.

Recorded two-packet values at `t = 14` are carried as fields with
their sign separation (`concreteTwoPacket_sign_separation`).
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing
  GppWindowCancellation GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppArchimedeanId GppPinCelestial
  GppECorrOperatorWeight GppECorrWeightUniqueness
  GppECorrSelectorGrowth GppECorrTwoPacketSelector

namespace GppECorrConcretePackets

/-- **Concrete packet functional** at lag `a` against core profile
`f`: the weight integrated against profile times `cos (a ·)`. -/
noncomputable def concretePacket (f : WindowCore) (a : ℝ)
    (w : ℝ → ℝ) : ℝ :=
  ∫ r : ℝ, w r * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r)

/-- Concrete packet at lag `log 2`. -/
noncomputable def packetLog2 (f : WindowCore) (w : ℝ → ℝ) : ℝ :=
  concretePacket f (Real.log 2) w

/-- Concrete packet at lag `log 3`. -/
noncomputable def packetLog3 (f : WindowCore) (w : ℝ → ℝ) : ℝ :=
  concretePacket f (Real.log 3) w

theorem log2_le_log3 : Real.log 2 ≤ Real.log 3 := by
  apply Real.log_le_log (by norm_num) (by norm_num)

/-- Concrete packets are additive in the weight under
integrability of both packet integrands. -/
theorem concretePacket_add (f : WindowCore) (a : ℝ) {w u : ℝ → ℝ}
    (hw : Integrable (fun r : ℝ =>
      w r * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r)))
    (hu : Integrable (fun r : ℝ =>
      u r * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r))) :
    concretePacket f a (fun r => w r + u r) =
      concretePacket f a w + concretePacket f a u := by
  unfold concretePacket
  rw [← integral_add hw hu]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  ring

/-- **Falsifier:** an odd perturbation is invisible to every
concrete packet, under integrability. The kernel is even. -/
theorem concretePacket_odd_invisible (f : WindowCore) (a : ℝ)
    {u : ℝ → ℝ} (hu : ∀ r, u (-r) = -u r)
    (hint : Integrable (fun r : ℝ =>
      u r * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r))) :
    concretePacket f a u = 0 := by
  unfold concretePacket
  have h := integral_neg_eq_self
    (fun r : ℝ => u r * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r))
    (μ := volume)
  have hfun : (fun r : ℝ =>
        u (-r) * ‖hline f.1 (-r)‖ ^ 2 * Real.cos (a * (-r))) =
      fun r : ℝ => -(u r * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r)) := by
    funext r
    rw [hu r, profile_even]
    have hcos : Real.cos (a * (-r)) = Real.cos (a * r) := by
      rw [mul_neg, Real.cos_neg]
    rw [hcos]
    ring
  rw [hfun, integral_neg] at h
  linarith

/-- **Cosine perturbation separated at its own lag:** the packet
value of `cos (a ·)` at lag `a` is strictly positive under the
visibility hypothesis that profile and cosine are jointly nonzero
somewhere. -/
theorem concretePacket_cos_pos (f : WindowCore) (a : ℝ)
    (hvis : ∃ r : ℝ, hline f.1 r ≠ 0 ∧ Real.cos (a * r) ≠ 0) :
    0 < concretePacket f a (fun r => Real.cos (a * r)) := by
  obtain ⟨r₀, hr₀, hc₀⟩ := hvis
  unfold concretePacket
  have hcont : Continuous (fun r : ℝ =>
      Real.cos (a * r) * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r)) := by
    apply Continuous.mul
    · apply Continuous.mul
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
      · exact ((hline_continuous f.2.1).norm).pow 2
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hnonneg : ∀ r : ℝ, 0 ≤
      Real.cos (a * r) * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r) := by
    intro r
    have h : Real.cos (a * r) * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r) =
        ‖hline f.1 r‖ ^ 2 * (Real.cos (a * r)) ^ 2 := by ring
    rw [h]
    positivity
  have hpos₀ : 0 <
      Real.cos (a * r₀) * ‖hline f.1 r₀‖ ^ 2 * Real.cos (a * r₀) := by
    have h : Real.cos (a * r₀) * ‖hline f.1 r₀‖ ^ 2 * Real.cos (a * r₀) =
        ‖hline f.1 r₀‖ ^ 2 * (Real.cos (a * r₀)) ^ 2 := by ring
    rw [h]
    positivity
  have hint : Integrable (fun r : ℝ =>
      Real.cos (a * r) * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r)) := by
    refine Integrable.bdd_mul (c := 1)
      (GppArchimedeanFrequencySplit.integrable_sq f.2.1) ?_ ?_
    · exact ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun r => by ring)
    · refine Filter.Eventually.of_forall fun r => ?_
      rw [Real.norm_eq_abs]
      have h1 : |Real.cos (a * r) * Real.cos (a * r)| ≤ 1 := by
        calc |Real.cos (a * r) * Real.cos (a * r)|
            = |Real.cos (a * r)| * |Real.cos (a * r)| := abs_mul _ _
          _ ≤ 1 * 1 := by
              apply mul_le_mul (Real.abs_cos_le_one _)
                (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      refine h1.trans_eq ?_
      ring_nf
      rw [abs_mul]
  rw [integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall hnonneg) hint]
  have hopen : IsOpen {r : ℝ | 0 <
      Real.cos (a * r) * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r)} :=
    isOpen_lt continuous_const hcont
  have hsub : {r : ℝ | 0 <
        Real.cos (a * r) * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r)} ⊆
      Function.support (fun r : ℝ =>
        Real.cos (a * r) * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r)) := by
    intro r hr
    exact ne_of_gt hr
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  exact hopen.measure_pos (μ := volume) ⟨r₀, hpos₀⟩

/-- **Concrete packets distinguish exactly at nonzero packet
value:** an annihilator perturbation with nonzero concrete packet
value at lag `a ≥ log 2` changes that packet value while
`ECorrWeight` is preserved. -/
theorem concretePacket_distinguishes (f : WindowCore) {a : ℝ}
    (ha : Real.log 2 ≤ a)
    {w u : ℝ → ℝ} (hweight : ECorrWeight w) (hann : Annihilator u)
    (hintw : ∀ g : WindowCore,
      Integrable (fun r : ℝ => w r * ‖hline g.1 r‖ ^ 2))
    (hintu : ∀ g : WindowCore,
      Integrable (fun r : ℝ => u r * ‖hline g.1 r‖ ^ 2))
    (hpacketw : Integrable (fun r : ℝ =>
      w r * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r)))
    (hpacketu : Integrable (fun r : ℝ =>
      u r * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r)))
    (hne : concretePacket f a u ≠ 0) :
    ECorrWeight (fun r => w r + u r) ∧
      concretePacket f a (fun r => w r + u r) ≠
        concretePacket f a w := by
  refine ⟨ecorrWeight_add_annihilator hweight hann hintw hintu, ?_⟩
  rw [concretePacket_add f a hpacketw hpacketu]
  intro h
  apply hne
  linarith

/-- **Odd falsifier, packaged:** the odd annihilator perturbation
moves `rhoBar` inside the class while every concrete packet value
at every lag stays fixed, under packet integrability. -/
theorem concretePacket_odd_falsifier (f : WindowCore) (a : ℝ)
    (hpacketrho : Integrable (fun r : ℝ =>
      rhoBar r * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r)))
    (hpacketodd : Integrable (fun r : ℝ =>
      (r / (1 + r ^ 2)) * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r))) :
    ECorrWeight (fun r => rhoBar r + r / (1 + r ^ 2)) ∧
      concretePacket f a (fun r => rhoBar r + r / (1 + r ^ 2)) =
        concretePacket f a rhoBar := by
  have hann : Annihilator (fun r => r / (1 + r ^ 2)) := by
    intro g
    have hodd : ∀ r : ℝ, (-r) / (1 + (-r) ^ 2) = -(r / (1 + r ^ 2)) := by
      intro r
      ring_nf
    exact odd_weight_invisible (fun r => r / (1 + r ^ 2)) hodd g
  refine ⟨?_, ?_⟩
  · refine ecorrWeight_add_annihilator eCorrWeight_rhoBar hann ?_ ?_
    · intro g
      have hh := integrable_sq_rhoBar g.2.1
      refine hh.congr (Filter.Eventually.of_forall fun r => ?_)
      ring
    · intro g
      refine Integrable.bdd_mul (c := 1)
        (GppArchimedeanFrequencySplit.integrable_sq g.2.1) ?_ ?_
      · exact ((continuous_id.div₀ (by fun_prop)
          (fun r => by positivity : ∀ r : ℝ, (1:ℝ) + r ^ 2 ≠ 0)).aestronglyMeasurable)
      · refine Filter.Eventually.of_forall fun r => ?_
        rw [Real.norm_eq_abs, abs_div]
        have hpos : (0:ℝ) < 1 + r ^ 2 := by positivity
        rw [abs_of_pos hpos, div_le_iff₀ hpos]
        have h2 : |r| ≤ 1 + r ^ 2 := by
          nlinarith [sq_nonneg (|r| - 1), sq_abs r, abs_nonneg r]
        linarith
  · rw [concretePacket_add f a hpacketrho hpacketodd,
      concretePacket_odd_invisible f a (u := fun r => r / (1 + r ^ 2))
        (by intro r; ring_nf) hpacketodd, add_zero]

/-- Recorded two-packet values carried with concrete packets:
sign separation at `t = 14`, gap `0.05377378253`. -/
theorem concreteTwoPacket_sign_separation :
    0 < zetaPacketValue ∧ thetaPacketValue < 0 ∧
      zetaPacketValue - thetaPacketValue = 5377378253 / 100000000000 :=
  twoPacket_sign_separation

end GppECorrConcretePackets

#print axioms GppECorrConcretePackets.concretePacket_add
#print axioms GppECorrConcretePackets.concretePacket_odd_invisible
#print axioms GppECorrConcretePackets.concretePacket_cos_pos
#print axioms GppECorrConcretePackets.concretePacket_distinguishes
#print axioms GppECorrConcretePackets.concretePacket_odd_falsifier
#print axioms GppECorrConcretePackets.concreteTwoPacket_sign_separation
