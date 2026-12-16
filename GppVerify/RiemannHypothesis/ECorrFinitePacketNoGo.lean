/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ECorrTwoPacketSelector
import GppVerify.RiemannHypothesis.ECorrEvenAnnihilator
import Mathlib.Tactic

/-!
# `e_corr`: two packet functionals do not select `rhoBar`

`ECorrEvenAnnihilator` showed that evenness, continuity and logarithmic growth do not select
`rhoBar` from the annihilator class (witness `rhoBar + cos`). This module shows the same for any
choice of two linear packet functionals on weights:

* `cos_mul_annihilator`: `cos (v r)` annihilates every core profile for every lag `v ≥ log 2`
  (core autocorrelations are supported in `[-L, L]` with `L < log 2`).
* `exists_remainingFreedom_even_continuous_bounded_not_ae_zero`: for every `TwoPacketSelector S`
  the remaining freedom `RemainingFreedom S` (annihilator ∩ packet kernel) contains an even,
  continuous, bounded perturbation that is not a.e. zero. The perturbation is a nonzero element of
  the kernel of the linear map from the span of `cos r, cos 2r, cos 3r` (dimension 3) to `ℝ × ℝ`
  (dimension 2); `log 2 < 1` makes the three modes annihilators.
* `exists_ecorrWeight_even_continuous_logGrowth_packetValues_eq_not_ae_rhoBar`: a weight
  `rhoBar + u` in the class with the same packet values as `rhoBar` that is not a.e. equal to it.

Scope. No choice of two linear packet functionals selects `rhoBar` inside the even, continuous,
logarithmic-growth class. Finite packet values distinguish the recorded cases and do not
trivialize the remaining freedom; the selecting data has to come from the sewing operator itself.
No zero of `ζ` is used.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing GppWindowCancellation
  GppArithmeticReflection GppPinCelestial GppECorrOperatorWeight GppECorrWeightUniqueness
  GppArchimedeanId GppECorrSewingGrowth GppECorrTwoPacketSelector

noncomputable section

namespace GppECorrFinitePacketNoGo

/-- A bounded continuous function against a core profile weight is integrable. -/
theorem integrable_bdd_mul_profile {u : ℝ → ℝ} (hu : Continuous u)
    (hb : ∃ C : ℝ, ∀ r : ℝ, |u r| ≤ C) (f : WindowCore) :
    Integrable (fun r : ℝ => u r * ‖hline f.1 r‖ ^ 2) := by
  obtain ⟨C, hC⟩ := hb
  refine Integrable.bdd_mul (c := C)
    (GppArchimedeanFrequencySplit.integrable_sq f.2.1) hu.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact hC r

/-- Core profiles have vanishing autocorrelation at every lag `v ≥ log 2`. -/
theorem autocorr_core_lag_ge (f : WindowCore) {v : ℝ} (hv : Real.log 2 ≤ v) :
    autocorr f.1 v = 0 := by
  obtain ⟨_, _, L, hL, hsupp⟩ := f.2
  unfold autocorr
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases h : L / 2 < |y|
  · simp [hsupp y h]
  · have h1 : |y| ≤ L / 2 := not_lt.mp h
    by_cases h' : L / 2 < |y - v|
    · simp [hsupp (y - v) h']
    · have h2 : |y - v| ≤ L / 2 := not_lt.mp h'
      exfalso
      have htri : v ≤ |y| + |y - v| := by
        have h3 : |y - (y - v)| ≤ |y| + |y - v| := abs_sub y (y - v)
        have h4 : y - (y - v) = v := by ring
        rw [h4] at h3
        exact le_trans (le_abs_self v) h3
      linarith

/-- **`cos (v r)` annihilates every core profile for `v ≥ log 2`.** -/
theorem cos_mul_annihilator {v : ℝ} (hv : Real.log 2 ≤ v) :
    Annihilator (fun r : ℝ => Real.cos (v * r)) := by
  intro f
  have h := autocorr_core_lag_ge f hv
  rw [GppRungOneReduction.autocorr_eq_integral_cos f.2.1 v] at h
  have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  have h0 := (mul_eq_zero.1 h).resolve_left hpi
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)) h0
  beta_reduce
  rw [mul_comm v r]
  ring

/-- The three modes `a cos r + b cos 2r + c cos 3r` as a linear map. -/
def modes : (Fin 3 → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun c := fun r => c 0 * Real.cos r + c 1 * Real.cos (2 * r) + c 2 * Real.cos (3 * r)
  map_add' c d := by
    funext r
    simp only [Pi.add_apply]
    ring
  map_smul' a c := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem modes_apply (c : Fin 3 → ℝ) (r : ℝ) :
    modes c r = c 0 * Real.cos r + c 1 * Real.cos (2 * r) + c 2 * Real.cos (3 * r) := rfl

theorem modes_even (c : Fin 3 → ℝ) (r : ℝ) : modes c (-r) = modes c r := by
  simp only [modes_apply, mul_neg, Real.cos_neg]

theorem modes_continuous (c : Fin 3 → ℝ) : Continuous (modes c) := by
  have : modes c = fun r => c 0 * Real.cos r + c 1 * Real.cos (2 * r) + c 2 * Real.cos (3 * r) := rfl
  rw [this]
  fun_prop

theorem modes_bound (c : Fin 3 → ℝ) (r : ℝ) : |modes c r| ≤ |c 0| + |c 1| + |c 2| := by
  rw [modes_apply]
  have h0 := Real.abs_cos_le_one r
  have h1 := Real.abs_cos_le_one (2 * r)
  have h2 := Real.abs_cos_le_one (3 * r)
  calc |c 0 * Real.cos r + c 1 * Real.cos (2 * r) + c 2 * Real.cos (3 * r)|
      ≤ |c 0 * Real.cos r + c 1 * Real.cos (2 * r)| + |c 2 * Real.cos (3 * r)| := abs_add_le _ _
    _ ≤ |c 0 * Real.cos r| + |c 1 * Real.cos (2 * r)| + |c 2 * Real.cos (3 * r)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ |c 0| + |c 1| + |c 2| := by
        rw [abs_mul, abs_mul, abs_mul]
        have := abs_nonneg (c 0); have := abs_nonneg (c 1); have := abs_nonneg (c 2)
        nlinarith [mul_le_mul_of_nonneg_left h0 (abs_nonneg (c 0)),
          mul_le_mul_of_nonneg_left h1 (abs_nonneg (c 1)),
          mul_le_mul_of_nonneg_left h2 (abs_nonneg (c 2))]

/-- Every mode combination is an annihilator. -/
theorem modes_annihilator (c : Fin 3 → ℝ) : Annihilator (modes c) := by
  intro f
  have hlog : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have a1 := cos_mul_annihilator (v := 1) hlog.le f
  have a2 := cos_mul_annihilator (v := 2) (by linarith) f
  have a3 := cos_mul_annihilator (v := 3) (by linarith) f
  have hint : ∀ v : ℝ, Integrable (fun r : ℝ => Real.cos (v * r) * ‖hline f.1 r‖ ^ 2) := fun v =>
    integrable_bdd_mul_profile (u := fun r => Real.cos (v * r)) (by fun_prop)
      ⟨1, fun r => Real.abs_cos_le_one _⟩ f
  have e : (fun r : ℝ => modes c r * ‖hline f.1 r‖ ^ 2) =
      fun r => c 0 * (Real.cos (1 * r) * ‖hline f.1 r‖ ^ 2) +
        c 1 * (Real.cos (2 * r) * ‖hline f.1 r‖ ^ 2) +
        c 2 * (Real.cos (3 * r) * ‖hline f.1 r‖ ^ 2) := by
    funext r
    rw [modes_apply, one_mul]
    ring
  rw [e, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
    a1, a2, a3]
  · ring
  · exact (hint 1).const_mul _
  · exact (hint 2).const_mul _
  · exact ((hint 1).const_mul _).add ((hint 2).const_mul _)
  · exact (hint 3).const_mul _

/-- **The remaining freedom of any two packet functionals is nontrivial:** it contains an even,
continuous, bounded perturbation that is not a.e. zero. -/
theorem exists_remainingFreedom_even_continuous_bounded_not_ae_zero
    (S : TwoPacketSelector) :
    ∃ u : ℝ → ℝ, RemainingFreedom S u ∧ (∀ r : ℝ, u (-r) = u r) ∧
      Continuous u ∧ (∃ C : ℝ, ∀ r : ℝ, |u r| ≤ C) ∧
      ¬ (u =ᵐ[MeasureTheory.volume] 0) := by
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ := (S.packet₁.prod S.packet₂).comp modes
  have hdim : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [Module.finrank_prod]
    simp
  have hker : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hφ : φ c = 0 := hc
  have hp1 : S.packet₁ (modes c) = 0 := by
    have := congrArg Prod.fst hφ
    simpa [φ] using this
  have hp2 : S.packet₂ (modes c) = 0 := by
    have := congrArg Prod.snd hφ
    simpa [φ] using this
  refine ⟨modes c, ⟨modes_annihilator c, hp1, hp2⟩, modes_even c, modes_continuous c,
    ⟨|c 0| + |c 1| + |c 2|, modes_bound c⟩, ?_⟩
  intro hae
  have hz : modes c = 0 :=
    (Continuous.ae_eq_iff_eq volume (modes_continuous c) continuous_const).1 hae
  have e0 : modes c 0 = 0 := by rw [hz]; rfl
  have e1 : modes c (Real.pi / 2) = 0 := by rw [hz]; rfl
  have e2 : modes c (Real.pi / 3) = 0 := by rw [hz]; rfl
  rw [modes_apply] at e0 e1 e2
  have c2pi : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring]; exact Real.cos_pi
  have c3pi : Real.cos (3 * (Real.pi / 2)) = 0 := by
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two]; simp
  have d2 : Real.cos (2 * (Real.pi / 3)) = -1 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have d3 : Real.cos (3 * (Real.pi / 3)) = -1 := by
    rw [show 3 * (Real.pi / 3) = Real.pi by ring]; exact Real.cos_pi
  simp only [Real.cos_zero, mul_zero, mul_one] at e0
  rw [Real.cos_pi_div_two, c2pi, c3pi] at e1
  rw [Real.cos_pi_div_three, d2, d3] at e2
  have hb : c 1 = 0 := by linarith
  have ha : c 0 = 0 := by linarith
  have hc' : c 2 = 0 := by linarith
  apply hc0
  funext i
  fin_cases i <;> simp [ha, hb, hc']

/-- **No two linear packet functionals select `rhoBar` in the even, continuous, logarithmic-growth
class:** a weight with the same packet values as `rhoBar` that is not a.e. equal to it. -/
theorem exists_ecorrWeight_even_continuous_logGrowth_packetValues_eq_not_ae_rhoBar
    (S : TwoPacketSelector) :
    ∃ w : ℝ → ℝ, ECorrWeight w ∧ (∀ r : ℝ, w (-r) = w r) ∧ Continuous w ∧
      (∃ C : ℝ, ∀ r : ℝ, |w r| ≤ C + Real.log (2 + |r|)) ∧
      packetValues S w = packetValues S rhoBar ∧
      ¬ (w =ᵐ[MeasureTheory.volume] rhoBar) := by
  obtain ⟨u, ⟨hann, hk1, hk2⟩, hev, hcont, hbd, hnae⟩ :=
    exists_remainingFreedom_even_continuous_bounded_not_ae_zero S
  refine ⟨fun r => rhoBar r + u r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ecorrWeight_iff_annihilator]
    · intro f
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)) (hann f)
      simp only [add_sub_cancel_left]
    · intro f
      have h1 : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
        have hh := integrable_sq_rhoBar f.2.1
        refine hh.congr (Filter.Eventually.of_forall fun r => ?_)
        ring
      refine (h1.add (integrable_bdd_mul_profile hcont hbd f)).congr
        (Filter.Eventually.of_forall fun r => ?_)
      simp only [Pi.add_apply]
      ring
  · intro r
    simp only [rhoBar_neg, hev r]
  · exact rhoBar_continuous.add hcont
  · obtain ⟨C, hC⟩ := rhoBar_log_growth
    obtain ⟨D, hD⟩ := hbd
    refine ⟨C + D, fun r => ?_⟩
    have h1 := hC r
    have h2 := hD r
    calc |rhoBar r + u r| ≤ |rhoBar r| + |u r| := abs_add_le _ _
      _ ≤ C + D + Real.log (2 + |r|) := by linarith
  · unfold packetValues
    have e : (fun r => rhoBar r + u r) = rhoBar + u := rfl
    rw [e, map_add, map_add, hk1, hk2, add_zero, add_zero]
  · intro hae
    apply hnae
    have h : (fun r => rhoBar r + u r) =ᵐ[volume] rhoBar := hae
    filter_upwards [h] with r hr
    simp only [Pi.zero_apply]
    linarith

end GppECorrFinitePacketNoGo

#print axioms GppECorrFinitePacketNoGo.integrable_bdd_mul_profile
#print axioms GppECorrFinitePacketNoGo.autocorr_core_lag_ge
#print axioms GppECorrFinitePacketNoGo.cos_mul_annihilator
#print axioms GppECorrFinitePacketNoGo.modes_annihilator
#print axioms GppECorrFinitePacketNoGo.exists_remainingFreedom_even_continuous_bounded_not_ae_zero
#print axioms GppECorrFinitePacketNoGo.exists_ecorrWeight_even_continuous_logGrowth_packetValues_eq_not_ae_rhoBar
