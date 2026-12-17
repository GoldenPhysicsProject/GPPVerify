/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ECorrEnlargedWindow

/-!
# Prime-2 coefficient forcing past `log 2`

In the window `log 2 < L < log 3`, a weight of the form
`ρ̄ - a cos (log 2 · r)` satisfies `ECorrWeightAt L` exactly at
`a = A₂`. The shifted coefficient is the control: it fails because
the prime-2 cosine is visible in this window. Identification is
forced coefficient by coefficient as each prime lag enters; the
remaining freedom is exactly the annihilator at that scale.
-/

open MeasureTheory GppPacketPairing GppECorrEnlargedWindow GppArchimedeanId

namespace GppECorrPrimeTwoForcing

theorem primeTwo_coefficient_forced {L a : ℝ}
    (hL2 : Real.log 2 < L) (hL3 : L < Real.log 3)
    (hw : ECorrWeightAt L
      (fun r => rhoBar r - a * Real.cos (Real.log 2 * r))) :
    a = GppRungOneReductionTwo.primeTwoA := by
  have hint : ∀ f : WindowCoreAt L,
      Integrable (fun r : ℝ =>
        (rhoBar r - a * Real.cos (Real.log 2 * r)) *
          ‖hline f.1 r‖ ^ 2) := by
    intro f
    have hcos : Integrable (fun r : ℝ =>
        (a * Real.cos (Real.log 2 * r)) * ‖hline f.1 r‖ ^ 2) :=
      integrable_bdd_mul_profileAt (by fun_prop)
        ⟨|a|, fun r => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg a)
            (Real.abs_cos_le_one _)⟩ f
    refine ((integrable_rhoBar_profileAt f).sub hcos).congr
      (Filter.Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply]
    ring
  have hann := (ecorrWeightAt_iff_annihilatorAt hL3 _ hint).1 hw
  by_contra hne
  apply cos_log2_not_annihilatorAt hL2
  intro f
  have h := hann f
  have hfac : (∫ r : ℝ,
      ((rhoBar r - a * Real.cos (Real.log 2 * r)) - targetTwo r) *
        ‖hline f.1 r‖ ^ 2) =
      (GppRungOneReductionTwo.primeTwoA - a) *
        ∫ r : ℝ, Real.cos (Real.log 2 * r) * ‖hline f.1 r‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [targetTwo, GppRungOneReductionTwo.primeTwoCos,
      mul_comm r (Real.log 2)]
    ring
  rw [hfac] at h
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (Ne.symm hne))

theorem shifted_coefficient_fails {L a : ℝ}
    (hL2 : Real.log 2 < L) (hL3 : L < Real.log 3)
    (hne : a ≠ GppRungOneReductionTwo.primeTwoA) :
    ¬ ECorrWeightAt L
      (fun r => rhoBar r - a * Real.cos (Real.log 2 * r)) :=
  fun hw => hne (primeTwo_coefficient_forced hL2 hL3 hw)

theorem primeTwo_mode_not_all_window :
    ¬ ∀ L : ℝ, AnnihilatorAt L
      (fun r : ℝ => Real.cos (Real.log 2 * r)) := by
  intro h
  exact cos_log2_not_annihilatorAt
    (show Real.log 2 < Real.log 2 + 1 by linarith) (h _)

end GppECorrPrimeTwoForcing

#print axioms GppECorrPrimeTwoForcing.primeTwo_coefficient_forced
#print axioms GppECorrPrimeTwoForcing.shifted_coefficient_fails
#print axioms GppECorrPrimeTwoForcing.primeTwo_mode_not_all_window
