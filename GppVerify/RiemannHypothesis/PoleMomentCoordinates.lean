/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PacketPairingWeilForm
import Mathlib.Tactic

/-!
# Pole moment coordinates: the Schur sign lives on `(m1, m0)`

Daniel's order (2026-12-29): figure out `e_corr`. The quotient Schur
value depends only on the coset modulo the pole-killed class; this
module makes the coset coordinates explicit and real:

* `moment1 f = ∫ f e^{u/2}`, `moment0 f = ∫ f e^{-u/2}` are the real
  pole moments: `spectralTransform f 1 = (moment1 f : ℂ)` and
  `spectralTransform f 0 = (moment0 f : ℂ)`, so `PoleKilled f` is
  exactly `moment1 f = 0 ∧ moment0 f = 0`.
* `poleTerm_autocorr_real`: `poleTerm (autocorr f) = 2 * moment1 f *
  moment0 f`, hence the Weil value splits as
  `2 m1 m0 + archimedeanTerm - primeSide` on autocorrelations.
* `moment_surjective`: every coordinate pair `(y1, y0)` is realized by
  a test function — a bump (both moments positive) and its translate by
  `1` (moments scaled by `e^{1/2}`, `e^{-1/2}`) span the coordinate
  plane, determinant `m1 m0 (e^{-1/2} - e^{1/2}) ≠ 0`.
* `exists_vacuum_basis`: test functions with coordinates `(1, 0)` and
  `(0, 1)` exist, so the $2 \times 2$ Schur sign matrix sits on pole
  coordinates, not on an abstract complement.

The obligations themselves — resolvent attainment inside the test class
and the sign of the corrected values, whose entries are prime/archimedean
computations — are not asserted here.
-/

open MeasureTheory GppArithmeticReflection GppMeyerSpectralWeil GppPacketPairing
open scoped ContDiff

noncomputable section

namespace GppPoleMoments

/-- The first real pole moment, `∫ f e^{u/2}`. -/
noncomputable def moment1 (f : ℝ → ℝ) : ℝ := ∫ u : ℝ, f u * Real.exp (u / 2)

/-- The second real pole moment, `∫ f e^{-u/2}`. -/
noncomputable def moment0 (f : ℝ → ℝ) : ℝ := ∫ u : ℝ, f u * Real.exp (-u / 2)

theorem spectralTransform_one (f : ℝ → ℝ) :
    spectralTransform f 1 = (moment1 f : ℂ) := by
  unfold spectralTransform moment1
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [show ((1 : ℂ) - 1 / 2) * (u : ℂ) = ((u / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  push_cast
  ring

theorem spectralTransform_zero (f : ℝ → ℝ) :
    spectralTransform f 0 = (moment0 f : ℂ) := by
  unfold spectralTransform moment0
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [show ((0 : ℂ) - 1 / 2) * (u : ℂ) = ((-u / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  push_cast
  ring

/-- Pole-killed is exactly both real moments vanishing. -/
theorem poleKilled_iff_moments (f : ℝ → ℝ) :
    PoleKilled f ↔ moment1 f = 0 ∧ moment0 f = 0 := by
  unfold PoleKilled
  rw [spectralTransform_one, spectralTransform_zero]
  simp

/-- **The pole term in real coordinates.** -/
theorem poleTerm_autocorr_real {f : ℝ → ℝ} (hf : IsTestFunction f) :
    poleTerm (autocorr f) = 2 * moment1 f * moment0 f := by
  have h := poleTerm_autocorr hf
  rw [spectralTransform_one, spectralTransform_zero] at h
  have h' : ((poleTerm (autocorr f) : ℝ) : ℂ)
      = ((2 * moment1 f * moment0 f : ℝ) : ℂ) := by
    rw [h]; push_cast; ring
  exact_mod_cast h'

/-- **The Weil value split in pole coordinates.** -/
theorem weilForm_autocorr_eq {f : ℝ → ℝ} (hf : IsTestFunction f) :
    weilForm (autocorr f)
      = 2 * moment1 f * moment0 f + GppArchimedeanFloor.archimedeanTerm (autocorr f)
        - GppWeilLadder.primeSide (autocorr f) := by
  unfold weilForm
  rw [poleTerm_autocorr_real hf]

theorem integrable_moment1 {f : ℝ → ℝ} (hf : IsTestFunction f) :
    Integrable fun u : ℝ => f u * Real.exp (u / 2) :=
  (hf.1.continuous.mul (Real.continuous_exp.comp (continuous_id.div_const 2)))
    |>.integrable_of_hasCompactSupport hf.2.mul_right

theorem integrable_moment0 {f : ℝ → ℝ} (hf : IsTestFunction f) :
    Integrable fun u : ℝ => f u * Real.exp (-u / 2) :=
  (hf.1.continuous.mul (Real.continuous_exp.comp (continuous_neg.div_const 2)))
    |>.integrable_of_hasCompactSupport hf.2.mul_right

theorem moment1_add {f g : ℝ → ℝ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    moment1 (f + g) = moment1 f + moment1 g := by
  unfold moment1
  rw [← integral_add (integrable_moment1 hf) (integrable_moment1 hg)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply]; ring

theorem moment0_add {f g : ℝ → ℝ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    moment0 (f + g) = moment0 f + moment0 g := by
  unfold moment0
  rw [← integral_add (integrable_moment0 hf) (integrable_moment0 hg)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply]; ring

theorem moment1_smul (c : ℝ) (f : ℝ → ℝ) : moment1 (c • f) = c * moment1 f := by
  unfold moment1
  rw [← integral_const_mul c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem moment0_smul (c : ℝ) (f : ℝ → ℝ) : moment0 (c • f) = c * moment0 f := by
  unfold moment0
  rw [← integral_const_mul c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The standard bump: plateau `1`, support radius `2`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

theorem bump_isTestFunction : IsTestFunction (bump : ℝ → ℝ) :=
  ⟨bump.contDiff, bump.hasCompactSupport⟩

theorem moment1_bump_pos : 0 < moment1 (bump : ℝ → ℝ) := by
  unfold moment1
  have hcont : Continuous fun u : ℝ => (bump : ℝ → ℝ) u * Real.exp (u / 2) :=
    bump.continuous.mul (Real.continuous_exp.comp (continuous_id.div_const 2))
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    bump.hasCompactSupport.mul_right
    (fun u => mul_nonneg bump.nonneg (Real.exp_pos _).le) ?_
  rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by simp [bump]))]
  simp

theorem moment0_bump_pos : 0 < moment0 (bump : ℝ → ℝ) := by
  unfold moment0
  have hcont : Continuous fun u : ℝ => (bump : ℝ → ℝ) u * Real.exp (-u / 2) :=
    bump.continuous.mul (Real.continuous_exp.comp (continuous_neg.div_const 2))
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    bump.hasCompactSupport.mul_right
    (fun u => mul_nonneg bump.nonneg (Real.exp_pos _).le) ?_
  rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by simp [bump]))]
  simp

/-- The bump translated by `1`. -/
noncomputable def bumpShift : ℝ → ℝ := fun u => (bump : ℝ → ℝ) (u - 1)

theorem bumpShift_isTestFunction : IsTestFunction bumpShift := by
  refine ⟨bump.contDiff.comp (contDiff_id.sub contDiff_const), ?_⟩
  exact bump.hasCompactSupport.comp_homeomorph (Homeomorph.subRight 1)

theorem moment1_bumpShift :
    moment1 bumpShift = Real.exp (1 / 2) * moment1 (bump : ℝ → ℝ) := by
  unfold moment1 bumpShift
  have h1 : (∫ u : ℝ, (bump : ℝ → ℝ) (u - 1) * Real.exp (u / 2))
      = ∫ v : ℝ, (bump : ℝ → ℝ) v * Real.exp ((v + 1) / 2) := by
    have h := integral_sub_right_eq_self (μ := MeasureTheory.volume)
      (fun v : ℝ => (bump : ℝ → ℝ) v * Real.exp ((v + 1) / 2)) 1
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    ring_nf
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [show (v + 1) / 2 = 1 / 2 + v / 2 by ring, Real.exp_add]
  ring

theorem moment0_bumpShift :
    moment0 bumpShift = Real.exp (-1 / 2) * moment0 (bump : ℝ → ℝ) := by
  unfold moment0 bumpShift
  have h1 : (∫ u : ℝ, (bump : ℝ → ℝ) (u - 1) * Real.exp (-u / 2))
      = ∫ v : ℝ, (bump : ℝ → ℝ) v * Real.exp (-(v + 1) / 2) := by
    have h := integral_sub_right_eq_self (μ := MeasureTheory.volume)
      (fun v : ℝ => (bump : ℝ → ℝ) v * Real.exp (-(v + 1) / 2)) 1
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    ring_nf
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [show -(v + 1) / 2 = -1 / 2 + -v / 2 by ring, Real.exp_add]
  ring

/-- **The moment map is surjective**: every pole coordinate pair is
realized by a test function. -/
theorem moment_surjective (y1 y0 : ℝ) :
    ∃ f : ℝ → ℝ, IsTestFunction f ∧ moment1 f = y1 ∧ moment0 f = y0 := by
  set A := moment1 (bump : ℝ → ℝ) with hAdef
  set C := moment0 (bump : ℝ → ℝ) with hCdef
  have hA : A ≠ 0 := ne_of_gt moment1_bump_pos
  have hC : C ≠ 0 := ne_of_gt moment0_bump_pos
  have hdet : Real.exp (1 / 2) - Real.exp (-1 / 2) ≠ 0 := by
    have hlt : Real.exp (-1 / 2) < Real.exp (1 / 2) :=
      Real.exp_lt_exp.mpr (by norm_num)
    exact sub_ne_zero.mpr (ne_of_gt hlt)
  set β := (y1 / A - y0 / C) / (Real.exp (1 / 2) - Real.exp (-1 / 2)) with hβdef
  set α := y1 / A - β * Real.exp (1 / 2) with hαdef
  have hbα : IsTestFunction (α • (bump : ℝ → ℝ)) :=
    ⟨bump.contDiff.const_smul α, bump.hasCompactSupport.smul_left⟩
  have hbβ : IsTestFunction (β • bumpShift) :=
    ⟨bumpShift_isTestFunction.1.const_smul β,
      bumpShift_isTestFunction.2.smul_left⟩
  refine ⟨α • (bump : ℝ → ℝ) + β • bumpShift,
    ⟨hbα.1.add hbβ.1, hbα.2.add hbβ.2⟩, ?_, ?_⟩
  · rw [moment1_add hbα hbβ, moment1_smul, moment1_smul, moment1_bumpShift,
      hαdef, hβdef, ← hAdef]
    field_simp
    ring
  · rw [moment0_add hbα hbβ, moment0_smul, moment0_smul, moment0_bumpShift,
      hαdef, hβdef, ← hCdef]
    have hβ : β * (Real.exp (1 / 2) - Real.exp (-1 / 2)) = y1 / A - y0 / C := by
      rw [hβdef]
      exact div_mul_cancel₀ _ hdet
    have hcalc : α * C + β * (Real.exp (-1 / 2) * C)
        = (y1 / A) * C - (β * (Real.exp (1 / 2) - Real.exp (-1 / 2))) * C := by
      rw [hαdef]; ring
    rw [hcalc, hβ]
    field_simp [hA, hC]
    ring

/-- **Vacuum basis in pole coordinates.** -/
theorem exists_vacuum_basis :
    ∃ e1 e0 : ℝ → ℝ, IsTestFunction e1 ∧ IsTestFunction e0 ∧
      moment1 e1 = 1 ∧ moment0 e1 = 0 ∧ moment1 e0 = 0 ∧ moment0 e0 = 1 := by
  obtain ⟨e1, h1, hm1, hm0⟩ := moment_surjective 1 0
  obtain ⟨e0, h0, hn1, hn0⟩ := moment_surjective 0 1
  exact ⟨e1, e0, h1, h0, hm1, hm0, hn1, hn0⟩

end GppPoleMoments

end

#print axioms GppPoleMoments.poleTerm_autocorr_real
#print axioms GppPoleMoments.moment_surjective
#print axioms GppPoleMoments.exists_vacuum_basis
