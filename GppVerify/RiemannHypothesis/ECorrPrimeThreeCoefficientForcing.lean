/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ECorrEnlargedWindow
import GppVerify.RiemannHypothesis.RungOneReduction

/-!
# Prime-3 coefficient forcing past `log 3`: locality, one window further

Conjecture lane (Daniel, 2026-12-24): identification is forced coefficient
by coefficient as each prime lag enters the window. In the window
`log 3 < L < log 4`, with the prime-2 coefficient fixed at its forced value
`A₂ = 2 log 2 / √2`, a weight `ρ̄ - A₂ cos (log 2 · r) - a cos (log 3 · r)`
satisfies `ECorrWeightAt L` exactly at `a = A₃ = 2 log 3 / √3`.

Cheapest falsifier: the shifted coefficient `a ≠ A₃` must fail, because the
prime-3 cosine is visible in this window (`cos_log3_not_annihilatorAt`).
Control: the next lag `cos (log 4 · r)` is still an annihilator at this
scale (`primeThree_visible_primeFour_hidden`), so the window sees exactly
the prime powers `2, 3` and no further. The shifted-coefficient control is
the `F_θ` analogue at coefficient level: moving the coefficient off the
arithmetic value breaks the identity, it does not move to a new identity.
-/

open MeasureTheory GppPacketPairing GppECorrEnlargedWindow GppArchimedeanId
  GppArithmeticReflection GppMeyerSpectralWeil GppWeilCriterion GppXiZeroCounting

open scoped ContDiff

noncomputable section

namespace GppECorrPrimeThreeForcing

/-- The forced prime-3 coefficient `A₃ = 2 log 3 / √3`. -/
def primeThreeA : ℝ := 2 * Real.log 3 / Real.sqrt 3

theorem primeThreeA_nonneg : 0 ≤ primeThreeA := by
  unfold primeThreeA
  positivity

/-- The arithmetic target below `log 4`: `ρ̄ - A₂ cos (· log 2) - A₃ cos (· log 3)`. -/
def targetThree (r : ℝ) : ℝ :=
  rhoBar r - GppRungOneReductionTwo.primeTwoCos r -
    primeThreeA * Real.cos (Real.log 3 * r)

theorem integrable_primeThreeCos_profileAt {L : ℝ} (f : WindowCoreAt L) :
    Integrable (fun r : ℝ =>
      (primeThreeA * Real.cos (Real.log 3 * r)) * ‖hline f.1 r‖ ^ 2) :=
  integrable_bdd_mul_profileAt (by fun_prop)
    ⟨primeThreeA, fun r => by
      rw [abs_mul, abs_of_nonneg primeThreeA_nonneg]
      exact mul_le_of_le_one_right primeThreeA_nonneg
        (Real.abs_cos_le_one _)⟩ f

theorem integrable_targetThree_profileAt {L : ℝ} (f : WindowCoreAt L) :
    Integrable (fun r : ℝ => targetThree r * ‖hline f.1 r‖ ^ 2) := by
  have h := (integrable_targetTwo_profileAt f).sub
    (integrable_primeThreeCos_profileAt f)
  refine h.congr (Filter.Eventually.of_forall fun r => ?_)
  simp only [Pi.sub_apply, targetThree, targetTwo]
  ring

/-- **The prime-2 and prime-3 terms, exact.** For `f` in the class at scale
`L < log 4` the zero sum of the autocorrelation is
`(1/2π) ∫ targetThree r ‖hline f r‖² dr`, from the explicit formula and the
`n = 2, 3` truncation of the prime side. -/
theorem zeroSum_autocorr_primeThree {L : ℝ} (hL4 : L < Real.log 4)
    (f : WindowCoreAt L) :
    ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f.1) ρ =
      (((1 / (2 * Real.pi)) * ∫ r : ℝ, targetThree r * ‖hline f.1 r‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hf, hk, hs⟩ := f.2
  rw [(GppExplicitFormulaAssembly.explicit_formula_zeroSum hf).2]
  unfold weilForm
  rw [poleTerm_autocorr_eq_zero hf hk,
    GppArchimedeanFrequencySplit.archimedeanTerm_autocorr_eq hf,
    GppRungOneReduction.primeSide_autocorr_eq hf
      (autocorr_hasSupportIn hs) hL4]
  congr 1
  have hrho : Integrable (fun r : ℝ => ‖hline f.1 r‖ ^ 2 * rhoBar r) :=
    (integrable_rhoBar_profileAt f).congr (Filter.Eventually.of_forall fun r => by
      simp only; ring)
  have hprime : Integrable (fun r : ℝ =>
      ‖hline f.1 r‖ ^ 2 * GppDigammaVerticalFloor.rungOnePrimeCos r) :=
    GppRungOneReduction.integrable_sq_mul_primeCos hf
  have hsplit : (∫ r : ℝ, targetThree r * ‖hline f.1 r‖ ^ 2) =
      (∫ r : ℝ, ‖hline f.1 r‖ ^ 2 * rhoBar r) -
        ∫ r : ℝ, ‖hline f.1 r‖ ^ 2 *
          GppDigammaVerticalFloor.rungOnePrimeCos r := by
    rw [← integral_sub hrho hprime]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [targetThree, GppRungOneReductionTwo.primeTwoCos,
      GppRungOneReductionTwo.primeTwoA, primeThreeA,
      GppDigammaVerticalFloor.rungOnePrimeCos]
    ring
  rw [hsplit]
  have hrho' : (rhoBar = fun r => (Complex.digamma
      (GppArchimedeanFrequencySplit.zq r)).re - Real.log Real.pi) := rfl
  simp only [rhoBar]
  ring

/-- **Exact class identification at scale `L < log 4`:** `ECorrWeightAt L w`
holds exactly when `w - targetThree` annihilates `WindowCoreAt L`. -/
theorem ecorrWeightAt_iff_annihilatorAt_three {L : ℝ} (hL4 : L < Real.log 4)
    (w : ℝ → ℝ)
    (hw : ∀ f : WindowCoreAt L, Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2)) :
    ECorrWeightAt L w ↔ AnnihilatorAt L (fun r => w r - targetThree r) := by
  have hkey : ∀ f : WindowCoreAt L,
      ((∫ r : ℝ, (w r - targetThree r) * ‖hline f.1 r‖ ^ 2) =
        (∫ r : ℝ, w r * ‖hline f.1 r‖ ^ 2) -
          ∫ r : ℝ, targetThree r * ‖hline f.1 r‖ ^ 2) := by
    intro f
    rw [← integral_sub (hw f) (integrable_targetThree_profileAt f)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    ring
  unfold ECorrWeightAt AnnihilatorAt
  constructor
  · intro h f
    have hf := h f
    rw [zeroSum_autocorr_primeThree hL4 f] at hf
    have hreal := Complex.ofReal_injective hf
    have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
    have := mul_left_cancel₀ hpi hreal
    rw [hkey f, this, sub_self]
  · intro h f
    rw [zeroSum_autocorr_primeThree hL4 f]
    have hf := h f
    rw [hkey f] at hf
    have : (∫ r : ℝ, targetThree r * ‖hline f.1 r‖ ^ 2) =
        ∫ r : ℝ, w r * ‖hline f.1 r‖ ^ 2 := by linarith
    rw [this]

theorem exists_windowCoreAt_autocorr_log3_pos {L : ℝ} (hL : Real.log 3 < L) :
    ∃ f : WindowCoreAt L, 0 < autocorr f.1 (Real.log 3) := by
  set c : ℝ := Real.log 3 / 2 with hc
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcpos : 0 < c := by positivity
  set δ : ℝ := min (c / 4) ((L - Real.log 3) / 2) with hδ
  have hδpos : 0 < δ := lt_min (by positivity) (by linarith)
  have hδ1 : δ ≤ c / 4 := min_le_left _ _
  have hδ2 : δ ≤ (L - Real.log 3) / 2 := min_le_right _ _
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hbr : b.rOut = δ := rfl
  have hb : Continuous b := b.continuous
  set κ : ℝ := Real.exp (c / 2) + Real.exp (-(c / 2)) with hκ
  set F : ℝ → ℝ := fun u => b (u - (-c)) + b (u - c) - κ * b (u - 0) with hF
  have hFsupp : ∀ y : ℝ, L / 2 < |y| → F y = 0 := by
    intro y hy
    have e1 : b (y - (-c)) = 0 := by
      apply bump_zero_of_abs_ge; rw [hbr]
      have : |y| ≤ |y - (-c)| + |c| := by
        have := abs_sub (y - (-c)) c
        rwa [show y - (-c) - c = y by ring] at this
      rw [abs_of_pos hcpos] at this
      linarith
    have e2 : b (y - c) = 0 := by
      apply bump_zero_of_abs_ge; rw [hbr]
      have : |y| ≤ |y - c| + |c| := by
        have := abs_add_le (y - c) c
        rwa [show y - c + c = y by ring] at this
      rw [abs_of_pos hcpos] at this
      linarith
    have e3 : b (y - 0) = 0 := by
      apply bump_zero_of_abs_ge; rw [hbr, sub_zero]
      linarith
    simp only [hF, e1, e2, e3]
    ring
  have hFtest : IsTestFunction F := by
    refine ⟨?_, ?_⟩
    · have hd : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
      have t1 : ContDiff ℝ ∞ (fun u : ℝ => b (u - (-c))) :=
        hd.comp (contDiff_id.sub contDiff_const)
      have t2 : ContDiff ℝ ∞ (fun u : ℝ => b (u - c)) :=
        hd.comp (contDiff_id.sub contDiff_const)
      have t3 : ContDiff ℝ ∞ (fun u : ℝ => b (u - 0)) :=
        hd.comp (contDiff_id.sub contDiff_const)
      exact (t1.add t2).sub (contDiff_const.mul t3)
    · exact HasCompactSupport.intro (isCompact_closedBall 0 (L / 2)) (fun y hy => by
        apply hFsupp
        simpa [Metric.mem_closedBall, not_le] using hy)
  have hmom : ∀ s : ℂ, (s = 1 ∨ s = 0) → spectralTransform F s = 0 := by
    intro s hs
    have hint := integrable_translate_bump b
    have hcomb := spectralTransform_comb (g₁ := fun u => b (u - (-c)))
      (g₂ := fun u => b (u - c)) (g₃ := fun u => b (u - 0)) κ s
      (hint (-c) s) (hint c s) (hint 0 s)
    have hF' : spectralTransform F s = spectralTransform (fun u => b (u - (-c)) + b (u - c) - κ * b (u - 0)) s := rfl
    rw [hF', hcomb, spectralTransform_translate b (-c) s, spectralTransform_translate b c s,
      spectralTransform_translate b 0 s]
    rcases hs with rfl | rfl
    · have e1 : Complex.exp (((1 : ℂ) - 1 / 2) * ((-c : ℝ) : ℂ)) = (Real.exp (-(c / 2)) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have e2 : Complex.exp (((1 : ℂ) - 1 / 2) * ((c : ℝ) : ℂ)) = (Real.exp (c / 2) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have e3 : Complex.exp (((1 : ℂ) - 1 / 2) * (((0 : ℝ)) : ℂ)) = 1 := by simp
      rw [e1, e2, e3, hκ]; push_cast; ring
    · have e1 : Complex.exp (((0 : ℂ) - 1 / 2) * ((-c : ℝ) : ℂ)) = (Real.exp (c / 2) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have e2 : Complex.exp (((0 : ℂ) - 1 / 2) * ((c : ℝ) : ℂ)) = (Real.exp (-(c / 2)) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have e3 : Complex.exp (((0 : ℂ) - 1 / 2) * (((0 : ℝ)) : ℂ)) = 1 := by simp
      rw [e1, e2, e3, hκ]; push_cast; ring
  refine ⟨⟨F, hFtest, ⟨hmom 1 (Or.inl rfl), hmom 0 (Or.inr rfl)⟩, hFsupp⟩, ?_⟩
  -- the only surviving term of `F y * F (y - log 2)` is `b (y - c) * b (y - c)`
  have hlog : Real.log 3 = 2 * c := by rw [hc]; ring
  have hprod : ∀ y : ℝ, F y * F (y - Real.log 3) = b (y - c) * b (y - c) := by
    intro y
    have hsep : ∀ p q : ℝ, c ≤ |p - q| → b p * b q = 0 := fun p q hpq =>
      bump_mul_eq_zero b (by rw [hbr]; linarith)
    have hAB : b (y - (-c)) * b (y - c) = 0 := hsep _ _ (by
      have : (y - (-c)) - (y - c) = 2 * c := by ring
      rw [this, abs_of_pos (by linarith)]; linarith)
    have hAD : b (y - (-c)) * b (y - Real.log 3 - c) = 0 := hsep _ _ (by
      have : (y - (-c)) - (y - Real.log 3 - c) = 4 * c := by rw [hlog]; ring
      rw [this, abs_of_pos (by linarith)]; linarith)
    have hAE : b (y - (-c)) * b (y - Real.log 3 - 0) = 0 := hsep _ _ (by
      have : (y - (-c)) - (y - Real.log 3 - 0) = 3 * c := by rw [hlog]; ring
      rw [this, abs_of_pos (by linarith)]; linarith)
    have hBD : b (y - c) * b (y - Real.log 3 - c) = 0 := hsep _ _ (by
      have : (y - c) - (y - Real.log 3 - c) = 2 * c := by rw [hlog]; ring
      rw [this, abs_of_pos (by linarith)]; linarith)
    have hBE : b (y - c) * b (y - Real.log 3 - 0) = 0 := hsep _ _ (by
      have : (y - c) - (y - Real.log 3 - 0) = c := by rw [hlog]; ring
      rw [this, abs_of_pos hcpos])
    have hCB : b (y - 0) * b (y - c) = 0 := hsep _ _ (by
      have : (y - 0) - (y - c) = c := by ring
      rw [this, abs_of_pos hcpos])
    have hCD : b (y - 0) * b (y - Real.log 3 - c) = 0 := hsep _ _ (by
      have : (y - 0) - (y - Real.log 3 - c) = 3 * c := by rw [hlog]; ring
      rw [this, abs_of_pos (by linarith)]; linarith)
    have hCE : b (y - 0) * b (y - Real.log 3 - 0) = 0 := hsep _ _ (by
      have : (y - 0) - (y - Real.log 3 - 0) = 2 * c := by rw [hlog]; ring
      rw [this, abs_of_pos (by linarith)]; linarith)
    have hshift : y - Real.log 3 - (-c) = y - c := by rw [hlog]; ring
    simp only [hF]
    rw [hshift]
    linear_combination hAB + hAD - κ * hAE + hBD - κ * hBE - κ * hCB - κ * hCD + κ ^ 2 * hCE
  show 0 < autocorr F (Real.log 3)
  unfold autocorr
  rw [integral_congr_ae (Filter.Eventually.of_forall hprod)]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := c) ?_ ?_ ?_ ?_
  · exact (hb.comp (continuous_id.sub continuous_const)).mul
      (hb.comp (continuous_id.sub continuous_const))
  · refine HasCompactSupport.mul_right ?_
    refine HasCompactSupport.intro (isCompact_closedBall c b.rOut) (fun u hu => ?_)
    have hu' : b.rOut < dist u c := by simpa [Metric.mem_closedBall, not_le] using hu
    exact bump_zero_of_abs_ge b (by rw [Real.dist_eq] at hu'; exact hu'.le)
  · exact fun y => mul_self_nonneg _
  · have h0 : b (c - c) = 1 := by
      rw [sub_self]
      exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    show b (c - c) * b (c - c) ≠ 0
    rw [h0]
    norm_num


/-- **The prime-3 mode `cos (log 3 · r)` is not an annihilator once the
window passes `log 3`.** -/
theorem cos_log3_not_annihilatorAt {L : ℝ} (hL : Real.log 3 < L) :
    ¬ AnnihilatorAt L (fun r : ℝ => Real.cos (Real.log 3 * r)) := by
  intro hann
  obtain ⟨f, hf⟩ := exists_windowCoreAt_autocorr_log3_pos hL
  have h := hann f
  rw [GppRungOneReduction.autocorr_eq_integral_cos f.2.1 (Real.log 3)] at hf
  have h2 : (∫ r : ℝ, ‖hline f.1 r‖ ^ 2 * Real.cos (r * Real.log 3)) = 0 := by
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)) h
    simp only
    rw [mul_comm (Real.log 3) r]
    ring
  rw [h2, mul_zero] at hf
  exact lt_irrefl _ hf

/-- **Prime 3 is visible and prime power 4 is not, in the window
`log 3 < L < log 4`.** -/
theorem primeThree_visible_primeFour_hidden {L : ℝ} (hL3 : Real.log 3 < L)
    (hL4 : L < Real.log 4) :
    ¬ AnnihilatorAt L (fun r : ℝ => Real.cos (Real.log 3 * r)) ∧
      AnnihilatorAt L (fun r : ℝ => Real.cos (Real.log 4 * r)) :=
  ⟨cos_log3_not_annihilatorAt hL3, cos_mul_annihilatorAt hL4⟩

/-- **Prime-3 coefficient forcing.** In `log 3 < L < log 4`, with the prime-2
coefficient at its forced value, `ECorrWeightAt L` forces the prime-3
coefficient to be exactly `A₃`. -/
theorem primeThree_coefficient_forced {L a : ℝ}
    (hL3 : Real.log 3 < L) (hL4 : L < Real.log 4)
    (hw : ECorrWeightAt L
      (fun r => rhoBar r - GppRungOneReductionTwo.primeTwoCos r -
        a * Real.cos (Real.log 3 * r))) :
    a = primeThreeA := by
  have hint : ∀ f : WindowCoreAt L,
      Integrable (fun r : ℝ =>
        (rhoBar r - GppRungOneReductionTwo.primeTwoCos r -
          a * Real.cos (Real.log 3 * r)) * ‖hline f.1 r‖ ^ 2) := by
    intro f
    have hcos : Integrable (fun r : ℝ =>
        (a * Real.cos (Real.log 3 * r)) * ‖hline f.1 r‖ ^ 2) :=
      integrable_bdd_mul_profileAt (by fun_prop)
        ⟨|a|, fun r => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg a)
            (Real.abs_cos_le_one _)⟩ f
    refine ((integrable_targetTwo_profileAt f).sub hcos).congr
      (Filter.Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply, targetTwo]
    ring
  have hann := (ecorrWeightAt_iff_annihilatorAt_three hL4 _ hint).1 hw
  by_contra hne
  apply cos_log3_not_annihilatorAt hL3
  intro f
  have h := hann f
  have hfac : (∫ r : ℝ,
      ((rhoBar r - GppRungOneReductionTwo.primeTwoCos r -
          a * Real.cos (Real.log 3 * r)) - targetThree r) *
        ‖hline f.1 r‖ ^ 2) =
      (primeThreeA - a) *
        ∫ r : ℝ, Real.cos (Real.log 3 * r) * ‖hline f.1 r‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [targetThree]
    ring
  rw [hfac] at h
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (Ne.symm hne))

/-- **The shifted coefficient fails** (the falsifier / control). -/
theorem shifted_primeThree_coefficient_fails {L a : ℝ}
    (hL3 : Real.log 3 < L) (hL4 : L < Real.log 4)
    (hne : a ≠ primeThreeA) :
    ¬ ECorrWeightAt L
      (fun r => rhoBar r - GppRungOneReductionTwo.primeTwoCos r -
        a * Real.cos (Real.log 3 * r)) :=
  fun hw => hne (primeThree_coefficient_forced hL3 hL4 hw)

end GppECorrPrimeThreeForcing

end

#print axioms GppECorrPrimeThreeForcing.zeroSum_autocorr_primeThree
#print axioms GppECorrPrimeThreeForcing.ecorrWeightAt_iff_annihilatorAt_three
#print axioms GppECorrPrimeThreeForcing.exists_windowCoreAt_autocorr_log3_pos
#print axioms GppECorrPrimeThreeForcing.cos_log3_not_annihilatorAt
#print axioms GppECorrPrimeThreeForcing.primeThree_visible_primeFour_hidden
#print axioms GppECorrPrimeThreeForcing.primeThree_coefficient_forced
#print axioms GppECorrPrimeThreeForcing.shifted_primeThree_coefficient_fails
