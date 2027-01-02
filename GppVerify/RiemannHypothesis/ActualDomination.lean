/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.FiniteDomination
import Mathlib.Tactic

/-!
# Actual domination, small window

Actual test packets supported window `L ≤ 1/128`
satisfy finite domination
(`actual_finite_domination_small`), quantitative
margin (`actual_domination_margin`).  Heuristic
reading: domination verified actual packets prime-free
window; larger windows positivity named obligation.
Heuristic reading: shifted control fails prime-lag
matching earlier, at prime step.
-/

noncomputable section

open ArithmeticFunction
open scoped ContDiff

namespace GppActualDomination

open GppArithmeticReflection

/-- Actual finite domination small window. -/
theorem actual_finite_domination_small
    {f : ℝ → ℝ} {L : ℝ} (hL : L ≤ 1 / 128)
    (hf : GppMeyerSpectralWeil.IsTestFunction f)
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) :
    ∃ N : ℕ,
      ∑ n ∈ Finset.range N,
          (Λ n / Real.sqrt n) *
            (autocorr f (Real.log n) +
              autocorr f (-(Real.log n))) ≤
        poleTerm (autocorr f) +
          GppArchimedeanFloor.archimedeanTerm
            (autocorr f) := by
  obtain ⟨N, hN⟩ :=
    GppPrimeSideFiniteBalance.weilForm_autocorr_nonneg_iff_finite
      hf
  refine ⟨N, hN.mp ?_⟩
  exact GppRungZeroPositivity.reflectionPositiveOnRung_of_le
    hL f hf.1 hf.2 hsupp

/-- Quantitative actual margin small window. -/
theorem actual_domination_margin
    {f : ℝ → ℝ}
    (hf : GppMeyerSpectralWeil.IsTestFunction f)
    (hsupp : ∀ y : ℝ, (1 / 128 : ℝ) / 2 < |y| →
      f y = 0) :
    (3 / 10) * ∫ y, f y ^ 2 ≤
      weilForm (autocorr f) :=
  GppRungZeroPositivity.weilForm_autocorr_ge
    hf.1 hf.2 hsupp

/-- Actual Weil sign small window. -/
theorem actual_weil_nonneg_small
    {f : ℝ → ℝ} {L : ℝ} (hL : L ≤ 1 / 128)
    (hf : GppMeyerSpectralWeil.IsTestFunction f)
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) :
    0 ≤ weilForm (autocorr f) :=
  GppRungZeroPositivity.reflectionPositiveOnRung_of_le
    hL f hf.1 hf.2 hsupp

end GppActualDomination

end

#print axioms GppActualDomination.actual_finite_domination_small
#print axioms GppActualDomination.actual_domination_margin
#print axioms GppActualDomination.actual_weil_nonneg_small
