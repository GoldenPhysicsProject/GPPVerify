/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.LargerWindow
import GppVerify.RiemannHypothesis.WindowBL036
import Mathlib.Tactic

/-!
# Prime-two domination, first prime window

Actual packets window `L ≤ 18/25` satisfy prime-two
domination (`prime2_domination_window`), Weil sign
(`prime2_weil_nonneg_window`).  Heuristic reading:
domination verified first prime-visible window;
windows beyond positivity named obligation.
Heuristic reading: shifted control fails prime-lag
matching earlier, at prime step.
-/

noncomputable section

open scoped ContDiff

namespace GppPrime2Domination

open GppArithmeticReflection

/-- Window bound below log three. -/
theorem window_lt_log_three :
    (18 / 25 : ℝ) < Real.log 3 := by
  have h1 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9])
  linarith

/-- Prime-two domination first prime window. -/
theorem prime2_domination_window
    {f : ℝ → ℝ} {L : ℝ} (hL : L ≤ 18 / 25)
    (hf : GppMeyerSpectralWeil.IsTestFunction f)
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) :
    GppLargerWindow.primeTwoTerm f ≤
      poleTerm (autocorr f) +
        GppArchimedeanFloor.archimedeanTerm
          (autocorr f) := by
  have hsupp' : ∀ y : ℝ, (18 / 25 : ℝ) / 2 < |y| →
      f y = 0 :=
    fun y hy => hsupp y (lt_of_le_of_lt
      (by linarith) hy)
  have hweil : 0 ≤ weilForm (autocorr f) :=
    GppWindowBL036.weilForm_autocorr_nonneg_l036_unconditional
      hf (fun x hx => hsupp' x (by linarith))
  exact (GppLargerWindow.weil_larger_window_nonneg_iff
    hsupp' (lt_of_le_of_lt le_rfl
      window_lt_log_three)).mp hweil

/-- Weil sign first prime window. -/
theorem prime2_weil_nonneg_window
    {f : ℝ → ℝ} {L : ℝ} (hL : L ≤ 18 / 25)
    (hf : GppMeyerSpectralWeil.IsTestFunction f)
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) :
    0 ≤ weilForm (autocorr f) := by
  have hsupp' : ∀ y : ℝ, (18 / 25 : ℝ) / 2 < |y| →
      f y = 0 :=
    fun y hy => hsupp y (lt_of_le_of_lt
      (by linarith) hy)
  exact GppWindowBL036.weilForm_autocorr_nonneg_l036_unconditional
    hf (fun x hx => hsupp' x (by linarith))

/-- Prime-two term dominated peak window. -/
theorem prime2_domination_peak_window
    {f : ℝ → ℝ} {L : ℝ} (hL : L ≤ 18 / 25)
    (hf : GppMeyerSpectralWeil.IsTestFunction f)
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) :
    GppLargerWindow.primeTwoTerm f ≤
      poleTerm (autocorr f) +
        GppArchimedeanFloor.archimedeanTerm
          (autocorr f) ∧
    GppLargerWindow.primeTwoTerm f ≤
      (Real.log 2 / Real.sqrt 2) *
        (2 * autocorr f 0) :=
  ⟨prime2_domination_window hL hf hsupp,
    GppLargerWindow.primeTwoTerm_le_peak hf⟩

end GppPrime2Domination

end

#print axioms GppPrime2Domination.window_lt_log_three
#print axioms GppPrime2Domination.prime2_domination_window
#print axioms GppPrime2Domination.prime2_weil_nonneg_window
#print axioms GppPrime2Domination.prime2_domination_peak_window
