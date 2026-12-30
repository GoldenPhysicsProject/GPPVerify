/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.IncrementBound
import Mathlib.Tactic

/-!
# Weight lower bound form

Logarithmic weight dominates reciprocal weight on shells above
three (`inv_le_log_of_ge_three`), so a weight at least
logarithmic there satisfies shell lower bound form needed for
increment bound (`log_weight_shell_lower`).  Heuristic reading:
archimedean weight grows logarithmically in frequency, hence
dominates reciprocal shell bound at large frequency; verifying
logarithmic lower bound for actual archimedean weight, including
its negative near-zero region, is named obligation.  Heuristic
reading: shifted control fails prime-lag matching earlier, at
prime step.
-/

noncomputable section

namespace GppWeightLowerBound

/-- Reciprocal at most logarithm above three. -/
theorem inv_le_log_of_ge_three {t : ℝ} (ht : 3 ≤ t) :
    1 / t ≤ Real.log t := by
  have htpos : 0 < t := by linarith
  have h1 : 1 / t ≤ 1 / 3 := by
    apply one_div_le_one_div_of_le (by norm_num) ht
  have h2 : (1 : ℝ) / 3 ≤ 1 := by norm_num
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    linarith
  have h4 : Real.log 3 ≤ Real.log t :=
    Real.log_le_log (by norm_num) ht
  linarith

/-- Logarithmic weight satisfies reciprocal shell bound. -/
theorem log_weight_shell_lower
    (w : ℝ → ℝ) {a b : ℝ} (ha : 3 ≤ a)
    (hw : ∀ t ∈ Set.Icc a b, Real.log t ≤ w t) :
    ∀ t ∈ Set.Icc a b, 1 / t ≤ w t := by
  intro t ht
  exact le_trans (inv_le_log_of_ge_three (le_trans ha ht.1)) (hw t ht)

end GppWeightLowerBound

end

#print axioms GppWeightLowerBound.inv_le_log_of_ge_three
#print axioms GppWeightLowerBound.log_weight_shell_lower
