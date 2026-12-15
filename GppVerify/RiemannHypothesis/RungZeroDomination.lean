/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.RungZeroWide
import Mathlib.Tactic

/-!
# Rung-0 domination with the prime sum included

Below `log 2` no prime is visible and positivity is unconditional
on the proved window `L ≤ 1/8`
(`GppRungZeroWide.reflectionPositiveOnRung_of_le_one_div_eight`),
pole and gamma dominating with margin `1/20 · ∫ f²`.

The first rung where a prime enters is `L < log 3`: the prime side
is the single `n = 2` term. Positivity there is exactly the finite
domination inequality with the prime sum included and pole+gamma
separate (`rungTwo_positivity_iff_domination`):

  `(log 2 / √2) · (autocorr f (log 2) + autocorr f (-log 2))
     ≤ poleTerm (autocorr f) + archimedeanTerm (autocorr f)`.

No unconditional proof of that inequality is claimed here; the
statement is pinned in exact form so the investigation has a
definite target, with the proved prime-free window as its base.
-/

open GppArithmeticReflection GppArchimedeanFloor

namespace GppRungZeroDomination

/-- The prime-free window: unconditional positivity for `L ≤ 1/8`,
pole and gamma dominating, no prime visible. -/
theorem rungZero_unconditional {L : ℝ} (hL : L ≤ 1 / 8) :
    ReflectionPositiveOnRung L :=
  GppRungZeroWide.reflectionPositiveOnRung_of_le_one_div_eight hL

/-- **First prime rung, exact domination form.** For `f` supported
in `|y| ≤ L/2` with `L < log 3`, Weil positivity is exactly the
single prime term at `n = 2` dominated by pole plus gamma. -/
theorem rungTwo_positivity_iff_domination {f : ℝ → ℝ} {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) (hL : L < Real.log 3) :
    0 ≤ weilForm (autocorr f) ↔
      (Real.log 2 / Real.sqrt 2) *
          (autocorr f (Real.log 2) + autocorr f (-(Real.log 2))) ≤
        poleTerm (autocorr f) + archimedeanTerm (autocorr f) := by
  have h := rung_positivity_iff_domination hsupp (N := 2) (by
    have : Real.log ((2 : ℕ) + 1) = Real.log 3 := by norm_num
    rwa [this])
  rw [h]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]

end GppRungZeroDomination

#print axioms GppRungZeroDomination.rungZero_unconditional
#print axioms GppRungZeroDomination.rungTwo_positivity_iff_domination
