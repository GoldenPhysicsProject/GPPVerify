/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.LogLowerBound
import Mathlib.Tactic

/-!
# Sup-norm impossibility under prime product lower bound

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. The weighted sup-norm contraction route needs a tail
weight bound (`TailWeightBound`), whose lag-`2` clause requires
summability of `w (k+2) * w (2(k+2))`. Any nonnegative weights with a
prime product lower bound `c / p ≤ w p * w (2p)`, `c > 0`, admit no
tail weight bound at any bound constant
(`no_tailWeightBound_of_prime_lower`), hence no weight system
(`no_weightSystem_of_prime_lower`). The log profile supplies the
prime product lower bound under its stated factor-count hypotheses,
heuristic reading with `Ω` as total prime factor count, and its tail
diverges for every fixed damping at that scope. Exact scope: prime
lower bound alone, without control at `2p`, does not give
impossibility; damping composites is a possible escape in principle,
and whether a different norm succeeds is heuristic scope, named
obligation. The shifted control fails prime-lag matching earlier.
-/

noncomputable section

namespace GppSupNormImpossibility

open GppWeightsExistence GppPrimeSizeInput

/-- Prime product lower bound kills every tail weight bound. -/
theorem no_tailWeightBound_of_prime_lower {w : ℕ → ℝ} {c bound : ℝ}
    (hc : 0 < c) (hw : ∀ n, 0 ≤ w n)
    (hlower : ∀ p : ℕ, p.Prime → c / p ≤ w p * w (2 * p)) :
    ¬ TailWeightBound w bound := by
  intro htail
  exact not_summable_tail_of_prime_lower hc hw hlower (htail 2 one_lt_two).1

/-- Prime product lower bound kills every weight system. -/
theorem no_weightSystem_of_prime_lower {w : ℕ → ℝ} {c M bound : ℝ}
    {primeSize : ℕ → ℝ}
    (hc : 0 < c)
    (hlower : ∀ p : ℕ, p.Prime → c / p ≤ w p * w (2 * p)) :
    ¬ WeightSystem w M bound primeSize := by
  intro hsys
  exact no_tailWeightBound_of_prime_lower hc
    (fun n => (hsys.1 n).le) hlower hsys.2.2.2.1

end GppSupNormImpossibility

end

#print axioms GppSupNormImpossibility.no_tailWeightBound_of_prime_lower
#print axioms GppSupNormImpossibility.no_weightSystem_of_prime_lower
