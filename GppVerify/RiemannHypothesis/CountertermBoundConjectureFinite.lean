/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.CountertermReturnConjectureFinite
import Mathlib.Tactic

/-!
# Counterterm bound conjecture, finite layer

BamBam/Touchstone turn loop, Daniel 2026-12-24. If the
counterterm locus is sigma = 1/2 + C / (2L) with |C| <= K
and L > 0, then |sigma - 1/2| <= K / (2L). Bounded
counterterm, growing prime weight: locus forced to equator.
Unbounded C proportional to L is the F-theta escape.
`s = Δ` regardless; mechanism layer, finite form.
-/

noncomputable section

namespace GppCountertermBoundConjectureFinite

theorem counterterm_bound {L C K σ : ℝ} (hL : 0 < L)
    (hC : |C| ≤ K) (hσ : σ = 1 / 2 + C / (2 * L)) :
    |σ - 1 / 2| ≤ K / (2 * L) := by
  rw [hσ]
  have h1 : (1 / 2 + C / (2 * L)) - 1 / 2 = C / (2 * L) := by ring
  rw [h1, abs_div]
  have h2 : |(2 : ℝ) * L| = 2 * L := by
    rw [abs_of_pos]
    positivity
  rw [h2]
  exact div_le_div_of_nonneg_right hC (by positivity : (0:ℝ) ≤ 2 * L)

theorem counterterm_escape (θ L : ℝ) :
    (1 : ℝ) / 2 + (2 * θ * L) / (2 * L) = 1 / 2 + θ ∨ L = 0 := by
  by_cases hL : L = 0
  · exact Or.inr hL
  · left
    field_simp
    ring

end GppCountertermBoundConjectureFinite

end

#print axioms GppCountertermBoundConjectureFinite.counterterm_bound
