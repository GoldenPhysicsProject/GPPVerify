/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.FiniteShellPiece
import Mathlib.Tactic

/-!
# Density bound identification

Weight at least reciprocal and density at least constant on a
shell give weighted integral at least constant times
logarithmic shell ratio (`density_shell_lower`), by pointwise
product bound and shell integral bound.  Heuristic reading:
archimedean diagonal is weight integral against packet density,
so density lower bound on shells identifies diagonal growth;
verifying density bound for actual packets and identification
of diagonal with weighted integral are named obligations.
Heuristic reading: shifted control fails prime-lag matching
earlier, at prime step.
-/

noncomputable section

namespace GppDensityBound

open MeasureTheory intervalIntegral

/-- Density and weight bounds give log shell lower bound. -/
theorem density_shell_lower
    (w d : ℝ → ℝ) {m a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hm : 0 ≤ m)
    (hw : ∀ t ∈ Set.Icc a b, 1 / t ≤ w t)
    (hd : ∀ t ∈ Set.Icc a b, m ≤ d t)
    (hwd : IntervalIntegrable (fun t => w t * d t)
      MeasureTheory.volume a b) :
    m * (Real.log b - Real.log a) ≤ ∫ t in a..b, w t * d t := by
  have hpoint : ∀ t ∈ Set.Icc a b, m / t ≤ w t * d t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have hwt := hw t ht
    have hdt := hd t ht
    have hwpos : 0 ≤ w t := le_trans (by positivity) hwt
    calc m / t = (1 / t) * m := by ring
      _ ≤ w t * d t :=
        mul_le_mul hwt hdt hm hwpos
  exact GppIncrementBound.shell_integral_lower
    (fun t => w t * d t) ha hab hpoint hwd

end GppDensityBound

end

#print axioms GppDensityBound.density_shell_lower
