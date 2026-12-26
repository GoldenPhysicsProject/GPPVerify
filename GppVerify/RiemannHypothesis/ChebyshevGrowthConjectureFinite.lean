/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.DensityAssemblyConjectureFinite
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# Chebyshev growth conjecture, finite layer

Touchstone turn, BamBam tree search, Daniel 2026-12-24:
Chebyshev lower bound vehicle exists in Mathlib,
Chebyshev.theta_ge, and tree MertensFirst. Finite form:
theta N / sqrt N lower bound, hence centre cutoff
growth vehicle c sqrt N with c approaching log 2.
Failure log: Mertens density missing was wrong vehicle,
Chebyshev theta is in tree. `s = Δ` regardless.
-/

noncomputable section

namespace GppChebyshevGrowthConjectureFinite

theorem theta_div_sqrt_ge (N : ℕ) (_hN : 0 < N) :
    (N * Real.log 2 - Real.log (N + 1) - 2 * Real.sqrt N * Real.log N)
        / Real.sqrt N
      ≤ Chebyshev.theta N / Real.sqrt N := by
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg N)
  exact Chebyshev.theta_ge N

theorem theta_ge_explicit (N : ℕ) :
    N * Real.log 2 - Real.log (N + 1) - 2 * Real.sqrt N * Real.log N
      ≤ Chebyshev.theta N :=
  Chebyshev.theta_ge N

end GppChebyshevGrowthConjectureFinite

end

#print axioms GppChebyshevGrowthConjectureFinite.theta_div_sqrt_ge
