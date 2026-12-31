/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.InfSchurReduction
import Mathlib.Tactic

/-!
# Approximate resolvent limit

Literal scope: real sequence `a n ≥ 0` converging to `L`
gives `0 ≤ L`; constant sequence instance.
-/

open Filter Topology

namespace GppApproxResolvent

/-- Nonnegativity passes to the limit. -/
theorem limit_nonneg {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hlim : Tendsto a atTop (nhds L)) :
    0 ≤ L :=
  le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.Eventually.of_forall ha)

/-- Constant sequence limit. -/
theorem const_limit (c : ℝ) :
    Tendsto (fun _n : ℕ => c) atTop (nhds c) :=
  tendsto_const_nhds

/-- Approximate corrected energies: each nonneg, limit
nonneg. -/
theorem corrected_limit_nonneg {E : Type*} [AddCommGroup E]
    [Module ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : E)
    (k : ℕ → E) {L : ℝ}
    (hQ : ∀ n, 0 ≤ GppInfSchur.Q B (v + k n))
    (hlim : Tendsto (fun n => GppInfSchur.Q B (v + k n))
      atTop (nhds L)) : 0 ≤ L :=
  limit_nonneg hQ hlim

end GppApproxResolvent

#print axioms GppApproxResolvent.limit_nonneg
#print axioms GppApproxResolvent.corrected_limit_nonneg
