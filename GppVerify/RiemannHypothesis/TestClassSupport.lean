/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.CompactSupportSamples
import GppVerify.RiemannHypothesis.MeyerSpectralWeil
import Mathlib.Tactic

/-!
# Test class support bound

Compactly supported function vanishes outside some
`[-R, R]` (`exists_support_bound`), hence test class
function does (`test_function_support_bound`) and its
bare prime terms summable
(`test_function_prime_term_summable`).  Heuristic
reading: actual test class supplies compact support
bare weight needs; positivity remains named obligation.
Heuristic reading: shifted control fails prime-lag
matching earlier, at prime step.
-/

noncomputable section

open scoped ContDiff

namespace GppTestClassSupport

/-- Compact support gives absolute support bound. -/
theorem exists_support_bound {g : ℝ → ℝ}
    (hg : HasCompactSupport g) :
    ∃ R : ℝ, ∀ x : ℝ, R < |x| → g x = 0 := by
  obtain ⟨R, hR⟩ :=
    hg.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨R, fun x hx => ?_⟩
  by_contra hne
  have hxsupp : x ∈ tsupport g :=
    subset_tsupport (f := g) (Function.mem_support.mpr hne)
  have hxball := hR hxsupp
  simp only [Metric.mem_closedBall, dist_zero_right,
    Real.norm_eq_abs] at hxball
  linarith

/-- Test class function has support bound. -/
theorem test_function_support_bound {g : ℝ → ℝ}
    (hg : GppMeyerSpectralWeil.IsTestFunction g) :
    ∃ R : ℝ, ∀ x : ℝ, R < |x| → g x = 0 :=
  exists_support_bound hg.2

/-- Test class bare prime terms summable. -/
theorem test_function_prime_term_summable {g : ℝ → ℝ}
    (hg : GppMeyerSpectralWeil.IsTestFunction g) :
    Summable fun p : Nat.Primes =>
      (Real.log p / Real.sqrt p) *
        (g (Real.log p) + g (-(Real.log p))) := by
  obtain ⟨R, hR⟩ := test_function_support_bound hg
  exact GppCompactSupportSamples.compact_support_prime_term_summable
    g
    (fun x hx => hR x (lt_of_lt_of_le hx (le_abs_self x)))
    (fun x hx => hR x (lt_abs.mpr (Or.inr (by linarith))))

end GppTestClassSupport

end

#print axioms GppTestClassSupport.exists_support_bound
#print axioms GppTestClassSupport.test_function_support_bound
#print axioms GppTestClassSupport.test_function_prime_term_summable
