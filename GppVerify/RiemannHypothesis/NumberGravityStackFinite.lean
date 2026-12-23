/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.InfinitySpaceStackFinite
import Mathlib.Tactic

/-!
# Number gravity stack, finite layer

`s = Δ` regardless; mechanism layer. Number gravity:
primes sources, zeros graviton scaling modes. Finite
form: source total positive, mode weight.
-/

noncomputable section

namespace GppNumberGravityStackFinite

open Finset in
theorem source_total_nonneg {S : Finset ℝ} {f : ℝ → ℝ}
    (h : ∀ p ∈ S, 0 ≤ f p) :
    0 ≤ ∑ p ∈ S, f p :=
  Finset.sum_nonneg h

/-- Mode weight datum. -/
def modeWeight (γ : ℝ) : ℝ :=
  1 / 4 + γ ^ 2

theorem modeWeight_ge (γ : ℝ) :
    1 / 4 ≤ modeWeight γ := by
  unfold modeWeight
  have h : 0 ≤ γ ^ 2 := by positivity
  linarith

end GppNumberGravityStackFinite

end

#print axioms GppNumberGravityStackFinite.modeWeight_ge
