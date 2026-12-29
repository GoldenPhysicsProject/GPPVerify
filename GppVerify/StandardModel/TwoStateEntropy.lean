/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Two-state entropy, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Entropy form stated;
one-state, two-state and four-state cases exact in terms of
the stated logarithm value. Statistical prose only.
-/

noncomputable section

namespace GppTwoStateEntropy

def entropy (k logOmega : ℝ) : ℝ := k * logOmega

theorem one_state (k : ℝ) : entropy k 0 = 0 := by
  unfold entropy
  ring

theorem two_state (k logTwo : ℝ) : entropy k logTwo = k * logTwo := by
  unfold entropy
  rfl

theorem four_state (k logTwo : ℝ) :
    entropy k (2 * logTwo) = 2 * entropy k logTwo := by
  unfold entropy
  ring

end GppTwoStateEntropy

end

#print axioms GppTwoStateEntropy.one_state
#print axioms GppTwoStateEntropy.two_state
#print axioms GppTwoStateEntropy.four_state
