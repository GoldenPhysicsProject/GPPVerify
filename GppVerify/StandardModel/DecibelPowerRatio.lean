/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Decibel power ratio, finite exponent values

Dynamics joint (Daniel, 2026-12-28). Decibel form stated;
exponent values exact. Logarithm prose only.
-/

noncomputable section

namespace GppDecibelPower

def dbOfExponent (n : ℝ) : ℝ := 10 * n

theorem ratio_ten : dbOfExponent 1 = 10 := by
  unfold dbOfExponent
  norm_num

theorem ratio_hundred : dbOfExponent 2 = 20 := by
  unfold dbOfExponent
  norm_num

theorem ratio_one : dbOfExponent 0 = 0 := by
  unfold dbOfExponent
  norm_num

end GppDecibelPower

end

#print axioms GppDecibelPower.ratio_ten
#print axioms GppDecibelPower.ratio_hundred
#print axioms GppDecibelPower.ratio_one
