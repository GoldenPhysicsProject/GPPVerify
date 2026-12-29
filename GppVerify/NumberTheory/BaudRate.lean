/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Baud rate, finite exact cases

Langlands joint (Daniel, 2026-12-28). Rate form stated;
one-bit, four-bit and extraction cases exact. Information prose only.
-/

noncomputable section

namespace GppBaudRate

def rate (bits baud : ℝ) : ℝ := bits * baud

theorem one (baud : ℝ) : rate 1 baud = baud := by
  unfold rate
  ring

theorem four (baud : ℝ) : rate 4 baud = 4 * baud := by
  unfold rate
  ring

theorem extract (bits baud : ℝ) (h : bits ≠ 0) : rate bits baud / bits = baud := by
  unfold rate
  field_simp

end GppBaudRate

end

#print axioms GppBaudRate.one
#print axioms GppBaudRate.four
#print axioms GppBaudRate.extract
