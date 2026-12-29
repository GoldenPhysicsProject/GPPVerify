/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Involutions of four, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Count stated; recurrence,
type split and control exact. Enumeration prose only.
-/

noncomputable section

namespace GppInvolutionsFour

theorem recurrence : 4 + 3 * 2 = 10 := by norm_num
theorem type_split : 1 + 6 + 3 = 10 := by norm_num
theorem control_half : 24 / 2 ≠ 10 := by norm_num

end GppInvolutionsFour

end

#print axioms GppInvolutionsFour.recurrence
#print axioms GppInvolutionsFour.type_split
#print axioms GppInvolutionsFour.control_half
