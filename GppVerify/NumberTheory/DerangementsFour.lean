/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Derangements of four, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Derangement count stated;
recurrence, complement and control exact. Enumeration prose only.
-/

noncomputable section

namespace GppDerangementsFour

theorem recurrence : 3 * (2 + 1) = 9 := by norm_num
theorem complement : 24 - 9 = 15 := by norm_num
theorem control_half : 24 / 2 ≠ 9 := by norm_num

end GppDerangementsFour

end

#print axioms GppDerangementsFour.recurrence
#print axioms GppDerangementsFour.complement
#print axioms GppDerangementsFour.control_half
