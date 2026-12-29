/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Möbius necklace count, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Aperiodic count stated;
quotient, period split and control exact. Enumeration prose only.
-/

noncomputable section

namespace GppMobiusNecklace

theorem aperiodic : (16 - 4) / 4 = 3 := by norm_num
theorem period_split : 3 + 2 + 1 = 6 := by norm_num
theorem control_omit : 16 / 4 ≠ 3 := by norm_num

end GppMobiusNecklace

end

#print axioms GppMobiusNecklace.aperiodic
#print axioms GppMobiusNecklace.period_split
#print axioms GppMobiusNecklace.control_omit
