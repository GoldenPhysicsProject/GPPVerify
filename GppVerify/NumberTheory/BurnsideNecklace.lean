/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Burnside necklace count, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Fixed-point counts stated;
average, total and control exact. Orbit prose only.
-/

noncomputable section

namespace GppBurnsideNecklace

theorem total : 16 + 2 + 4 + 2 = 24 := by norm_num
theorem orbits : (16 + 2 + 4 + 2) / 4 = 6 := by norm_num
theorem control_identity : 16 ≠ 6 := by norm_num

end GppBurnsideNecklace

end

#print axioms GppBurnsideNecklace.total
#print axioms GppBurnsideNecklace.orbits
#print axioms GppBurnsideNecklace.control_identity
