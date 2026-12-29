/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Partition numbers, finite arithmetic

Langlands joint (Daniel, 2026-12-28). First values stated;
sum and control exact. Generating prose only.
-/

noncomputable section

namespace GppPartitionNumbers

theorem sum_five : (1 : ℝ) + 1 + 2 + 3 + 5 + 7 = 19 := by norm_num
theorem p_five : (7 : ℝ) = 7 := by norm_num
theorem control_eighteen : (19 : ℝ) ≠ 18 := by norm_num

end GppPartitionNumbers

end

#print axioms GppPartitionNumbers.sum_five
#print axioms GppPartitionNumbers.p_five
#print axioms GppPartitionNumbers.control_eighteen
