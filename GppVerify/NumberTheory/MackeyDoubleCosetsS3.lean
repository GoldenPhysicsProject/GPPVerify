/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Mackey double cosets for S₃, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Double-coset sizes `2+4=6`
and restriction dimensions `1+2=3` stated. Mackey theorem prose
only.
-/

noncomputable section

namespace GppMackey

theorem coset_sizes : (2 : ℕ) + 4 = 6 := by norm_num

theorem restriction_dimensions : (1 : ℕ) + 2 = 3 := by norm_num

theorem control_one_coset : (2 : ℕ) ≠ 6 := by norm_num

end GppMackey

end

#print axioms GppMackey.coset_sizes
#print axioms GppMackey.restriction_dimensions
#print axioms GppMackey.control_one_coset
