/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Dynkin index for SU(3), finite exact values

Langlands joint (Daniel, 2026-12-28). Relation `T = C₂·dim/8`
stated; fundamental, adjoint, decuplet values exact.
Normalization prose only.
-/

noncomputable section

namespace GppDynkinIndex

def index (C2 dim : ℚ) : ℚ := C2 * dim / 8

theorem fundamental : index (4 / 3) 3 = 1 / 2 := by
  unfold index
  norm_num

theorem adjoint : index 3 8 = 3 := by
  unfold index
  norm_num

theorem decuplet : index 6 10 = 15 / 2 := by
  unfold index
  norm_num

theorem ratio : index 3 8 / index (4 / 3) 3 = 6 := by
  unfold index
  norm_num

theorem control_no_dim : (4 / 3 : ℚ) / 8 ≠ 1 / 2 := by
  norm_num

end GppDynkinIndex

end

#print axioms GppDynkinIndex.fundamental
#print axioms GppDynkinIndex.adjoint
#print axioms GppDynkinIndex.decuplet
#print axioms GppDynkinIndex.ratio
#print axioms GppDynkinIndex.control_no_dim
