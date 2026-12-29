/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# One-loop QCD beta coefficient, exact sign

Dynamics joint (Daniel, 2026-12-28). Convention `b0 = 11 - (2/3) nf`
for `SU(3)`: positive iff `nf < 33/2`, value `7` at `nf = 6`, sign
controls at `16` and `17`. Higher loops and confinement open.
-/

noncomputable section

namespace GppBeta

/-- One-loop coefficient in stated convention. -/
def b0 (nf : ℝ) : ℝ := 11 - (2/3) * nf

theorem b0_pos_iff {nf : ℝ} : 0 < b0 nf ↔ nf < 33/2 := by
  unfold b0
  constructor <;> intro h <;> linarith

theorem b0_six : b0 6 = 7 := by
  unfold b0
  norm_num

theorem control_sixteen : b0 16 = 1/3 := by
  unfold b0
  norm_num

theorem control_seventeen : b0 17 = -1/3 := by
  unfold b0
  norm_num

end GppBeta

end

#print axioms GppBeta.b0_pos_iff
#print axioms GppBeta.b0_six
#print axioms GppBeta.control_sixteen
#print axioms GppBeta.control_seventeen
