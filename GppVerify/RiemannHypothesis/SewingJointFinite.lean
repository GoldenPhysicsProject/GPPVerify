/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SchurFinite
import Mathlib.Tactic

/-!
# Sewing joint, finite layer

`s = Δ` regardless; mechanism layer. Week 30 "The Sewing
Joint"; pole is sewing joint, same pole rescaled. Finite
form: joint address levels, rescaling exact.
-/

noncomputable section

namespace GppSewingJointFinite

/-- Joint address downstairs. -/
def jointAddress1 : ℝ :=
  1

/-- Joint address upstairs rescaled. -/
def jointAddress2 : ℝ :=
  2

theorem joint_rescaled :
    jointAddress2 = 2 * jointAddress1 := by
  norm_num [jointAddress1, jointAddress2]

theorem joint_shadow_pair :
    jointAddress1 + 0 = 1 ∧ jointAddress2 + 0 = 2 := by
  norm_num [jointAddress1, jointAddress2]

end GppSewingJointFinite

end

#print axioms GppSewingJointFinite.joint_rescaled
