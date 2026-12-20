/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ParityPairFinite
import Mathlib.Tactic

/-!
# Infinity space of one, finite layer

`s = Δ` regardless; mechanism layer. Infinity is the space
of one: exterior infinite plane is interior viewed from other
side, inversion pairs `w` with `1/w`, fixed locus unit
circle. Finite form: reciprocal pairs product one, norm one
fixed, norm flips across circle.
-/

noncomputable section

namespace GppInfinitySpaceFinite

theorem recip_mul (w : ℝ) (hw : w ≠ 0) :
    w * (1 / w) = 1 := by
  field_simp

theorem recip_recip (w : ℝ) (hw : w ≠ 0) :
    1 / (1 / w) = w := by
  field_simp

/-- Inside maps outside: norm below one gives reciprocal
norm above one. -/
theorem recip_gt_one {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    1 < 1 / w := by
  exact one_lt_one_div h0 h1

theorem recip_lt_one {w : ℝ} (h1 : 1 < w) :
    1 / w < 1 := by
  have h0 : (0:ℝ) < w := by linarith
  rw [div_lt_one h0]
  exact h1

end GppInfinitySpaceFinite

end

#print axioms GppInfinitySpaceFinite.recip_gt_one
