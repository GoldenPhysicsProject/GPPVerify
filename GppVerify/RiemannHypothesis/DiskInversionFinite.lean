/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.FoldHemisphereFinite
import Mathlib.Tactic

/-!
# Disk inversion, finite layer

`s = Δ` regardless; mechanism layer. w=s/(1-s), shadow
w↦1/w, interior/exterior. Finite form: inversion
involution, product one.
-/

noncomputable section

namespace GppDiskInversionFinite

/-- Inversion datum. -/
def inversion (w : ℝ) : ℝ :=
  1 / w

theorem inversion_involution {w : ℝ} (h : w ≠ 0) :
    inversion (inversion w) = w := by
  unfold inversion
  field_simp

theorem inversion_product {w : ℝ} (h : w ≠ 0) :
    w * inversion w = 1 := by
  unfold inversion
  field_simp

end GppDiskInversionFinite

end

#print axioms GppDiskInversionFinite.inversion_product
