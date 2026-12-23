/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.FoldHemisphereStackFinite
import Mathlib.Tactic

/-!
# Disk inversion stack, finite layer

`s = Δ` regardless; mechanism layer. Inversion
involution, product one. Finite form.
-/

noncomputable section

namespace GppDiskInversionStackFinite

/-- Inversion datum. -/
def inversion (w : ℝ) : ℝ :=
  1 / w

theorem inversion_product (w : ℝ) (hw : w ≠ 0) :
    w * inversion w = 1 := by
  simp [inversion, hw]

end GppDiskInversionStackFinite

end

#print axioms GppDiskInversionStackFinite.inversion_product
