/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Magnification, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Magnification form stated;
equal, double and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppMagnification

def mag (di dObj : ℝ) : ℝ := -di / dObj

theorem equal (d : ℝ) (h : d ≠ 0) : mag d d = -1 := by
  unfold mag
  field_simp

theorem double (d : ℝ) (h : d ≠ 0) : mag (2 * d) d = -2 := by
  unfold mag
  field_simp

theorem extract (di dObj : ℝ) (h : dObj ≠ 0) : mag di dObj * dObj = -di := by
  unfold mag
  field_simp

end GppMagnification

end

#print axioms GppMagnification.equal
#print axioms GppMagnification.double
#print axioms GppMagnification.extract
