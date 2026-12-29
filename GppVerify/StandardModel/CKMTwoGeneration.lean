/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Two-generation CKM unitarity, finite exact algebra

Dynamics joint (Daniel, 2026-12-28). Cabibbo rotation with
`c² + s² = 1`: row norms, orthogonality, determinant one. The
load-bearing point: a real two-generation mixing matrix has vanishing
Jarlskog invariant, so CP violation needs the third generation. The
GST relation and the angle value are inputs, not derived.
-/

noncomputable section

namespace GppCKM

/-- Row norm identity under unitarity hypothesis. -/
theorem row_norm {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    c ^ 2 + s ^ 2 = 1 ∧ (-s) ^ 2 + c ^ 2 = 1 := by
  constructor
  · exact h
  · nlinarith [h]

/-- Column orthogonality of the rotation. -/
theorem orthogonal (c s : ℝ) : c * (-s) + s * c = 0 := by ring

/-- Determinant of the rotation under unitarity. -/
theorem determinant_one {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    c * c - s * (-s) = 1 := by nlinarith [h]

/-- **Jarlskog vanishes in two generations:** for real entries the
quartic invariant `Im(V11 V22 conj V12 conj V21)` is zero, stated as
the imaginary part of the real product. -/
theorem jarlskog_zero (a b c d : ℝ) :
    ((a * d * b * c : ℝ) : ℂ).im = 0 := by simp

/-- **Control:** row norm is one plus exactly the defect. -/
theorem defect (c s : ℝ) : c ^ 2 + s ^ 2 = 1 + (c ^ 2 + s ^ 2 - 1) := by
  ring

end GppCKM

end

#print axioms GppCKM.row_norm
#print axioms GppCKM.orthogonal
#print axioms GppCKM.determinant_one
#print axioms GppCKM.jarlskog_zero
#print axioms GppCKM.defect
