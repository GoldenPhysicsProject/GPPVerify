/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Rayleigh range, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Range form stated constant absorbed;
equal, quadrupling and zero cases exact. Optics prose only.
-/

noncomputable section

namespace GppRayleighRange

def range (C w lam : ℝ) : ℝ := C * w ^ 2 / lam

theorem equal (C w : ℝ) (h : w ≠ 0) : range C w (w ^ 2) = C := by
  unfold range
  field_simp

theorem double_w (C w lam : ℝ) : range C (2 * w) lam = 4 * range C w lam := by
  unfold range
  ring

theorem zero (C lam : ℝ) : range C 0 lam = 0 := by
  unfold range
  ring

end GppRayleighRange

end

#print axioms GppRayleighRange.equal
#print axioms GppRayleighRange.double_w
#print axioms GppRayleighRange.zero
