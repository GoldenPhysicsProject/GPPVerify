/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Cavity Q, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Q form stated;
unit, halving and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppCavityQ

def q (f width : ℝ) : ℝ := f / width

theorem unit (width : ℝ) (h : width ≠ 0) : q width width = 1 := by
  unfold q
  exact div_self h

theorem double_width (f width : ℝ) : q f (2 * width) = q f width / 2 := by
  unfold q
  ring

theorem extract (f width : ℝ) (h : width ≠ 0) : q f width * width = f := by
  unfold q
  exact div_mul_cancel₀ f h

end GppCavityQ

end

#print axioms GppCavityQ.unit
#print axioms GppCavityQ.double_width
#print axioms GppCavityQ.extract
