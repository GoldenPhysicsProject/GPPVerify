/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Fresnel reflection, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Reflection form stated;
equal, example and swap cases exact. Optics prose only.
-/

noncomputable section

namespace GppFresnelReflection

def coeff (n1 n2 : ℝ) : ℝ := (n1 - n2) / (n1 + n2)

theorem equal (n : ℝ) : coeff n n = 0 := by
  unfold coeff
  ring_nf
  simp

theorem example_case : coeff 3 1 = 1 / 2 := by
  unfold coeff
  norm_num

theorem swap (n1 n2 : ℝ) : coeff n2 n1 = -coeff n1 n2 := by
  unfold coeff
  ring

end GppFresnelReflection

end

#print axioms GppFresnelReflection.equal
#print axioms GppFresnelReflection.example_case
#print axioms GppFresnelReflection.swap
