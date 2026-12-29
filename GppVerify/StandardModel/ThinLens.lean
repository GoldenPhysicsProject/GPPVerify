/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Thin lens, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Reciprocal image form stated;
double, focal and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppThinLens

def recipImage (f dObj : ℝ) : ℝ := 1 / f - 1 / dObj

theorem double (f : ℝ) : recipImage f (2 * f) = 1 / (2 * f) := by
  unfold recipImage
  ring

theorem focal (f : ℝ) : recipImage f f = 0 := by
  unfold recipImage
  ring

theorem extract (f dObj : ℝ) : recipImage f dObj + 1 / dObj = 1 / f := by
  unfold recipImage
  ring

end GppThinLens

end

#print axioms GppThinLens.double
#print axioms GppThinLens.focal
#print axioms GppThinLens.extract
