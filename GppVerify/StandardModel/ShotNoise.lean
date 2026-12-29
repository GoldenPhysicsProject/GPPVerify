/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Shot noise, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Variance form stated;
zero, doubling and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppShotNoise

def variance (C current : ℝ) : ℝ := C * current

theorem zero (C : ℝ) : variance C 0 = 0 := by
  unfold variance
  ring

theorem double (C current : ℝ) : variance C (2 * current) = 2 * variance C current := by
  unfold variance
  ring

theorem extract (C current : ℝ) : variance C current = C * current := rfl

end GppShotNoise

end

#print axioms GppShotNoise.zero
#print axioms GppShotNoise.double
#print axioms GppShotNoise.extract
