/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Wien displacement, finite exact scaling

Dynamics joint (Daniel, 2026-12-28). Peak wavelength form stated;
temperature, constant and extraction scaling exact. Blackbody prose only.
-/

noncomputable section

namespace GppWienDisplacement

def peak (b T : ℝ) : ℝ := b / T

theorem double_T (b T : ℝ) (hT : T ≠ 0) :
    peak b (2 * T) = peak b T / 2 := by
  unfold peak
  field_simp

theorem double_b (b T : ℝ) : peak (2 * b) T = 2 * peak b T := by
  unfold peak
  ring

theorem extraction (b T : ℝ) (hT : T ≠ 0) (hb : b ≠ 0) :
    b / peak b T = T := by
  unfold peak
  field_simp

end GppWienDisplacement

end

#print axioms GppWienDisplacement.double_T
#print axioms GppWienDisplacement.double_b
#print axioms GppWienDisplacement.extraction
