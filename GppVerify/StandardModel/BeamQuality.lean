/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Beam quality, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Beam parameter form stated constant absorbed;
unit, two and doubling cases exact. Optics prose only.
-/

noncomputable section

namespace GppBeamQuality

def bpp (M C : ℝ) : ℝ := M ^ 2 * C

theorem unit (C : ℝ) : bpp 1 C = C := by
  unfold bpp
  ring

theorem two (C : ℝ) : bpp 2 C = 4 * C := by
  unfold bpp
  ring

theorem double_M (M C : ℝ) : bpp (2 * M) C = 4 * bpp M C := by
  unfold bpp
  ring

end GppBeamQuality

end

#print axioms GppBeamQuality.unit
#print axioms GppBeamQuality.two
#print axioms GppBeamQuality.double_M
