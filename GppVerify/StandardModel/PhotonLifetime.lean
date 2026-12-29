/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Photon lifetime, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Lifetime form stated constant absorbed;
unit, halving and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppPhotonLifetime

def lifetime (Q f : ℝ) : ℝ := Q / f

theorem unit (f : ℝ) (h : f ≠ 0) : lifetime f f = 1 := by
  unfold lifetime
  exact div_self h

theorem double_f (Q f : ℝ) : lifetime Q (2 * f) = lifetime Q f / 2 := by
  unfold lifetime
  ring

theorem extract (Q f : ℝ) (h : f ≠ 0) : lifetime Q f * f = Q := by
  unfold lifetime
  exact div_mul_cancel₀ Q h

end GppPhotonLifetime

end

#print axioms GppPhotonLifetime.unit
#print axioms GppPhotonLifetime.double_f
#print axioms GppPhotonLifetime.extract
