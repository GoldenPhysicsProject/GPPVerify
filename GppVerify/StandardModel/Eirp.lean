/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# EIRP, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Product form stated;
unit, zero and doubling cases exact. Optics prose only.
-/

noncomputable section

namespace GppEirp

def eirp (Pt Gt : ℝ) : ℝ := Pt * Gt

theorem unit_gain (Pt : ℝ) : eirp Pt 1 = Pt := by
  unfold eirp
  ring

theorem zero_power (Gt : ℝ) : eirp 0 Gt = 0 := by
  unfold eirp
  ring

theorem double_gain (Pt Gt : ℝ) : eirp Pt (2 * Gt) = 2 * eirp Pt Gt := by
  unfold eirp
  ring

end GppEirp

end

#print axioms GppEirp.unit_gain
#print axioms GppEirp.zero_power
#print axioms GppEirp.double_gain
