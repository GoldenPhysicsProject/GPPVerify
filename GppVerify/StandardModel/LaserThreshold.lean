/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Laser threshold, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Net form stated;
equality, double and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppLaserThreshold

def net (gain loss : ℝ) : ℝ := gain - loss

theorem equal (loss : ℝ) : net loss loss = 0 := by
  unfold net
  ring

theorem double (loss : ℝ) : net (2 * loss) loss = loss := by
  unfold net
  ring

theorem control (loss : ℝ) : net 0 loss = -loss := by
  unfold net
  ring

end GppLaserThreshold

end

#print axioms GppLaserThreshold.equal
#print axioms GppLaserThreshold.double
#print axioms GppLaserThreshold.control
