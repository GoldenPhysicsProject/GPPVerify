/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Voltage standing wave ratio, finite exact values

Dynamics joint (Daniel, 2026-12-28). Ratio form stated; matched,
half and third reflection values exact. Transmission prose only.
-/

noncomputable section

namespace GppVSWR

def vswr (g : ℝ) : ℝ := (1 + g) / (1 - g)

theorem matched : vswr 0 = 1 := by
  unfold vswr
  norm_num

theorem half : vswr (1 / 2) = 3 := by
  unfold vswr
  norm_num

theorem third : vswr (1 / 3) = 2 := by
  unfold vswr
  norm_num

end GppVSWR

end

#print axioms GppVSWR.matched
#print axioms GppVSWR.half
#print axioms GppVSWR.third
