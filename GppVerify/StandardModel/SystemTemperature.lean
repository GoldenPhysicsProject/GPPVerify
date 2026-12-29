/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# System temperature, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Sum form stated;
zero and equal cases exact. Optics prose only.
-/

noncomputable section

namespace GppSystemTemperature

def tsys (Ta Te : ℝ) : ℝ := Ta + Te

theorem zero_receiver (Ta : ℝ) : tsys Ta 0 = Ta := by
  unfold tsys
  ring

theorem zero_antenna (Te : ℝ) : tsys 0 Te = Te := by
  unfold tsys
  ring

theorem equal (Ta : ℝ) : tsys Ta Ta = 2 * Ta := by
  unfold tsys
  ring

end GppSystemTemperature

end

#print axioms GppSystemTemperature.zero_receiver
#print axioms GppSystemTemperature.zero_antenna
#print axioms GppSystemTemperature.equal
