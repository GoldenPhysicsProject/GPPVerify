/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Stefan-Boltzmann law, finite exact scaling

Dynamics joint (Daniel, 2026-12-28). Flux form stated; temperature
scaling, zero case and extraction exact. Blackbody prose only.
-/

noncomputable section

namespace GppStefanBoltzmann

def flux (sigma T : ℝ) : ℝ := sigma * T ^ 4

theorem double_T (sigma T : ℝ) : flux sigma (2 * T) = 16 * flux sigma T := by
  unfold flux
  ring

theorem zero_T (sigma : ℝ) : flux sigma 0 = 0 := by
  unfold flux
  ring

theorem extraction (sigma T : ℝ) (hT : T ≠ 0) :
    flux sigma T / T ^ 4 = sigma := by
  unfold flux
  field_simp

end GppStefanBoltzmann

end

#print axioms GppStefanBoltzmann.double_T
#print axioms GppStefanBoltzmann.zero_T
#print axioms GppStefanBoltzmann.extraction
