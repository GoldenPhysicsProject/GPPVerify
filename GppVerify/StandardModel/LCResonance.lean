/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# LC resonance, finite exact form

Dynamics joint (Daniel, 2026-12-28). Squared frequency stated;
scaling laws and product check exact. Circuit prose only.
-/

noncomputable section

namespace GppLCResonance

def omegaSq (L C : ℝ) : ℝ := 1 / (L * C)

theorem quad_L {L C : ℝ} (hL : L ≠ 0) (hC : C ≠ 0) :
    omegaSq (4 * L) C = omegaSq L C / 4 := by
  unfold omegaSq
  field_simp
  ring

theorem double_C {L C : ℝ} (hL : L ≠ 0) (hC : C ≠ 0) :
    omegaSq L (2 * C) = omegaSq L C / 2 := by
  unfold omegaSq
  field_simp
  ring

theorem product_check {L C : ℝ} (hL : L ≠ 0) (hC : C ≠ 0) :
    omegaSq L C * (L * C) = 1 := by
  unfold omegaSq
  field_simp

end GppLCResonance

end

#print axioms GppLCResonance.quad_L
#print axioms GppLCResonance.double_C
#print axioms GppLCResonance.product_check
