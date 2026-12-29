/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Kramers-Kronig pole model, finite exact parts

Dynamics joint (Daniel, 2026-12-28). Susceptibility real and
imaginary parts stated; resonance and zero-damping control exact.
Kramers-Kronig integral prose only.
-/

noncomputable section

namespace GppKramersKronig

def denom (ω ω0 γ : ℝ) : ℝ := (ω0 - ω) ^ 2 + γ ^ 2
def rePart (A ω ω0 γ : ℝ) : ℝ := A * (ω0 - ω) / denom ω ω0 γ
def imPart (A ω ω0 γ : ℝ) : ℝ := A * γ / denom ω ω0 γ

theorem resonance_re (A ω0 γ : ℝ) : rePart A ω0 ω0 γ = 0 := by
  unfold rePart
  simp

theorem resonance_im {A ω0 γ : ℝ} (hγ : γ ≠ 0) :
    imPart A ω0 ω0 γ = A / γ := by
  unfold imPart denom
  field_simp
  ring

theorem control_zero_damping {A ω ω0 : ℝ} (h : ω ≠ ω0) :
    imPart A ω ω0 0 = 0 := by
  unfold imPart
  simp

end GppKramersKronig

end

#print axioms GppKramersKronig.resonance_re
#print axioms GppKramersKronig.resonance_im
#print axioms GppKramersKronig.control_zero_damping
