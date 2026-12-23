/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PrimeTwoStackFinite
import Mathlib.Tactic

/-!
# Sewing two three stack, finite layer

`s = Δ` regardless; mechanism layer. Sewing at 2 and 3
pins diameter 1 and τ=0. Finite form: pin datum.
-/

noncomputable section

namespace GppSewingTwoThreeStackFinite

/-- Sewing pin datum. -/
structure SewingPin where
  diameter : ℝ
  diameter_sq : diameter ^ 2 = diameter
  diameter_pos : 0 < diameter
  tau : ℝ
  tau_eq_zero : tau = 0

theorem pin_diameter (P : SewingPin) :
    P.diameter = 1 := by
  have h := P.diameter_sq
  have hpos := P.diameter_pos
  have : P.diameter * (P.diameter - 1) = 0 := by
    have h2 : P.diameter ^ 2 - P.diameter = 0 := by linarith
    have heq : P.diameter * (P.diameter - 1) =
        P.diameter ^ 2 - P.diameter := by ring
    rw [heq]
    exact h2
  rcases mul_eq_zero.mp this with hd | hd
  · linarith
  · linarith

theorem pin_tau (P : SewingPin) :
    P.tau = 0 :=
  P.tau_eq_zero

end GppSewingTwoThreeStackFinite

end

#print axioms GppSewingTwoThreeStackFinite.pin_diameter
