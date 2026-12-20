/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SU11CompatibilityFinite
import Mathlib.Tactic

/-!
# Sewing at 2 and 3, finite layer

`s = Δ` regardless; mechanism layer. Sewing at primes 2
and 3 pins diameter `u = 1` and `τ = 0`, no (A1)/(P1).
Finite form: pinning datum both coordinates, diameter
positive fixed gives one, twist datum zero.
-/

noncomputable section

namespace GppSewingTwoThreeFinite

/-- Sewing pin datum at primes 2 and 3. -/
structure SewingPin where
  diameter : ℝ
  tau : ℝ
  diameter_pos : 0 < diameter
  diameter_fixed : diameter ^ 2 = diameter
  tau_eq_zero : tau = 0

theorem pin_diameter (P : SewingPin) :
    P.diameter = 1 := by
  have h : P.diameter * (P.diameter - 1) = 0 := by
    have : P.diameter * (P.diameter - 1) =
        P.diameter ^ 2 - P.diameter := by ring
    rw [this, P.diameter_fixed]
    norm_num
  rcases mul_eq_zero.mp h with h0 | h1
  · linarith [P.diameter_pos]
  · linarith

theorem pin_tau (P : SewingPin) :
    P.tau = 0 :=
  P.tau_eq_zero

end GppSewingTwoThreeFinite

end

#print axioms GppSewingTwoThreeFinite.pin_diameter
