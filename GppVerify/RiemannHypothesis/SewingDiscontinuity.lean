/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.FoldExchangeOperator
import GppVerify.CelestialHolography.DispersionReconstruction
import Mathlib.Tactic

/-!
# Sewing exchange and loop-from-cut discontinuity

Cut equals fold: the discontinuity across the cut is the difference
between the two real halves, and loop reconstruction weight comes
from that discontinuity. Combined with the fold exchange operator:
the jump is exactly twice the exchange-odd part, exchange flips
its sign, and jump plus exchange determine the odd half exactly.

Falsifier first: the even half is invisible to the jump. `rhoBar`
and `cos` both have zero jump, so `rhoBar + cos` has zero jump
exactly as `rhoBar` does; discontinuity data alone does not select
against even annihilators. The Lorentzian jump kernel of
`DispersionReconstruction` is exchange-invariant about its pole:
the kernel carrying the discontinuity is itself even.
-/

namespace GppSewingDiscontinuity

open GppFoldExchange GppECorrSewingSelector GppPacketPairing GppDispersion

/-- Discontinuity across the fold: difference between halves. -/
def jump (f : ℝ → ℝ) (r : ℝ) : ℝ := f r - f (-r)

/-- Exchange flips the jump sign: the jump is exchange-odd. -/
theorem exch_jump (f : ℝ → ℝ) : exch (jump f) = fun r => -jump f r := by
  funext r
  simp [exch, jump]
  ring

/-- Jump zero exactly for exchange-fixed (even) weights. -/
theorem jump_eq_zero_iff (f : ℝ → ℝ) :
    jump f = 0 ↔ exch f = f := by
  constructor
  · intro h
    funext r
    have := congrFun h (-r)
    simp [jump, exch] at this ⊢
    linarith
  · intro h
    funext r
    have := congrFun h r
    simp [jump, exch] at this ⊢
    linarith

/-- Decomposition: weight is even part plus half the jump. The
discontinuity determines the odd half exactly. -/
theorem eq_evenPart_add_jump (f : ℝ → ℝ) (r : ℝ) :
    f r = evenPart f r + jump f r / 2 := by
  simp [evenPart, jump]
  ring

theorem jump_cos : jump Real.cos = 0 := by
  rw [jump_eq_zero_iff]
  exact exch_cos

theorem jump_rhoBar : jump rhoBar = 0 := by
  rw [jump_eq_zero_iff]
  exact exch_rhoBar

/-- **Falsifier:** discontinuity does not separate the cos
annihilator; even half invisible to jump and exchange alike. -/
theorem jump_rhoBar_add_cos :
    jump (fun r => rhoBar r + Real.cos r) = 0 ∧
    (fun r => rhoBar r + Real.cos r) ≠ rhoBar := by
  constructor
  · funext r
    simp [jump, rhoBar_even, Real.cos_neg]
  · intro h
    have := congrFun h 0
    simp at this

/-- The odd perturbation is exactly what the jump sees: jump is
twice it, nonzero. -/
theorem jump_odd_counterexample (r : ℝ) :
    jump (fun s => s / (1 + s ^ 2)) r = 2 * (r / (1 + r ^ 2)) := by
  simp [jump]
  field_simp
  ring

theorem jump_odd_ne_zero :
    jump (fun s => s / (1 + s ^ 2)) 1 ≠ 0 := by
  rw [jump_odd_counterexample]
  norm_num

/-- The Lorentzian jump kernel is exchange-invariant about its
pole: the discontinuity carrier is even. -/
theorem lorentzianKernel_exchange (z₀ ε t : ℝ) :
    lorentzianKernel z₀ ε (z₀ + t) = lorentzianKernel z₀ ε (z₀ - t) := by
  have h := lorentzian_kernel_symm z₀ ε (z₀ + t)
  simpa using h

end GppSewingDiscontinuity

#print axioms GppSewingDiscontinuity.exch_jump
#print axioms GppSewingDiscontinuity.jump_eq_zero_iff
#print axioms GppSewingDiscontinuity.eq_evenPart_add_jump
#print axioms GppSewingDiscontinuity.jump_rhoBar_add_cos
#print axioms GppSewingDiscontinuity.jump_odd_counterexample
#print axioms GppSewingDiscontinuity.lorentzianKernel_exchange
