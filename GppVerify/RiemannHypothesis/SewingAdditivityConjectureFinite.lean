/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PrimeCoeffOrderConjectureFinite
import Mathlib.Tactic

/-!
# Sewing additivity conjecture, finite layer

Touchstone question, BamBam turn, Daniel 2026-12-24:
is sewing multiplicativity exactly additivity of C, or
does prime discreteness allow pathological additive?
Finite answer: positive multiplicative ratio gives
additive log counterterm exactly. On finite/rational
prime multiples additive is rigid, C (n x) = n C x,
no pathological freedom at finite level. Pathological
additive needs infinite Hamel freedom, not finite primes.
Failure log: multiplicativity without positivity fails
log vehicle, sign is the obstruction. `s = Δ` regardless.
-/

noncomputable section

namespace GppSewingAdditivityConjectureFinite

theorem log_counterterm_additive {R : ℝ → ℝ}
    (hpos : ∀ x : ℝ, 0 < R x)
    (hmul : ∀ x y : ℝ, R (x + y) = R x * R y) (x y : ℝ) :
    Real.log (R (x + y)) = Real.log (R x) + Real.log (R y) := by
  rw [hmul x y, Real.log_mul (hpos x).ne' (hpos y).ne']

theorem additive_nat_multiple {C : ℝ → ℝ}
    (hadd : ∀ x y : ℝ, C (x + y) = C x + C y) (x : ℝ) :
    ∀ n : ℕ, C (n * x) = n * C x := by
  intro n
  induction n with
  | zero =>
      have h := hadd 0 0
      simp only [add_zero] at h
      simp
      linarith [h]
  | succ k ih =>
      have h1 : ((k + 1 : ℕ) : ℝ) * x = k * x + x := by
        push_cast
        ring
      rw [h1, hadd, ih]
      push_cast
      ring

theorem additive_zero {C : ℝ → ℝ}
    (hadd : ∀ x y : ℝ, C (x + y) = C x + C y) :
    C 0 = 0 := by
  have h := hadd 0 0
  simp at h
  linarith [h]

end GppSewingAdditivityConjectureFinite

end

#print axioms GppSewingAdditivityConjectureFinite.log_counterterm_additive
