/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Astra (statements and proofs);
Touchstone (repair))
-/
import GppVerify.CelestialHolography.PositiveRealPrincipalSeries
import Mathlib.Tactic

/-!
# Dimension-halving shadow intertwiner

The scalar arithmetic shadow is s ↦ 1 - s. Under the diagonal scalar lift
(h, hbar) = (s, s), the two-dimensional conformal dimension is Δ = 2s,
and the two-dimensional scalar shadow is Δ ↦ 2 - Δ. The inverse map
Δ ↦ Δ/2 therefore intertwines the two shadow actions exactly.

This module makes the dimension-halving direction explicit, proves that
doubling and halving are inverse on the scalar dimension coordinate, and
identifies the corresponding principal-series axes.

Scope: the diagonal lift has spin h - hbar = 0. It is a scalar conformal
lift, not by itself the helicity ±2 graviton representation. In particular,
it does not replace or modify the separate transport convention recorded
in RiemannHypothesis.GravitonDeltaIdentification.
-/

namespace GppDimensionHalvingShadow

open GppPositiveReal

/-- Halve a two-dimensional scalar conformal dimension. -/
noncomputable def halveDimension (Delta : ℂ) : ℂ := Delta / 2

/-- The diagonal scalar primary with equal holomorphic and antiholomorphic weights. -/
def diagonalScalarPrimary (s : ℂ) : ℂ × ℂ := (s, s)

/-- Total conformal dimension h + hbar. -/
def totalDimension (weights : ℂ × ℂ) : ℂ := weights.1 + weights.2

/-- Conformal spin h - hbar. -/
def conformalSpin (weights : ℂ × ℂ) : ℂ := weights.1 - weights.2

/-- The two-dimensional shadow on the pair of conformal weights. -/
def shadowWeights (weights : ℂ × ℂ) : ℂ × ℂ :=
  (1 - weights.1, 1 - weights.2)

/-- The diagonal scalar lift has total dimension exactly 2s. -/
theorem diagonalScalarPrimary_dimension (s : ℂ) :
    totalDimension (diagonalScalarPrimary s) = 2 * s := by
  simp [totalDimension, diagonalScalarPrimary]
  ring

/-- The diagonal scalar lift has zero conformal spin. -/
theorem diagonalScalarPrimary_spin (s : ℂ) :
    conformalSpin (diagonalScalarPrimary s) = 0 := by
  simp [conformalSpin, diagonalScalarPrimary]

/-- The diagonal scalar lift intertwines the one-dimensional shadow
with the two-dimensional shadow on both weights. -/
theorem diagonalScalarPrimary_shadow (s : ℂ) :
    diagonalScalarPrimary (1 - s) =
      shadowWeights (diagonalScalarPrimary s) := by
  ext <;> simp [diagonalScalarPrimary, shadowWeights]

/-- Halving the celestial shadow is exactly the arithmetic shadow. -/
theorem halveDimension_intertwines_shadow (Delta : ℂ) :
    halveDimension (celestialShadow Delta) =
      criticalReflection (halveDimension Delta) := by
  simp [halveDimension, celestialShadow, criticalReflection]
  ring

/-- Equivalently, doubling the arithmetic shadow gives the celestial shadow. -/
theorem doubleDimension_intertwines_shadow (s : ℂ) :
    celestialShadow (celestialWeight s) =
      celestialWeight (criticalReflection s) :=
  (celestialWeight_intertwines_shadow s).symm

/-- Halving after the established doubling dictionary recovers the arithmetic weight. -/
theorem halveDimension_after_celestialWeight (s : ℂ) :
    halveDimension (celestialWeight s) = s := by
  simp [halveDimension, celestialWeight]

/-- The arithmetic principal axis maps to the celestial principal axis. -/
theorem arithmetic_principal_iff_celestial_principal (s : ℂ) :
    (celestialWeight s).re = 1 ↔ s.re = (1 : ℝ) / 2 :=
  celestialWeight_re_eq_one_iff

/-- Halving maps the celestial principal axis back to the arithmetic one. -/
theorem halveDimension_principal_axis_iff (Delta : ℂ) :
    (halveDimension Delta).re = (1 : ℝ) / 2 ↔ Delta.re = 1 := by
  simp [halveDimension]
  constructor <;> intro h <;> linarith


end GppDimensionHalvingShadow

#print axioms GppDimensionHalvingShadow.diagonalScalarPrimary_dimension
#print axioms GppDimensionHalvingShadow.diagonalScalarPrimary_spin
#print axioms GppDimensionHalvingShadow.diagonalScalarPrimary_shadow
#print axioms GppDimensionHalvingShadow.halveDimension_intertwines_shadow
#print axioms GppDimensionHalvingShadow.doubleDimension_intertwines_shadow
#print axioms GppDimensionHalvingShadow.halveDimension_after_celestialWeight
#print axioms GppDimensionHalvingShadow.arithmetic_principal_iff_celestial_principal
#print axioms GppDimensionHalvingShadow.halveDimension_principal_axis_iff
