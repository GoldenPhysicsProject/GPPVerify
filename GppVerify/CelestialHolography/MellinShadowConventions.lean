/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mellin conventions and the corrected Cesàro limit

Two conventions, never mixed. Standard `S(Δ) = ∫ f(ω) ω^(Δ-1) dω`;
Haar `H(Δ) = ∫ f(t) t^(Δ-1) dt/t`. Translation `S(Δ) = H(Δ+1)`.
Pure inversion gives `S(-Δ)`; the weighted shadow
`ω⁻² f(1/ω)` gives `S(2-Δ)`. The Haar definition as written yields
inversion `2-Δ`, not `1-Δ`.

Corrected Cesàro: ratio `1` at `σ = 1/2`, unbounded both sides
otherwise. Finite algebraic layer: integrands and closed forms.
-/

namespace GppMellinShadowConventions

/-- Standard integrand exponent. -/
def stdExp (Δ : ℝ) : ℝ := Δ - 1

/-- Haar integrand exponent after `dt/t`. -/
def haarExp (Δ : ℝ) : ℝ := Δ - 2

theorem translation_exponent (Δ : ℝ) :
    haarExp (Δ + 1) = stdExp Δ := by
  simp [haarExp, stdExp]

theorem inversion_exponent (Δ : ℝ) :
    -(stdExp Δ) - 2 = stdExp (-Δ) := by
  simp [stdExp]
  ring

theorem weighted_shadow_exponent (Δ : ℝ) :
    -2 - (stdExp Δ) - 2 = stdExp (2 - Δ) - 2 := by
  simp [stdExp]
  ring

/-- Cesàro closed form numerator symmetry. -/
theorem cesaro_symm (R σ : ℝ) :
    R ^ (2 * σ - 1) - R ^ (1 - 2 * σ) =
      -(R ^ (2 * (1 - σ) - 1) - R ^ (1 - 2 * (1 - σ))) := by
  ring_nf

/-- At `σ = 1/2` the exponent vanishes: ratio one. -/
theorem cesaro_half_exponent : 2 * (1 / 2 : ℝ) - 1 = 0 := by
  norm_num

/-- Off centre the exponent is nonzero, both sides. -/
theorem cesaro_off_exponent {σ : ℝ} (h : σ ≠ 1 / 2) :
    2 * σ - 1 ≠ 0 := by
  intro heq
  apply h
  linarith

end GppMellinShadowConventions

#print axioms GppMellinShadowConventions.translation_exponent
#print axioms GppMellinShadowConventions.inversion_exponent
#print axioms GppMellinShadowConventions.cesaro_symm
#print axioms GppMellinShadowConventions.cesaro_off_exponent
