/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

/-!
# Phi Beta integral: Gamma Gamma over Gamma

Loops-from-cuts reconstruction weight: the cut integral over the
unit interval is the Beta integral, exactly
`Gamma a * Gamma b / Gamma (a + b)` in the convergent half-planes.
Symmetry exchanges the two cut legs. Cheapest falsifier: at
`a = b = 1` the weight is `1`, and outside the convergent
half-planes the Gamma ratio is not the integral value claimed here;
hypotheses are explicit.
-/

namespace GppPhiBetaIntegral

open Complex

/-- Phi reconstruction weight: Beta integral of the cut legs. -/
noncomputable def phiBeta (a b : ℂ) : ℂ := betaIntegral a b

/-- **Phi = Gamma Gamma / Gamma**, convergent half-planes. -/
theorem phiBeta_eq_gamma_mul_div {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) :
    phiBeta a b = Gamma a * Gamma b / Gamma (a + b) :=
  betaIntegral_eq_Gamma_mul_div a b ha hb

/-- Cut legs exchange: Phi is symmetric. -/
theorem phiBeta_symm {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    phiBeta a b = phiBeta b a := by
  rw [phiBeta_eq_gamma_mul_div ha hb, phiBeta_eq_gamma_mul_div hb ha,
    mul_comm, add_comm]

/-- Falsifier value: unit legs give weight one. -/
theorem phiBeta_one_one : phiBeta 1 1 = 1 := by
  rw [phiBeta_eq_gamma_mul_div (by norm_num) (by norm_num)]
  norm_num [Gamma_one, Gamma_nat_eq_factorial]

/-- Real legs: Phi is the real Gamma ratio. -/
theorem phiBeta_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    phiBeta a b =
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ) := by
  rw [phiBeta_eq_gamma_mul_div (by simpa using ha) (by simpa using hb)]
  rw [← Complex.ofReal_add]
  simp [Complex.ofReal_mul, Complex.ofReal_div, Complex.Gamma_ofReal]

end GppPhiBetaIntegral

#print axioms GppPhiBetaIntegral.phiBeta_eq_gamma_mul_div
#print axioms GppPhiBetaIntegral.phiBeta_symm
#print axioms GppPhiBetaIntegral.phiBeta_one_one
#print axioms GppPhiBetaIntegral.phiBeta_real
