/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Boyle–Turok and Cardy arithmetic

Conditional arithmetic only. Boyle–Turok three equations force
`48 / 36 / 0` at `n₁ = 12`. Cardy extremal `S = 2πJ` for `J > 0`;
at `J = 0` Cardy gives zero against positive area, so no all-4D
claim. Hidden CFT existence is a named hypothesis.
-/

namespace GppBoyleTurokCardy

theorem boyle_turok_solution {n0 nh n1 np : ℚ}
    (h1 : n1 = 12)
    (hv : n0 - 2 * nh + 2 * n1 + 2 * np = 0)
    (ha : n0 + 11 / 2 * nh + 62 * n1 - 28 * np = 0)
    (hc : n0 + 3 * nh + 12 * n1 - 8 * np = 0) :
    nh = 48 ∧ np = 36 ∧ n0 = 0 := by
  subst h1
  constructor <;> [skip; constructor] <;> linarith

theorem boyle_turok_converse :
    (0 : ℚ) - 2 * 48 + 2 * 12 + 2 * 36 = 0 ∧
    (0 : ℚ) + 11 / 2 * 48 + 62 * 12 - 28 * 36 = 0 ∧
    (0 : ℚ) + 3 * 48 + 12 * 12 - 8 * 36 = 0 := by
  norm_num

theorem cardy_extremal (J : ℝ) :
    Real.pi ^ 2 / 3 * (12 * J) * (1 / (2 * Real.pi)) =
      2 * Real.pi * J := by
  field_simp
  ring

theorem cardy_zero_falsifier {A : ℝ} (hA : 0 < A) :
    (2 * Real.pi * (0 : ℝ)) ≠ A / 4 := by
  simp
  positivity

end GppBoyleTurokCardy

#print axioms GppBoyleTurokCardy.boyle_turok_solution
#print axioms GppBoyleTurokCardy.boyle_turok_converse
#print axioms GppBoyleTurokCardy.cardy_extremal
#print axioms GppBoyleTurokCardy.cardy_zero_falsifier
