/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SpecFinite
import Mathlib.Tactic

/-!
# Concrete operator, finite layer

`s = Δ` regardless; mechanism layer. Daniel: concrete
operators, always real thing. Finite form: doubled
operator pair action, shadow swap commutes, diagonal
eigenvalue preserved.
-/

noncomputable section

namespace GppConcreteOperatorFinite

/-- Doubled operator action on pair. -/
def doubledOp (a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (a * x.1, a * x.2)

/-- Shadow swap. -/
def shadowSwap (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, x.1)

theorem doubled_commutes_shadow (a : ℝ) (x : ℝ × ℝ) :
    shadowSwap (doubledOp a x) =
      doubledOp a (shadowSwap x) := by
  cases x
  rfl

theorem doubled_diagonal (a t : ℝ) :
    doubledOp a (t, t) = (a * t, a * t) := by
  rfl

end GppConcreteOperatorFinite

end

#print axioms GppConcreteOperatorFinite.doubled_commutes_shadow
