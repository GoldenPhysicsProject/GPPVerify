/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SpecStackFinite
import Mathlib.Tactic

/-!
# Concrete operator stack, finite layer

`s = Δ` regardless; mechanism layer. Concrete operators,
doubled pair across shadow. Finite form: doubled scaling,
shadow swap commutes.
-/

noncomputable section

namespace GppConcreteOperatorStackFinite

/-- Doubled operator datum. -/
def doubledOp (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a * p.1, a * p.2)

/-- Shadow swap datum. -/
def shadowSwap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, p.1)

theorem doubled_shadow_commutes (a : ℝ) (p : ℝ × ℝ) :
    shadowSwap (doubledOp a p) = doubledOp a (shadowSwap p) := by
  simp [doubledOp, shadowSwap]

theorem shadowSwap_involution (p : ℝ × ℝ) :
    shadowSwap (shadowSwap p) = p := by
  simp [shadowSwap]

end GppConcreteOperatorStackFinite

end

#print axioms GppConcreteOperatorStackFinite.doubled_shadow_commutes
