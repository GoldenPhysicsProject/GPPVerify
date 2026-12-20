/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SewingTwoThreeFinite
import Mathlib.Tactic

/-!
# Alpha one, finite layer

`s = Δ` regardless; mechanism layer. U_τ gauge closed
two-sided: abstract sewing alone cannot pin τ, untwisted
lock forces `α(p) = 1` every prime. Finite form: coupling
function constant one, deviation zero, product over finite
prime set one.
-/

noncomputable section

namespace GppAlphaOneFinite

open Finset in
/-- Finite coupling product. -/
def couplingProd (S : Finset ℕ) (α : ℕ → ℝ) : ℝ :=
  ∏ p ∈ S, α p

theorem couplingProd_const_one (S : Finset ℕ) :
    couplingProd S (fun _ => 1) = 1 := by
  simp [couplingProd]

/-- Untwisted lock coupling datum. -/
structure AlphaOneDatum where
  alpha : ℕ → ℝ
  alpha_eq_one : ∀ p, alpha p = 1

open Finset in
theorem datum_prod (D : AlphaOneDatum) (S : Finset ℕ) :
    couplingProd S D.alpha = 1 := by
  unfold couplingProd
  apply Finset.prod_eq_one
  intro p _
  exact D.alpha_eq_one p

end GppAlphaOneFinite

end

#print axioms GppAlphaOneFinite.datum_prod
