/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SigmaHalfStackFinite
import Mathlib.Tactic

/-!
# Adelic stack, finite layer

`s = Δ` regardless; mechanism layer. Adelic total
archimedean plus finite places. Finite form.
-/

noncomputable section

namespace GppAdelicStackFinite

/-- Adelic total datum. -/
def adelicTotal (arch finite : ℝ) : ℝ :=
  arch + finite

theorem adelicTotal_comm (a b : ℝ) :
    adelicTotal a b = adelicTotal b a := by
  unfold adelicTotal
  ring

theorem adelicTotal_zero (a : ℝ) :
    adelicTotal a 0 = a := by
  unfold adelicTotal
  ring

end GppAdelicStackFinite

end

#print axioms GppAdelicStackFinite.adelicTotal_comm
