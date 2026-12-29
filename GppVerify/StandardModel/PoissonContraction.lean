/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Poisson contraction, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Transverse strain form
stated; half, zero and sign cases exact. Materials prose only.
-/

noncomputable section

namespace GppPoissonContraction

def transStrain (nu eps : ℝ) : ℝ := -nu * eps

theorem nu_half (eps : ℝ) : transStrain (1 / 2) eps = -eps / 2 := by
  unfold transStrain
  ring

theorem nu_zero (eps : ℝ) : transStrain 0 eps = 0 := by
  unfold transStrain
  ring

theorem sign_flip (nu eps : ℝ) : transStrain nu (-eps) = -transStrain nu eps := by
  unfold transStrain
  ring

end GppPoissonContraction

end

#print axioms GppPoissonContraction.nu_half
#print axioms GppPoissonContraction.nu_zero
#print axioms GppPoissonContraction.sign_flip
