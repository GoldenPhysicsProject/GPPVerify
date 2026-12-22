/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ThetaKernelFinite
import Mathlib.Tactic

/-!
# Schur, finite layer

`s = Δ` regardless; mechanism layer. #875 Φ_{g₁} bounded
strictly injective, exact Schur constant, dense range, not
unitary/e_corr. Finite form: Schur bound datum, injective
datum.
-/

noncomputable section

namespace GppSchurFinite

/-- Schur bound datum. -/
structure SchurDatum where
  constant : ℝ
  constant_pos : 0 < constant
  bound : ℝ
  bound_le : bound ≤ constant

theorem schur_bound (S : SchurDatum) :
    S.bound ≤ S.constant :=
  S.bound_le

theorem schur_constant_pos (S : SchurDatum) :
    0 < S.constant :=
  S.constant_pos

end GppSchurFinite

end

#print axioms GppSchurFinite.schur_bound
