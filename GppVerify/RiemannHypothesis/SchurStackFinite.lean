/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ThetaKernelStackFinite
import Mathlib.Tactic

/-!
# Schur stack, finite layer

`s = Δ` regardless; mechanism layer. Schur bound
constant positive. Finite form.
-/

noncomputable section

namespace GppSchurStackFinite

/-- Schur datum. -/
structure SchurDatum where
  bound : ℝ
  constant : ℝ
  bound_le : bound ≤ constant
  constant_pos : 0 < constant

theorem schur_bound (S : SchurDatum) :
    S.bound ≤ S.constant :=
  S.bound_le

end GppSchurStackFinite

end

#print axioms GppSchurStackFinite.schur_bound
