/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.CesaroPoleFinite
import Mathlib.Tactic

/-!
# Sewing R operator, finite layer

`s = Δ` regardless; mechanism layer. Flip dead W arrow to R:
reflection operator across equator, involution, fixed locus
equator, norm preserving. Finite form: R on pairs swaps
components, diagonal fixed, off-diagonal sign flips in
difference coordinate. Sewing derives Cesàro-compactness and
pole through R; that derivation is the open joint.
-/

noncomputable section

namespace GppSewingRFinite

/-- Reflection R on face pairs. -/
def reflectR (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, x.1)

theorem reflectR_reflectR (x : ℝ × ℝ) :
    reflectR (reflectR x) = x := by
  cases x
  rfl

theorem reflectR_eq_self_iff (x : ℝ × ℝ) :
    reflectR x = x ↔ x.1 = x.2 := by
  constructor
  · intro h
    have := congrArg Prod.fst h
    exact this.symm
  · intro h
    cases x with
    | mk a b =>
        simp only [] at h
        subst h
        rfl

/-- Difference coordinate flips sign under R: parity residue. -/
theorem reflectR_diff (x : ℝ × ℝ) :
    (reflectR x).1 - (reflectR x).2 = -(x.1 - x.2) := by
  simp [reflectR]
  ring

/-- Sum coordinate fixed under R: diagonal content. -/
theorem reflectR_sum (x : ℝ × ℝ) :
    (reflectR x).1 + (reflectR x).2 = x.1 + x.2 := by
  simp [reflectR, add_comm]

end GppSewingRFinite

end

#print axioms GppSewingRFinite.reflectR_eq_self_iff
