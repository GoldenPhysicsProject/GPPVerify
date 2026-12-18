/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.JointEigenfunction
import Mathlib.Tactic

/-!
# Boundary CPT orbit

Daniel, 2026-12-18: the shadow is boundary CPT. It makes a
second hologram, negative right negative against positive left
positive; both are equally valid descriptions of one thing. A
positron literally is an electron going backward in time and
vice versa, so the whole critical strip is folded and
everything on the left literally is everything on the right.
RH is all four together: `s` with `1 - s`, `s̄` with `1 - s̄`,
conjugation pairing the rows; every zero's orbit collapsed
onto the fold. The fold is not a second time dimension; it is
the other end of the same time dimension, past of one side
future of the other. Little `t` is the `t` in CPT; big `T` is
thermodynamic reversal.
-/

noncomputable section

namespace GppBoundaryCPTOrbit

/-- Shadow: boundary CPT, `s ↦ 1 - s`. -/
def shadow (s : ℂ) : ℂ := 1 - s

/-- Conjugation pairing the rows. -/
def conjPair (s : ℂ) : ℂ := starRingEnd ℂ s

theorem shadow_shadow (s : ℂ) : shadow (shadow s) = s := by
  simp [shadow]

theorem conjPair_conjPair (s : ℂ) :
    conjPair (conjPair s) = s := by
  simp [conjPair]

/-- Shadow and conjugation commute: the Klein four of the
zero orbit `s, 1 - s, s̄, 1 - s̄`. -/
theorem shadow_conjPair_comm (s : ℂ) :
    shadow (conjPair s) = conjPair (shadow s) := by
  simp [shadow, conjPair, map_sub]

/-- On the fold the orbit collapses to a conjugate pair:
`Re s = 1 / 2` iff `shadow s = s̄`. Left literally is right. -/
theorem shadow_eq_conj_iff (s : ℂ) :
    shadow s = conjPair s ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    simp [shadow, conjPair] at hre
    linarith
  · intro h
    apply Complex.ext
    · simp [shadow, conjPair]
      linarith
    · simp [shadow, conjPair]

/-- Off the fold the four orbit points are genuinely distinct
in real part: shadow flips `Re s` to `1 - Re s`. -/
theorem shadow_re (s : ℂ) : (shadow s).re = 1 - s.re := by
  simp [shadow]

/-- The orbit's real parts pair to one: `Re s + Re (shadow s)
= 1`. Infinity is the space of one. -/
theorem re_add_shadow_re (s : ℂ) :
    s.re + (shadow s).re = 1 := by
  simp [shadow]

/-- Past of one side is future of the other: shadow reverses
the sign of the displacement from the fold. -/
theorem shadow_displacement (s : ℂ) :
    (shadow s).re - 1 / 2 = -(s.re - 1 / 2) := by
  simp [shadow]
  ring

end GppBoundaryCPTOrbit

end

#print axioms GppBoundaryCPTOrbit.shadow_eq_conj_iff
#print axioms GppBoundaryCPTOrbit.shadow_conjPair_comm
