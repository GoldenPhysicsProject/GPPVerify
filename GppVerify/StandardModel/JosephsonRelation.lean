/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Josephson relation, finite exact form

Dynamics joint (Daniel, 2026-12-28). Frequency form
`f = eV/(πħ)` stated: doubling, zero, sign. Derivation prose only.
-/

noncomputable section

namespace GppJosephson

def freq (e V hbar : ℝ) : ℝ := e * V / (Real.pi * hbar)

theorem doubling (e V hbar : ℝ) :
    freq e (2 * V) hbar = 2 * freq e V hbar := by
  unfold freq
  ring

theorem zero (e hbar : ℝ) : freq e 0 hbar = 0 := by
  unfold freq
  simp

theorem sign_flip (e V hbar : ℝ) :
    freq e (-V) hbar = -freq e V hbar := by
  unfold freq
  ring

end GppJosephson

end

#print axioms GppJosephson.doubling
#print axioms GppJosephson.zero
#print axioms GppJosephson.sign_flip
