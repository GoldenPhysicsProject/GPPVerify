/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Phonon chain dispersion, finite exact form

Dynamics joint (Daniel, 2026-12-28). Frequency form stated;
centre, boundary, doubling and bound exact. Lattice derivation
prose only.
-/

noncomputable section

namespace GppPhononChain

def freq (w0 s : ℝ) : ℝ := 2 * w0 * s

theorem centre (w0 : ℝ) : freq w0 0 = 0 := by
  unfold freq
  ring

theorem boundary (w0 : ℝ) : freq w0 1 = 2 * w0 := by
  unfold freq
  ring

theorem doubling (w0 s : ℝ) :
    freq (2 * w0) s = 2 * freq w0 s := by
  unfold freq
  ring

theorem bound {w0 s : ℝ} (hw : 0 ≤ w0) (hs : s ≤ 1) :
    freq w0 s ≤ 2 * w0 := by
  unfold freq
  nlinarith

end GppPhononChain

end

#print axioms GppPhononChain.centre
#print axioms GppPhononChain.boundary
#print axioms GppPhononChain.doubling
#print axioms GppPhononChain.bound
