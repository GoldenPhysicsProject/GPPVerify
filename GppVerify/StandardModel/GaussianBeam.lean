/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Gaussian beam squared, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Squared form stated;
waist, Rayleigh and sign cases exact. Optics prose only.
-/

noncomputable section

namespace GppGaussianBeam

def squared (w0 z zR : ℝ) : ℝ := w0 ^ 2 * (1 + (z / zR) ^ 2)

theorem waist (w0 zR : ℝ) : squared w0 0 zR = w0 ^ 2 := by
  unfold squared
  ring

theorem rayleigh (w0 zR : ℝ) (h : zR ≠ 0) : squared w0 zR zR = 2 * w0 ^ 2 := by
  unfold squared
  field_simp
  ring

theorem sign (w0 z zR : ℝ) : squared w0 (-z) zR = squared w0 z zR := by
  unfold squared
  ring

end GppGaussianBeam

end

#print axioms GppGaussianBeam.waist
#print axioms GppGaussianBeam.rayleigh
#print axioms GppGaussianBeam.sign
