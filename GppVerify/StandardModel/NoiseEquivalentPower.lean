/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Noise equivalent power, finite exact cases

Dynamics joint (Daniel, 2026-12-28). NEP form stated;
unit, double and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppNoiseEquivalentPower

def nep (noise resp : ℝ) : ℝ := noise / resp

theorem unit (resp : ℝ) (h : resp ≠ 0) : nep resp resp = 1 := by
  unfold nep
  exact div_self h

theorem double (resp : ℝ) (h : resp ≠ 0) : nep (2 * resp) resp = 2 := by
  unfold nep
  field_simp

theorem extract (noise resp : ℝ) (h : resp ≠ 0) : nep noise resp * resp = noise := by
  unfold nep
  exact div_mul_cancel₀ noise h

end GppNoiseEquivalentPower

end

#print axioms GppNoiseEquivalentPower.unit
#print axioms GppNoiseEquivalentPower.double
#print axioms GppNoiseEquivalentPower.extract
