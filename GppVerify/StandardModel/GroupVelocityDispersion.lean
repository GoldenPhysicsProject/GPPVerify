/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Group velocity from dispersion, finite exact form

Dynamics joint (Daniel, 2026-12-28). Phase and group velocity
forms stated; product, massless value, zero-wavevector control
exact. Derivation prose only.
-/

noncomputable section

namespace GppGroupVelocity

def vPhase (ω k : ℝ) : ℝ := ω / k
def vGroup (c k ω : ℝ) : ℝ := c ^ 2 * k / ω

theorem product {c k ω : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0) :
    vPhase ω k * vGroup c k ω = c ^ 2 := by
  unfold vPhase vGroup
  field_simp
  ring

theorem massless {c k : ℝ} (hk : k ≠ 0) :
    vGroup c k (c * k) = c := by
  unfold vGroup
  field_simp
  ring

theorem control_zero_k (c ω : ℝ) : vGroup c 0 ω = 0 := by
  unfold vGroup
  simp

end GppGroupVelocity

end

#print axioms GppGroupVelocity.product
#print axioms GppGroupVelocity.massless
#print axioms GppGroupVelocity.control_zero_k
