/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PoleAddressFinite
import Mathlib.Tactic

/-!
# Boundary-CPT reality, finite layer

`s = Δ` regardless; mechanism layer. Shadow is boundary
CPT in full: second hologram negative against positive,
little t flips helicity, both descriptions one thing.
Reality clause: CPT-fixed datum is real, imaginary part
zero, pole address pinned. Finite form exact; deriving
clause from sewing is open joint.
-/

noncomputable section

namespace GppBoundaryCPTRealityFinite

/-- CPT action on address: conjugate. -/
def cptAction (z : ℂ) : ℂ :=
  starRingEnd ℂ z

theorem cptAction_cptAction (z : ℂ) :
    cptAction (cptAction z) = z := by
  simp [cptAction]

/-- CPT-fixed exactly real. -/
theorem cpt_fixed_iff (z : ℂ) :
    cptAction z = z ↔ z.im = 0 := by
  unfold cptAction
  exact Complex.conj_eq_iff_im

/-- Twisted joint CPT-fixed exactly untwisted. -/
theorem twisted_cpt_fixed_iff (τ : ℝ) :
    cptAction (1 + Complex.I * (τ : ℂ)) =
      1 + Complex.I * (τ : ℂ) ↔ τ = 0 := by
  rw [cpt_fixed_iff]
  simp

end GppBoundaryCPTRealityFinite

end

#print axioms GppBoundaryCPTRealityFinite.twisted_cpt_fixed_iff
