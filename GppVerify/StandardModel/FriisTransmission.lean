/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Friis transmission, finite exact scaling

Dynamics joint (Daniel, 2026-12-28). Transmission form stated;
distance, wavelength and gain scaling exact. Antenna prose only.
-/

noncomputable section

namespace GppFriis

def received (Pt Gt Gr lam R : ℝ) : ℝ :=
  Pt * Gt * Gr * (lam / R) ^ 2

theorem double_R (Pt Gt Gr lam R : ℝ) (hR : R ≠ 0) :
    received Pt Gt Gr lam (2 * R) = received Pt Gt Gr lam R / 4 := by
  unfold received
  field_simp
  ring

theorem double_lam (Pt Gt Gr lam R : ℝ) (hR : R ≠ 0) :
    received Pt Gt Gr (2 * lam) R = 4 * received Pt Gt Gr lam R := by
  unfold received
  field_simp
  ring

theorem zero_gain (Pt Gr lam R : ℝ) :
    received Pt 0 Gr lam R = 0 := by
  unfold received
  ring

end GppFriis

end

#print axioms GppFriis.double_R
#print axioms GppFriis.double_lam
#print axioms GppFriis.zero_gain
