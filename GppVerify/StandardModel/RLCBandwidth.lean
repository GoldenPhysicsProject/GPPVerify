/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# RLC bandwidth, finite exact form

Dynamics joint (Daniel, 2026-12-28). Bandwidth form stated;
scaling and quality extraction exact. Circuit prose only.
-/

noncomputable section

namespace GppRLCBandwidth

def bandwidth (R L : ℝ) : ℝ := R / L

theorem double_R {R L : ℝ} (hL : L ≠ 0) :
    bandwidth (2 * R) L = 2 * bandwidth R L := by
  unfold bandwidth
  field_simp
  ring

theorem double_L {R L : ℝ} (hL : L ≠ 0) :
    bandwidth R (2 * L) = bandwidth R L / 2 := by
  unfold bandwidth
  field_simp
  ring

theorem quality {w0 R L : ℝ} (hR : R ≠ 0) (hL : L ≠ 0) :
    w0 / bandwidth R L = w0 * L / R := by
  unfold bandwidth
  field_simp
  ring

end GppRLCBandwidth

end

#print axioms GppRLCBandwidth.double_R
#print axioms GppRLCBandwidth.double_L
#print axioms GppRLCBandwidth.quality
