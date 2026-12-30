/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PacketDensity
import Mathlib.Tactic

/-!
# Shell mass falsifier

Uniform shell mass lower bound is false for arbitrary density:
density supported below shell has zero shell mass
(`shell_mass_zero_of_support_below`), however large total mass
below.  Heuristic reading: actual packet shell mass must use
packet structure beyond total mass, such as frequency spread
from compact support, and uniform shell mass for actual
packets is named obligation with this falsifier as control.
Heuristic reading: shifted control fails prime-lag matching
earlier, at prime step.
-/

noncomputable section

namespace GppShellMass

open MeasureTheory intervalIntegral

/-- Density vanishing on shell has zero shell mass. -/
theorem shell_mass_zero_of_support_below
    (d : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, d t = 0) :
    (∫ t in a..b, d t) = (0 : ℝ) := by
  have h0 : (∫ t in a..b, d t) = ∫ _t in a..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hd t ht
  rw [h0]
  simp

/-- Indicator density below two has zero mass on shell two-three. -/
theorem indicator_shell_mass_zero :
    (∫ t in (2 : ℝ)..3, (if t ≤ 1 then (1 : ℝ) else 0)) = (0 : ℝ) := by
  apply shell_mass_zero_of_support_below _ (by norm_num)
  intro t ht
  rw [if_neg (by linarith [ht.1])]

end GppShellMass

end

#print axioms GppShellMass.shell_mass_zero_of_support_below
#print axioms GppShellMass.indicator_shell_mass_zero
