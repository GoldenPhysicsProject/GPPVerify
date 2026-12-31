/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ActualPackets
import Mathlib.Tactic

/-!
# Uniformity falsifier

Shell mass scales with density (`shell_mass_smul`), so no
positive uniform shell mass bound holds across unnormalized
packets: scaling packet down scales every shell mass down.
Heuristic reading: uniformity must be stated after packet
normalization, such as fixed total mass or fixed moment data,
and even then support-below falsifier shows shell location
matters; normalized uniform shell mass for actual packets is
named obligation.  Heuristic reading: shifted control fails
prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppUniformityFalsifier

open MeasureTheory intervalIntegral

/-- Shell mass scales with density. -/
theorem shell_mass_smul (d : ℝ → ℝ) (c a b : ℝ) :
    (∫ t in a..b, c * d t) = c * ∫ t in a..b, d t :=
  intervalIntegral.integral_const_mul c d

/-- No positive uniform shell mass across scaled densities. -/
theorem no_uniform_shell_mass_of_scaling
    (d : ℝ → ℝ) {a b m : ℝ} (hm : 0 < m)
    (hbound : ∀ c : ℝ, 0 < c → m ≤ ∫ t in a..b, c * d t) :
    False := by
  have h1 := hbound 1 one_pos
  have hmass : (∫ t in a..b, d t) = ∫ t in a..b, (1 : ℝ) * d t := by
    simp
  have hpos : 0 < ∫ t in a..b, d t := by
    rw [hmass]; linarith
  set c : ℝ := m / (2 * ∫ t in a..b, d t) with hc
  have hcpos : 0 < c := by
    rw [hc]; positivity
  have h2 := hbound c hcpos
  rw [shell_mass_smul] at h2
  have hval : c * (∫ t in a..b, d t) = m / 2 := by
    rw [hc]
    field_simp
  rw [hval] at h2
  linarith

end GppUniformityFalsifier

end

#print axioms GppUniformityFalsifier.shell_mass_smul
#print axioms GppUniformityFalsifier.no_uniform_shell_mass_of_scaling
