/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.GrowthAssemblyConjectureFinite
import Mathlib.Tactic

/-!
# Density discharge conjecture, finite layer

Touchstone chain, BamBam discharge, Daniel 2026-12-24:
additive plus continuity at 0 epsilon gives
|C x - x C 1| < 2 epsilon, rational q close x,
no named density input. Failure log: unused hypothesis
gate risk collected; rational cast friction point.
`s = Δ` regardless; mechanism layer, finite form.
-/

noncomputable section

namespace GppDensityDischargeConjectureFinite

open GppBoundedAdditiveConjectureFinite

theorem eps_of_continuity {C : ℝ → ℝ}
    (hadd : ∀ x y : ℝ, C (x + y) = C x + C y)
    (hcont : ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, |x| < η → |C x| < ε)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |C x - x * C 1| < 2 * ε := by
  obtain ⟨η, hη, hCη⟩ := hcont ε hε
  set δ := min η (ε / (|C 1| + 1)) with hδdef
  have hδ : 0 < δ := lt_min hη (by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
  have hqx : |(q : ℝ) - x| < δ := by
    rw [abs_sub_lt_iff]
    constructor <;> linarith [hq1, hq2]
  have hxq : |x - q| < η := by
    have h := lt_of_lt_of_le hqx (min_le_left η _)
    rwa [abs_sub_comm] at h
  have hsmall : |C (x - q)| < ε := hCη (x - q) hxq
  have hsplit : C x - x * C 1 = C (x - q) + (q - x) * C 1 := by
    have h1 : C x = C (x - q) + C q := by
      have h := hadd (x - q) q
      rwa [sub_add_cancel] at h
    have h2 : C (q : ℝ) = q * C 1 := additive_rat_linear hadd q
    rw [h1, h2]
    ring
  rw [hsplit]
  have hbound : |(q - x) * C 1| < ε := by
    rw [abs_mul]
    have hqδ : |(q : ℝ) - x| < ε / (|C 1| + 1) :=
      lt_of_lt_of_le hqx (min_le_right η _)
    have hpos : (0 : ℝ) < |C 1| + 1 := by positivity
    have h3 : |(q : ℝ) - x| * (|C 1| + 1)
        < (ε / (|C 1| + 1)) * (|C 1| + 1) :=
      mul_lt_mul_of_pos_right hqδ hpos
    rw [div_mul_cancel₀ ε hpos.ne'] at h3
    have h4 : |(q : ℝ) - x| * |C 1|
        ≤ |(q : ℝ) - x| * (|C 1| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    exact lt_of_le_of_lt h4 h3
  calc |C (x - q) + (q - x) * C 1|
      ≤ |C (x - q)| + |(q - x) * C 1| := abs_add_le _ _
    _ < ε + ε := add_lt_add hsmall hbound
    _ = 2 * ε := by ring

end GppDensityDischargeConjectureFinite

end

#print axioms GppDensityDischargeConjectureFinite.eps_of_continuity
