/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import Mathlib.Tactic

/-!
# Strong CP quantified: the θ̄ bound from the neutron EDM

Dynamics joint. QCD admits a CP-violating angle `θ̄`, a priori an
`O(1)` angle. The neutron electric dipole moment is linear in it,
`d_n = c · θ̄`, with theory coefficient `c` in the interval
`[1, 3] × 10⁻¹⁶ e·cm` (chiral perturbation theory / lattice range,
stated as an interval hypothesis, not a point value). The PDG bound
`|d_n| < 1.8 × 10⁻²⁶ e·cm` then forces `|θ̄| < 1.8 × 10⁻¹⁰` over
the whole coefficient interval — ten orders of magnitude below its
natural size. That quantified tuning is the strong CP problem,
stated exactly; "θ̄ is just small" is not an explanation at this
number.

Prior label: under a uniform prior on `θ̄ ∈ [-π, π]`, the allowed
window has prior probability below `10⁻⁹`. The probability claim
is prior-dependent and labelled as such; the bound itself is not.

Mechanism candidates only, none claimed: Peccei–Quinn axion
(predicts a particle with mass–coupling relation, falsifiable in
haloscopes), massless up quark (excluded: lattice `m_u` interval
`[1.7, 2.7] MeV` is bounded away from zero, formalized below as
the interval statement), Nelson–Barr spontaneous CP. Falsifier:
an EDM discovery implying larger `θ̄`, or axion exclusion across
the predicted window, kills the respective mechanism; the bound
stands regardless.
-/

noncomputable section

namespace GppStrongCP

/-- The θ̄ bound over the whole coefficient interval: from
`|d_n| ≤ 1.8 × 10⁻²⁶` and `d_n = c θ̄`, `c ∈ [10⁻¹⁶, 3×10⁻¹⁶]`
(in `e·cm` units scaled by `10²⁶`: `|d| ≤ 18/10`, `c ∈ [10¹⁰,
3×10¹⁰]` in scaled units), conclude `|θ̄| < 2 × 10⁻¹⁰`. -/
theorem theta_bound {d c θ : ℝ}
    (hd : |d| ≤ 18 / 10)
    (hc : 10 ^ 10 ≤ c ∧ c ≤ 3 * 10 ^ 10)
    (h : d = c * θ) :
    |θ| < 2 / 10 ^ 10 := by
  have hcpos : (0:ℝ) < c := by linarith [hc.1]
  have h1 : c * |θ| ≤ 18 / 10 := by
    have : c * |θ| = |c * θ| := by
      rw [abs_mul, abs_of_pos hcpos]
    rw [this, ← h]; exact hd
  have h2 : (10:ℝ) ^ 10 * |θ| ≤ c * |θ| :=
    mul_le_mul_of_nonneg_right hc.1 (abs_nonneg θ)
  have hpow : (0:ℝ) < 10 ^ 10 := by norm_num
  have h3 : (10:ℝ) ^ 10 * |θ| ≤ 18 / 10 := le_trans h2 h1
  have h4 : (10:ℝ) ^ 10 * |θ| < (10:ℝ) ^ 10 * (2 / 10 ^ 10) := by
    rw [mul_div_cancel₀ _ (ne_of_gt hpow)]
    linarith [h3]
  exact lt_of_mul_lt_mul_left h4 hpow.le

/-- Tuning quantified: the allowed window `|θ̄| < 2×10⁻¹⁰` inside
the a priori range `[-π, π]` (width `2π > 6`) has relative width
below `10⁻⁹`. Prior-dependent label: this is the uniform-prior
probability of the window, stated as arithmetic on widths. -/
theorem window_relative_width :
    (2 * (2 / 10 ^ 10 : ℝ)) / 6 < 1 / 10 ^ 9 := by norm_num

/-- Massless-up-quark solution excluded at interval scope: lattice
`m_u ∈ [1.7, 2.7] MeV` is bounded away from zero by `1.7 MeV`. -/
theorem up_quark_not_massless {mu : ℝ}
    (hmu : 17 / 10 ≤ mu ∧ mu ≤ 27 / 10) :
    17 / 10 ≤ mu ∧ mu ≠ 0 := by
  exact ⟨hmu.1, by linarith [hmu.1]⟩

end GppStrongCP

end

#print axioms GppStrongCP.theta_bound
#print axioms GppStrongCP.window_relative_width
#print axioms GppStrongCP.up_quark_not_massless
