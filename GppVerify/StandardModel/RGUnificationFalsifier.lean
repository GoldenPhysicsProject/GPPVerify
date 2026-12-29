/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import Mathlib.Tactic

/-!
# One-loop RG unification, quantified

Gauge dynamics is where the spectrum stops being kinematics: the
couplings run, and the running is forced by the field content. At one
loop the beta coefficients of the Standard Model gauge factors, with
hypercharge in grand-unified normalization, are the exact rationals
`b₁ = 41 / 10`, `b₂ = -19 / 6`, `b₃ = -7`, and the inverse couplings
run linearly in the reduced scale `t = log (μ / M_Z) / (2π)`:

  `αᵢ⁻¹(μ) = αᵢ⁻¹(M_Z) - bᵢ t`.

That the plain Standard Model couplings miss each other at one loop
is textbook. What earns this module its place is the quantified
version, proved over the whole measured-input uncertainty box rather
than at asserted central values:

* the pairwise crossing scales are strictly ordered over the box;
* at the would-be hypercharge-weak meeting point, the strong inverse
  coupling misses the meeting value by more than `4` units of
  `α⁻¹` over the box — that is the size of threshold correction
  `Δα⁻¹` new physics would have to supply to force one meeting;
* the MSSM beta coefficients `(33/5, 1, -3)` are the control case:
  at central inputs their crossings nearly meet, mismatch under
  `1 / 50` of a reduced unit, two orders of magnitude tighter.

Inputs, as named hypotheses with intervals (PDG values at `M_Z`,
intervals widened well past quoted errors): `α_em⁻¹ ∈ [127.9, 128]`
(central `127.93`), `sin²θ_W ∈ [0.230, 0.232]` (central `0.2312`),
`α_s ∈ [0.117, 0.119]` (central `0.1180 ± 0.0009`). The derived
inverse couplings at `M_Z` then lie in the boxes used below:
`α₁⁻¹ = (3/5)(1 - sin²θ_W) α_em⁻¹ ∈ [58.9, 59.2]`,
`α₂⁻¹ = sin²θ_W α_em⁻¹ ∈ [29.4, 29.7]`,
`α₃⁻¹ = 1 / α_s ∈ [8.4, 8.6]`. Falsifier: measured inputs moving
outside these boxes enough to close a gap of more than `4` units of
`α⁻¹` would kill the no-go; nothing at current precision comes
close.
-/

noncomputable section

namespace GppRGUnificationFalsifier

/-- One-loop beta coefficient, hypercharge in GUT normalization. -/
def b1 : ℚ := 41 / 10

/-- One-loop beta coefficient, weak `SU(2)`. -/
def b2 : ℚ := -19 / 6

/-- One-loop beta coefficient, colour `SU(3)`: `-11 + (2/3) n_f` at
six flavours. -/
def b3 : ℚ := -11 + (2 / 3) * 6

theorem b3_eq : b3 = -7 := by norm_num [b3]

/-- Reduced pairwise crossing scale: the `t` at which inverse
couplings `ai, aj` with beta coefficients `bi, bj` meet. -/
def crossing (ai aj bi bj : ℚ) : ℚ := (ai - aj) / (bi - bj)

/-- Crossings strictly ordered over the whole input box: for every
`α₁⁻¹ ∈ [58.9, 59.2]`, `α₂⁻¹ ∈ [29.4, 29.7]`, `α₃⁻¹ ∈ [8.4, 8.6]`
at `M_Z`, the hypercharge-weak crossing precedes the
hypercharge-colour crossing, which precedes the weak-colour crossing.
No single scale meets all three, anywhere in the box. -/
theorem crossings_ordered_over_box {a1 a2 a3 : ℚ}
    (h1 : 589 / 10 ≤ a1 ∧ a1 ≤ 592 / 10)
    (h2 : 294 / 10 ≤ a2 ∧ a2 ≤ 297 / 10)
    (h3 : 84 / 10 ≤ a3 ∧ a3 ≤ 86 / 10) :
    crossing a1 a2 b1 b2 < crossing a1 a3 b1 b3
    ∧ crossing a1 a3 b1 b3 < crossing a2 a3 b2 b3 := by
  constructor
  · rw [crossing, crossing, div_lt_div_iff₀ (by norm_num [b1, b2])
      (by norm_num [b1, b3])]
    norm_num [b1, b2, b3]
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · rw [crossing, crossing, div_lt_div_iff₀ (by norm_num [b1, b3])
      (by norm_num [b2, b3])]
    norm_num [b1, b2, b3]
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The threshold correction needed, quantified over the box: at the
hypercharge-weak crossing scale, the meeting value of `α⁻¹` exceeds
the strong inverse coupling there by more than `4`. Forcing a single
meeting requires new thresholds supplying `Δα⁻¹ > 4`, against a
meeting value near `42` — a ten-percent correction, not a detail. -/
theorem threshold_correction_gt_four_over_box {a1 a2 a3 : ℚ}
    (h1 : 589 / 10 ≤ a1 ∧ a1 ≤ 592 / 10)
    (h2 : 294 / 10 ≤ a2 ∧ a2 ≤ 297 / 10)
    (h3 : 84 / 10 ≤ a3 ∧ a3 ≤ 86 / 10) :
    4 < (a1 - b1 * crossing a1 a2 b1 b2)
      - (a3 - b3 * crossing a1 a2 b1 b2) := by
  rw [crossing]
  norm_num [b1, b2, b3]
  linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- No common unification scale over the box: a single reduced scale
making all three inverse couplings equal would force the pairwise
crossings to coincide, contradicting the strict ordering. -/
theorem no_common_scale_over_box {a1 a2 a3 : ℚ}
    (h1 : 589 / 10 ≤ a1 ∧ a1 ≤ 592 / 10)
    (h2 : 294 / 10 ≤ a2 ∧ a2 ≤ 297 / 10)
    (h3 : 84 / 10 ≤ a3 ∧ a3 ≤ 86 / 10)
    (t : ℚ)
    (h12 : a1 - b1 * t = a2 - b2 * t)
    (h13 : a1 - b1 * t = a3 - b3 * t) : False := by
  have e12 : t = crossing a1 a2 b1 b2 := by
    rw [crossing]
    field_simp [b1, b2]
    norm_num [b1, b2] at h12 ⊢
    linarith [h12]
  have e13 : t = crossing a1 a3 b1 b3 := by
    rw [crossing]
    field_simp [b1, b3]
    norm_num [b1, b3] at h13 ⊢
    linarith [h13]
  have hlt := (crossings_ordered_over_box h1 h2 h3).1
  rw [← e12, ← e13] at hlt
  exact lt_irrefl t hlt

/-- MSSM control at central inputs: with beta coefficients
`(33/5, 1, -3)` and central inverse couplings
`α₁⁻¹ = 59.04`, `α₂⁻¹ = 29.56`, `α₃⁻¹ = 8.47`, the outermost
crossings differ by less than `1 / 50` of a reduced unit. The control
nearly meets in crossing-scale units; the Standard Model miss is
measured separately, in `α⁻¹` units, at more than `4`. Two different
units, two different statements; the contrast is the content. -/
theorem mssm_control_nearly_meets :
    crossing (2956 / 100) (847 / 100) 1 (-3)
      - crossing (5904 / 100) (2956 / 100) (33 / 5) 1
    < 1 / 50 := by
  norm_num [crossing]

end GppRGUnificationFalsifier

end

#print axioms GppRGUnificationFalsifier.crossings_ordered_over_box
#print axioms GppRGUnificationFalsifier.threshold_correction_gt_four_over_box
#print axioms GppRGUnificationFalsifier.no_common_scale_over_box
#print axioms GppRGUnificationFalsifier.mssm_control_nearly_meets
