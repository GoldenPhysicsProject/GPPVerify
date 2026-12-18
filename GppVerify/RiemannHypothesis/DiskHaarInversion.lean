/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.DecimationOperators
import Mathlib.Tactic

/-!
# Disk/Haar form of the fold

Daniel, 2026-12-18: the critical line is the unit circle, the
left side is the interior, the right side is the exterior
infinite plane, and Haar invariance makes infinity compact in
effect because the exterior is exactly the interior viewed from
the other side of the circle. In `w = s / (1 - s)`: `Re s < 1/2`
iff `|w| < 1`, the critical line is `|w| = 1`, `Re s > 1/2` iff
`|w| > 1`, `s = 0` maps to `0`, `s = 1` maps to infinity, and
the shadow `s ↦ 1 - s` is inversion `w ↦ 1 / w`. The Haar
density `d²w / |w|²` is inversion-invariant. `s = Δ` regardless;
this is the mechanism layer for how prime defects force the
zero spectrum onto the unit circle.
-/

noncomputable section

namespace GppDiskHaarInversion

/-- The disk coordinate `w = s / (1 - s)`. -/
def wOf (s : ℂ) : ℂ := s / (1 - s)

/-- Shadow is inversion: `w(1 - s) = 1 / w(s)`. -/
theorem wOf_shadow (s : ℂ) (hs : s ≠ 0) (h1 : s ≠ 1) :
    wOf (1 - s) = 1 / wOf s := by
  unfold wOf
  field_simp
  exact mul_inv_cancel₀ hs

/-- `s = 0` maps to the origin. -/
theorem wOf_zero : wOf 0 = 0 := by simp [wOf]

/-- Norm comparison is exactly the half-plane comparison:
`|s| = |1 - s|` iff `Re s = 1 / 2`. -/
theorem norm_eq_iff_re_half (s : ℂ) :
    ‖s‖ = ‖1 - s‖ ↔ s.re = 1 / 2 := by
  have h : ‖s‖ = ‖1 - s‖ ↔ Complex.normSq s = Complex.normSq (1 - s) := by
    constructor
    · intro h
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]
    · intro h
      have h2 : ‖s‖ ^ 2 = ‖1 - s‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        exact h
      rcases (sq_eq_sq_iff_eq_or_eq_neg).mp h2 with h3 | h3
      · exact h3
      · have h4 : ‖s‖ + ‖1 - s‖ = 0 := by linarith
        have h5 : ‖s‖ = 0 :=
          (add_eq_zero_iff_of_nonneg (norm_nonneg s)
            (norm_nonneg (1 - s))).mp h4 |>.1
        have h6 : ‖1 - s‖ = 0 :=
          (add_eq_zero_iff_of_nonneg (norm_nonneg s)
            (norm_nonneg (1 - s))).mp h4 |>.2
        rw [h5, h6]
  rw [h]
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  constructor <;> intro h <;> linarith [h]

/-- The critical line is the unit circle in disk coordinates. -/
theorem norm_wOf_eq_one_iff (s : ℂ) (h1 : s ≠ 1) :
    ‖wOf s‖ = 1 ↔ s.re = 1 / 2 := by
  unfold wOf
  rw [norm_div, div_eq_one_iff_eq
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h1)))]
  exact norm_eq_iff_re_half s

/-- Interior is the left half-plane. -/
theorem norm_wOf_lt_one_iff (s : ℂ) (h1 : s ≠ 1) :
    ‖wOf s‖ < 1 ↔ s.re < 1 / 2 := by
  have hpos : 0 < ‖1 - s‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    exact Ne.symm h1
  unfold wOf
  rw [norm_div, div_lt_one hpos]
  have hsq : ‖s‖ < ‖1 - s‖ ↔ ‖s‖ ^ 2 < ‖1 - s‖ ^ 2 := by
    constructor
    · intro h
      nlinarith [h, norm_nonneg s, norm_nonneg (1 - s),
        mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos (norm_nonneg s) hpos)]
    · intro h
      by_contra hle
      push_neg at hle
      nlinarith [hle, norm_nonneg s, norm_nonneg (1 - s), h]
  rw [hsq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  constructor <;> intro h <;> nlinarith [h]

/-- Exterior is the right half-plane: infinity is the exterior
viewed from the anti-origin. -/
theorem norm_wOf_gt_one_iff (s : ℂ) (h1 : s ≠ 1) :
    1 < ‖wOf s‖ ↔ 1 / 2 < s.re := by
  have hpos : 0 < ‖1 - s‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    exact Ne.symm h1
  unfold wOf
  rw [norm_div, one_lt_div hpos]
  have hsq : ‖1 - s‖ < ‖s‖ ↔ ‖1 - s‖ ^ 2 < ‖s‖ ^ 2 := by
    constructor
    · intro h
      nlinarith [h, norm_nonneg s, norm_nonneg (1 - s),
        mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hpos (norm_nonneg s))]
    · intro h
      by_contra hle
      push_neg at hle
      nlinarith [hle, norm_nonneg s, norm_nonneg (1 - s), h]
  rw [hsq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  constructor <;> intro h <;> nlinarith [h]

/-- Haar density coefficient under inversion: the Jacobian
factor `1 / |w|⁴` of `w ↦ 1 / w` exactly cancels the density
ratio, so `d²w / |w|²` is inversion-invariant. Finite form:
`(1 / |1/w|²) * (1 / |w|⁴) = 1 / |w|²`. -/
theorem haar_density_inversion (w : ℂ) (hw : w ≠ 0) :
    (1 / ‖1 / w‖ ^ 2) * (1 / ‖w‖ ^ 4) = 1 / ‖w‖ ^ 2 := by
  rw [norm_div, norm_one]
  field_simp
  exact mul_inv_cancel₀ hs

/-- Spread operator: the adjoint-side correspondence of
decimation. `(S_p a)(m) = a(m/p)` when `p ∣ m`, else `0`. -/
def spread (p : ℕ) (a : ℕ → ℂ) : ℕ → ℂ :=
  fun m => if p ∣ m then a (m / p) else 0

open GppDecimationOperators in
/-- `D_p ∘ S_p = id`: decimation after spreading recovers the
coefficients exactly. -/
theorem decimate_spread (p : ℕ) (hp : 0 < p) (a : ℕ → ℂ) :
    decimate p (spread p a) = a := by
  funext n
  simp [decimate, spread, Nat.mul_div_cancel_left n hp]

open GppDecimationOperators in
/-- `S_p ∘ D_p` is the projection onto multiples of `p`: the
spectator kernel is exactly what decimation forgets. Unitarity
of the defect therefore lives on the joint spectral side, after
the spectator directions are quotiented by the Haar inner
product, not on raw coefficient sequences. -/
theorem spread_decimate_apply (p : ℕ) (hp : 0 < p) (a : ℕ → ℂ)
    (m : ℕ) :
    spread p (decimate p a) m =
      if p ∣ m then a m else 0 := by
  by_cases hm : p ∣ m
  · obtain ⟨k, hk⟩ := hm
    simp [spread, decimate, hk, Nat.mul_div_cancel_left k hp]
  · simp [spread, hm]

end GppDiskHaarInversion

end

#print axioms GppDiskHaarInversion.norm_wOf_eq_one_iff
#print axioms GppDiskHaarInversion.haar_density_inversion
#print axioms GppDiskHaarInversion.decimate_spread
