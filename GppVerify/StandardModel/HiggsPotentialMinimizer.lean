/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Higgs potential minimizer, finite exact algebra

Dynamics joint (Daniel, 2026-12-28). With `r = |φ|² ≥ 0`,
`V(r) = -μ² r + λ r²`, `μ² > 0`, `λ > 0`: completing the square gives
the unique minimizer `r* = μ² / (2λ)`. Convention stated explicitly:
doublet normalization `|φ|² = v² / 2`, hence `v² = μ² / λ`. The scale
`v = 246 GeV` is an input fixing `μ² / λ`, not derived here; Yukawa
values are the next joint. Controls: `λ < 0`, or `λ = 0` with `μ² > 0`, is unbounded below and
`μ² ≤ 0` puts the minimum at the origin, no symmetry breaking.
-/

noncomputable section

namespace GppHiggs

/-- Higgs potential in `r = |φ|²`. -/
def potential (mu2 lam r : ℝ) : ℝ := -mu2 * r + lam * r ^ 2

/-- **Completing the square, exact identity.** -/
theorem potential_complete_square {mu2 lam : ℝ} (hlam : lam ≠ 0) (r : ℝ) :
    potential mu2 lam r =
      lam * (r - mu2 / (2 * lam)) ^ 2 - mu2 ^ 2 / (4 * lam) := by
  unfold potential
  field_simp
  ring

/-- **Unique minimizer:** `r* = μ² / (2λ)` minimizes `V` over all real
`r`, with equality only at `r*`. -/
theorem minimizer_unique {mu2 lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    potential mu2 lam (mu2 / (2 * lam)) ≤ potential mu2 lam r ∧
      (potential mu2 lam r = potential mu2 lam (mu2 / (2 * lam)) →
        r = mu2 / (2 * lam)) := by
  have h1 := @potential_complete_square mu2 lam hlam.ne' r
  have h2 := @potential_complete_square mu2 lam hlam.ne' (mu2 / (2 * lam))
  rw [sub_self] at h2
  have hsq : 0 ≤ lam * (r - mu2 / (2 * lam)) ^ 2 :=
    mul_nonneg hlam.le (sq_nonneg _)
  constructor
  · rw [h1, h2]
    nlinarith [hsq]
  · intro heq
    rw [h1, h2] at heq
    have hzero : lam * (r - mu2 / (2 * lam)) ^ 2 = 0 := by
      nlinarith [heq]
    have hpow : (r - mu2 / (2 * lam)) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hlam.ne'
    have hsub : r - mu2 / (2 * lam) = 0 :=
      pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hpow
    linarith

/-- **Doublet convention:** `v² = 2 r* = μ² / λ`. -/
theorem vev_sq {mu2 lam : ℝ} (hlam : lam ≠ 0) :
    2 * (mu2 / (2 * lam)) = mu2 / lam := by
  field_simp

/-- **Radial curvature:** `V` as a function of the real field `φ` with
`r = φ² / 2` has second-order coefficient `μ²` at the minimum, i.e.
`m_h² = 2 μ²` in the convention `V = V₀ + (m_h² / 2) h² + ⋯`. Exact
algebraic form: the quartic in `h` around `v` with `v² = μ² / λ`. -/
theorem radial_expansion {mu2 lam v h : ℝ} (hv : v ^ 2 = mu2 / lam)
    (hlam : lam ≠ 0) :
    potential mu2 lam ((v + h) ^ 2 / 2) =
      potential mu2 lam (v ^ 2 / 2) + mu2 * h ^ 2 +
        lam * v * h ^ 3 + lam / 4 * h ^ 4 := by
  unfold potential
  have hmu : mu2 = lam * v ^ 2 := by
    rw [hv]; field_simp
  rw [hmu]
  ring

/-- **Control, no symmetry breaking:** if `μ² ≤ 0` and `λ > 0`, the
minimum over `r ≥ 0` is at the origin. -/
theorem no_ssb_of_mu2_nonpos {mu2 lam r : ℝ} (hmu : mu2 ≤ 0)
    (hlam : 0 < lam) (hr : 0 ≤ r) :
    potential mu2 lam 0 ≤ potential mu2 lam r := by
  unfold potential
  simp
  have h1 : 0 ≤ -mu2 * r := mul_nonneg (by linarith) hr
  have h2 : 0 ≤ lam * r ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
  linarith

/-- **Control, unbounded below:** if `λ < 0`, or `λ = 0` with
`μ² > 0`, then for every bound `B` some `r` has `V(r) < B`. -/
theorem unbounded_below {mu2 lam : ℝ}
    (h : lam < 0 ∨ (lam = 0 ∧ 0 < mu2)) (B : ℝ) :
    ∃ r : ℝ, potential mu2 lam r < B := by
  rcases h with hlam | ⟨hlam, hmu⟩
  · refine ⟨(|B| + |mu2| + 1) / (-lam) + 1, ?_⟩
    unfold potential
    set r := (|B| + |mu2| + 1) / (-lam) + 1 with hr
    have hpos : 0 < -lam := by linarith
    have hr1 : 1 ≤ r := by
      rw [hr]
      have hnn : 0 ≤ (|B| + |mu2| + 1) / (-lam) := by positivity
      linarith
    have hprod : (-lam) * (r - 1) = |B| + |mu2| + 1 := by
      rw [hr]
      have hlam' : lam ≠ 0 := ne_of_lt hlam
      field_simp
      ring
    have hexpand : (-lam) * r = |B| + |mu2| + 1 + (-lam) := by
      nlinarith [hprod]
    have hquad : lam * r ^ 2 = -r * (|B| + |mu2| + 1 + (-lam)) := by
      nlinarith [hexpand]
    rw [hquad]
    nlinarith [hr1, le_abs_self B, le_abs_self mu2, neg_le_abs mu2,
      neg_abs_le B, neg_abs_le mu2,
      abs_nonneg B, abs_nonneg mu2, hpos,
      mul_nonneg (show (0:ℝ) ≤ r - 1 by linarith)
        (show (0:ℝ) ≤ |B| + |mu2| + 1 + (-lam) by
          have h1 := abs_nonneg B; have h2 := abs_nonneg mu2; linarith),
      mul_le_mul_of_nonneg_right (neg_le_abs mu2)
        (show (0:ℝ) ≤ r by linarith)]
  · refine ⟨(|B| + 1) / mu2, ?_⟩
    have heq : potential mu2 lam ((|B| + 1) / mu2) = -(|B| + 1) := by
      unfold potential
      rw [hlam]
      field_simp
      ring
    rw [heq]
    have hB : B ≤ |B| := le_abs_self B
    have hBnn : 0 ≤ |B| := abs_nonneg B
    have hBneg : -|B| ≤ B := neg_abs_le B
    linarith

end GppHiggs

end

#print axioms GppHiggs.potential_complete_square
#print axioms GppHiggs.minimizer_unique
#print axioms GppHiggs.radial_expansion
#print axioms GppHiggs.no_ssb_of_mu2_nonpos
#print axioms GppHiggs.vev_sq
#print axioms GppHiggs.unbounded_below
