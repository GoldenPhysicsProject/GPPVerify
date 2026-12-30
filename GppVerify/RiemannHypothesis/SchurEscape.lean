/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Translation escape forces the Schur matrix to zero

Daniel's order (2026-12-29): figure out `e_corr`. The mechanism: slide a
packet far away. Its autocorrelation, hence its Weil value, does not
change (`weilBilFun_shift` in the tree), while its pole coordinates
scale as `(e^{t/2} m1, e^{-t/2} m0)`. The infimum over that coset is at
most the packet's fixed value, for every `t`. So the Schur quadratic
form is bounded above along the hyperbola `x y = m1 m0`:

`s11 m1² e^t + 2 s12 m1 m0 + s22 m0² e^{-t} ≤ C` for all `t`.

This module proves the exact algebra: boundedness along the hyperbola
forces `s11 ≤ 0` and `s22 ≤ 0`; with the sign condition (the form
nonnegative everywhere) the whole matrix is zero. The infimum over
every coset is then `0`, attainment fails by escape to infinity,
representers fail, and finite-window diagonal entries must decay as the
window grows — the cheapest falsifier. There is no positive vacuum
matrix to compute; the sign obligation collapses to neutral positivity
plus escape. The concrete inputs (translation invariance of the Weil
value, moment scaling under translation, infimum at most the translated
packet's value) are named hypotheses here, not asserted.
-/

noncomputable section

namespace GppSchurEscape

/-- The Schur quadratic form in pole coordinates. -/
noncomputable def schurForm (s11 s12 s22 x y : ℝ) : ℝ :=
  s11 * x ^ 2 + 2 * s12 * x * y + s22 * y ^ 2

theorem schurForm_hyperbola (s11 s12 s22 m1 m0 t : ℝ) :
    schurForm s11 s12 s22 (Real.exp (t / 2) * m1) (Real.exp (-t / 2) * m0)
      = s11 * m1 ^ 2 * Real.exp t + 2 * s12 * m1 * m0
        + s22 * m0 ^ 2 * Real.exp (-t) := by
  have esq1 : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have esq2 : (Real.exp (-t / 2)) ^ 2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have e1 : (Real.exp (t / 2) * m1) ^ 2 = m1 ^ 2 * Real.exp t := by
    rw [mul_pow, esq1]
    ring
  have e2 : (Real.exp (-t / 2) * m0) ^ 2 = m0 ^ 2 * Real.exp (-t) := by
    rw [mul_pow, esq2]
    ring
  have e3 : (Real.exp (t / 2) * m1) * (Real.exp (-t / 2) * m0) = m1 * m0 := by
    have h : (Real.exp (t / 2) * m1) * (Real.exp (-t / 2) * m0)
        = (Real.exp (t / 2) * Real.exp (-t / 2)) * (m1 * m0) := by ring
    rw [h, ← Real.exp_add, show t / 2 + -t / 2 = (0 : ℝ) by ring]
    simp
  unfold schurForm
  rw [e1, e2]
  have h4 : 2 * s12 * (Real.exp (t / 2) * m1) * (Real.exp (-t / 2) * m0)
      = 2 * s12 * m1 * m0 := by
    have := congrArg (fun z => 2 * s12 * z) e3
    calc 2 * s12 * (Real.exp (t / 2) * m1) * (Real.exp (-t / 2) * m0)
        = 2 * s12 * ((Real.exp (t / 2) * m1) * (Real.exp (-t / 2) * m0)) := by ring
      _ = 2 * s12 * (m1 * m0) := this
      _ = 2 * s12 * m1 * m0 := by ring
  rw [h4]
  ring

/-- **Escape, first diagonal**: boundedness along the hyperbola forces
`s11 ≤ 0`. -/
theorem diag_nonpos_of_hyperbola_bound {s11 s12 s22 m1 m0 C : ℝ}
    (hm1 : m1 ≠ 0)
    (hbound : ∀ t, schurForm s11 s12 s22 (Real.exp (t / 2) * m1)
      (Real.exp (-t / 2) * m0) ≤ C) : s11 ≤ 0 := by
  by_contra hnot
  have hpos : 0 < s11 := lt_of_not_ge hnot
  have hm1sq : 0 < m1 ^ 2 := sq_pos_of_ne_zero hm1
  set K := |C| + 2 * |s12 * m1 * m0| + |s22| * m0 ^ 2 + 1 with hKdef
  have hK : 0 < K := by
    rw [hKdef]
    positivity
  set t := K / (s11 * m1 ^ 2) + 1 with htdef
  have ht : 0 ≤ t := by
    rw [htdef]
    have : 0 ≤ K / (s11 * m1 ^ 2) :=
      div_nonneg hK.le (mul_pos hpos hm1sq).le
    linarith
  have hexp : K / (s11 * m1 ^ 2) < Real.exp t := by
    have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    rw [htdef] at h1 ⊢
    linarith
  have hbig : K < s11 * m1 ^ 2 * Real.exp t := by
    have h2 := mul_lt_mul_of_pos_left hexp (mul_pos hpos hm1sq)
    rwa [mul_div_cancel₀ K (ne_of_gt (mul_pos hpos hm1sq))] at h2
  have hb := hbound t
  rw [schurForm_hyperbola] at hb
  have hexpneg : Real.exp (-t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hterm : s22 * m0 ^ 2 * Real.exp (-t) ≥ -(|s22| * m0 ^ 2) := by
    have h1 : |s22 * m0 ^ 2 * Real.exp (-t)| ≤ |s22| * m0 ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-t))]
      have h2 : |m0 ^ 2| = m0 ^ 2 := abs_of_nonneg (sq_nonneg m0)
      rw [h2]
      have h3 : |s22| * m0 ^ 2 * Real.exp (-t) ≤ |s22| * m0 ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hexpneg
          (mul_nonneg (abs_nonneg s22) (sq_nonneg m0))
      simpa using h3
    exact neg_le_of_abs_le h1
  have hcross : 2 * s12 * m1 * m0 ≥ -(2 * |s12 * m1 * m0|) := by
    have h1 : |2 * s12 * m1 * m0| = 2 * |s12 * m1 * m0| := by
      rw [show (2 : ℝ) * s12 * m1 * m0 = 2 * (s12 * m1 * m0) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 := neg_le_of_abs_le (le_refl |2 * s12 * m1 * m0|)
    rw [h1] at h2
    exact h2
  have hC : C ≤ |C| := le_abs_self C
  rw [hKdef] at hbig
  linarith

/-- **Escape, second diagonal**: boundedness along the hyperbola forces
`s22 ≤ 0`. -/
theorem diag0_nonpos_of_hyperbola_bound {s11 s12 s22 m1 m0 C : ℝ}
    (hm0 : m0 ≠ 0)
    (hbound : ∀ t, schurForm s11 s12 s22 (Real.exp (t / 2) * m1)
      (Real.exp (-t / 2) * m0) ≤ C) : s22 ≤ 0 := by
  apply diag_nonpos_of_hyperbola_bound (s11 := s22) (s12 := s12) (s22 := s11)
    (m1 := m0) (m0 := m1) hm0
  intro t
  have hb := hbound (-t)
  rw [schurForm_hyperbola] at hb ⊢
  have h1 : Real.exp (-(-t)) = Real.exp t := by rw [neg_neg]
  rw [h1] at hb
  linarith

/-- **The Schur matrix is zero**: sign plus escape. -/
theorem matrix_zero_of_psd_hyperbola {s11 s12 s22 m1 m0 C : ℝ}
    (hm1 : m1 ≠ 0) (hm0 : m0 ≠ 0)
    (hpsd : ∀ x y : ℝ, 0 ≤ schurForm s11 s12 s22 x y)
    (hbound : ∀ t, schurForm s11 s12 s22 (Real.exp (t / 2) * m1)
      (Real.exp (-t / 2) * m0) ≤ C) :
    s11 = 0 ∧ s22 = 0 ∧ s12 = 0 := by
  have hs11le := diag_nonpos_of_hyperbola_bound hm1 hbound
  have hs22le := diag0_nonpos_of_hyperbola_bound hm0 hbound
  have hs11ge : 0 ≤ s11 := by
    have h := hpsd 1 0
    unfold schurForm at h
    simpa using h
  have hs22ge : 0 ≤ s22 := by
    have h := hpsd 0 1
    unfold schurForm at h
    simpa using h
  have hs11 : s11 = 0 := le_antisymm hs11le hs11ge
  have hs22 : s22 = 0 := le_antisymm hs22le hs22ge
  refine ⟨hs11, hs22, ?_⟩
  have h1 := hpsd 1 1
  have h2 := hpsd 1 (-1)
  unfold schurForm at h1 h2
  rw [hs11, hs22] at h1 h2
  simp at h1 h2
  linarith

/-- The Schur form vanishes identically under sign plus escape. -/
theorem schurForm_eq_zero_of_psd_hyperbola {s11 s12 s22 m1 m0 C : ℝ}
    (hm1 : m1 ≠ 0) (hm0 : m0 ≠ 0)
    (hpsd : ∀ x y : ℝ, 0 ≤ schurForm s11 s12 s22 x y)
    (hbound : ∀ t, schurForm s11 s12 s22 (Real.exp (t / 2) * m1)
      (Real.exp (-t / 2) * m0) ≤ C) (x y : ℝ) :
    schurForm s11 s12 s22 x y = 0 := by
  obtain ⟨h1, h2, h3⟩ := matrix_zero_of_psd_hyperbola hm1 hm0 hpsd hbound
  unfold schurForm
  rw [h1, h2, h3]
  ring

end GppSchurEscape

end

#print axioms GppSchurEscape.diag_nonpos_of_hyperbola_bound
#print axioms GppSchurEscape.matrix_zero_of_psd_hyperbola
#print axioms GppSchurEscape.schurForm_eq_zero_of_psd_hyperbola
