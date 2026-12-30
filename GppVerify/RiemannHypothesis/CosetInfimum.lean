/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ConcreteSchurEscape
import Mathlib.Tactic

/-!
# The coset infimum: existence, approximation, escape to zero

Daniel's order (2026-12-29): figure out `e_corr`. The Schur value at
pole coordinates `(x, y)` is the infimum of the Weil value over test
representatives with those moments. This module defines it and proves
what holds without assuming the sign:

* `cosetSet_nonempty`: every coset has a representative, by moment
  surjectivity.
* `cosetInf_le`, `le_cosetInf`, `exists_approx`: the infimum is at most
  every representative's value, at least every lower bound, and is
  approximated by representatives — each under the named hypothesis
  that the coset values are bounded below. Boundedness below is sign
  content; it is not asserted.
* `weilValue_smul`: scaling a packet scales its Weil value by `c²`.
* `cosetInf_diag_nonpos`, `cosetInf_diag0_nonpos`: the diagonal coset
  infima are at most zero, by translation escape and scaling back:
  `cosetInf 1 0 ≤ e^{-t} Q g` for every `t`. With the sign condition
  they are exactly zero (`cosetInf_diag_eq_zero`). Whether a
  representative attains the zero infimum is the radical question; it
  is not settled here, and no positive vacuum value exists to compute.
-/

noncomputable section

namespace GppCosetInfimum

open MeasureTheory GppPoleMoments GppConcreteEscape GppArithmeticReflection
  GppWeilHilbert GppZeroHilbert GppMeyerSpectralWeil

/-- Weil values of test representatives with given pole coordinates. -/
def cosetSet (x y : ℝ) : Set ℝ :=
  {q | ∃ g : ℝ → ℝ, IsTestFunction g ∧ moment1 g = x ∧ moment0 g = y
    ∧ q = weilForm (autocorr g)}

/-- The Schur value at pole coordinates `(x, y)`, as a coset infimum. -/
noncomputable def cosetInf (x y : ℝ) : ℝ := sInf (cosetSet x y)

theorem cosetSet_nonempty (x y : ℝ) : (cosetSet x y).Nonempty := by
  obtain ⟨g, hg, h1, h0⟩ := moment_surjective x y
  exact ⟨weilForm (autocorr g), g, hg, h1, h0, rfl⟩

theorem cosetInf_le {x y : ℝ} (hbdd : BddBelow (cosetSet x y))
    {g : ℝ → ℝ} (hg : IsTestFunction g) (h1 : moment1 g = x)
    (h0 : moment0 g = y) :
    cosetInf x y ≤ weilForm (autocorr g) :=
  csInf_le hbdd ⟨g, hg, h1, h0, rfl⟩

theorem le_cosetInf {x y a : ℝ}
    (ha : ∀ g : ℝ → ℝ, IsTestFunction g → moment1 g = x → moment0 g = y →
      a ≤ weilForm (autocorr g)) :
    a ≤ cosetInf x y := by
  apply le_csInf (cosetSet_nonempty x y)
  rintro q ⟨g, hg, h1, h0, rfl⟩
  exact ha g hg h1 h0

/-- Representatives approximate the infimum. -/
theorem exists_approx {x y ε : ℝ} (_hbdd : BddBelow (cosetSet x y))
    (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, IsTestFunction g ∧ moment1 g = x ∧ moment0 g = y
      ∧ weilForm (autocorr g) < cosetInf x y + ε := by
  by_contra hcon
  push Not at hcon
  have hle : cosetInf x y + ε ≤ cosetInf x y :=
    le_cosetInf (fun g hg h1 h0 => hcon g hg h1 h0)
  linarith

/-- Scaling a packet scales its Weil value by `c²`. -/
theorem weilValue_smul (c : ℝ) (f : ℝ → ℝ) :
    weilForm (autocorr (c • f)) = c ^ 2 * weilForm (autocorr f) := by
  have hauto : autocorr (c • f) = (c ^ 2) • autocorr f := by
    funext x
    unfold autocorr
    rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hauto, weil_smul]

theorem isTestFunction_smul (c : ℝ) {f : ℝ → ℝ} (hf : IsTestFunction f) :
    IsTestFunction (c • f) :=
  ⟨hf.1.const_smul c, hf.2.smul_left⟩

/-- Scaling representatives bounds the scaled coset infimum. -/
theorem cosetInf_smul_le {x y c : ℝ} (hbdd : BddBelow (cosetSet (c * x) (c * y)))
    {g : ℝ → ℝ} (hg : IsTestFunction g) (h1 : moment1 g = x)
    (h0 : moment0 g = y) :
    cosetInf (c * x) (c * y) ≤ c ^ 2 * weilForm (autocorr g) := by
  have h := cosetInf_le hbdd (isTestFunction_smul c hg)
    (by rw [moment1_smul, h1]) (by rw [moment0_smul, h0])
  rwa [weilValue_smul] at h

/-- A number bounded by `e^{-t} C` for every `t` is at most zero. -/
theorem nonpos_of_exp_bound {a C : ℝ}
    (h : ∀ t : ℝ, a ≤ Real.exp (-t) * C) : a ≤ 0 := by
  by_contra hnot
  have ha : 0 < a := lt_of_not_ge hnot
  by_cases hC : C ≤ 0
  · have h0 := h 0
    simp at h0
    linarith
  · have hC : 0 < C := lt_of_not_ge hC
    set t := C / a + 1 with htdef
    have ht := h t
    have hexp : C / a < Real.exp t := by
      have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
      rw [htdef] at h1
      linarith
    have h2 : Real.exp (-t) * C < a := by
      rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos t)]
      have h3 : C < a * Real.exp t := by
        have h4 := mul_lt_mul_of_pos_left hexp ha
        rwa [mul_div_cancel₀ C (ne_of_gt ha)] at h4
      linarith
    linarith

/-- **Escape, first diagonal**: `cosetInf 1 0 ≤ 0`. -/
theorem cosetInf_diag_nonpos (hbdd : BddBelow (cosetSet 1 0)) :
    cosetInf 1 0 ≤ 0 := by
  obtain ⟨g, hg, h1, h0⟩ := moment_surjective 1 0
  apply nonpos_of_exp_bound (C := weilForm (autocorr g))
  intro t
  have hshift1 : moment1 (shift t g) = Real.exp (t / 2) := by
    rw [moment1_shift, h1, mul_one]
  have hshift0 : moment0 (shift t g) = 0 := by
    rw [moment0_shift, h0, mul_zero]
  have hscale : cosetInf (Real.exp (-t / 2) * Real.exp (t / 2))
        (Real.exp (-t / 2) * 0)
      ≤ (Real.exp (-t / 2)) ^ 2 * weilForm (autocorr (shift t g)) :=
    cosetInf_smul_le (by
      have e1 : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
        rw [← Real.exp_add, show -t / 2 + t / 2 = (0 : ℝ) by ring]
        simp
      rw [e1]
      simpa using hbdd) (isTestFunction_shift t hg) hshift1 hshift0
  have e1 : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add, show -t / 2 + t / 2 = (0 : ℝ) by ring]
    simp
  rw [e1, mul_zero, weilValue_shift] at hscale
  have esq : (Real.exp (-t / 2)) ^ 2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rwa [esq] at hscale

/-- **Escape, second diagonal**: `cosetInf 0 1 ≤ 0`. -/
theorem cosetInf_diag0_nonpos (hbdd : BddBelow (cosetSet 0 1)) :
    cosetInf 0 1 ≤ 0 := by
  obtain ⟨g, hg, h1, h0⟩ := moment_surjective 0 1
  apply nonpos_of_exp_bound (C := weilForm (autocorr g))
  intro t
  have hshift1 : moment1 (shift (-t) g) = 0 := by
    rw [moment1_shift, h1, mul_zero]
  have hshift0 : moment0 (shift (-t) g) = Real.exp (t / 2) := by
    rw [moment0_shift, h0, mul_one]
    congr 2
    ring
  have hscale : cosetInf (Real.exp (-t / 2) * 0)
        (Real.exp (-t / 2) * Real.exp (t / 2))
      ≤ (Real.exp (-t / 2)) ^ 2 * weilForm (autocorr (shift (-t) g)) :=
    cosetInf_smul_le (by
      have e1 : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
        rw [← Real.exp_add, show -t / 2 + t / 2 = (0 : ℝ) by ring]
        simp
      rw [e1]
      simpa using hbdd) (isTestFunction_shift (-t) hg) hshift1 hshift0
  have e1 : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add, show -t / 2 + t / 2 = (0 : ℝ) by ring]
    simp
  rw [e1, mul_zero, weilValue_shift] at hscale
  have esq : (Real.exp (-t / 2)) ^ 2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rwa [esq] at hscale

/-- With the sign condition, both diagonal coset infima are zero. -/
theorem cosetInf_diag_eq_zero (hbdd1 : BddBelow (cosetSet 1 0))
    (hbdd0 : BddBelow (cosetSet 0 1))
    (hsign : ∀ x y : ℝ, 0 ≤ cosetInf x y) :
    cosetInf 1 0 = 0 ∧ cosetInf 0 1 = 0 :=
  ⟨le_antisymm (cosetInf_diag_nonpos hbdd1) (hsign 1 0),
    le_antisymm (cosetInf_diag0_nonpos hbdd0) (hsign 0 1)⟩

end GppCosetInfimum

end

#print axioms GppCosetInfimum.exists_approx
#print axioms GppCosetInfimum.cosetInf_diag_nonpos
#print axioms GppCosetInfimum.cosetInf_diag_eq_zero
