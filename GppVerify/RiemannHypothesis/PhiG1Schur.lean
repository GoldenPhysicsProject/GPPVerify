/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1Gram
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SumIntegralComparisons

/-!
# `Φ_{g₁}`, layer 2: the Schur row-sum bound with the exact constant

With `G_{m,n} = 1 / (2 √(m² + n²))` the Gram kernel of layer 1, this module proves
the row-sum estimate
`∑_{n ≤ N} G_{m,n} n^{-1/2} ≤ C m^{-1/2}`, `C = Γ(1/4)² / (4 √π)`,
by the Gaussian representation `G_{m,n} = ∫₀^∞ e^{-π(m²+n²)x²} dx`: the finite
sum over `n` commutes with the `x`-integral, each `x`-slice is bounded by the
antitone sum–integral comparison against `∫₀^∞ t^{-1/2} e^{-π x² t²} dt`, and both
resulting integrals are Gamma integrals (`Real.Gamma (1/4)`). No Beta integral is
needed.
-/

noncomputable section

namespace GppPhiG1Schur

open MeasureTheory Set Real

/-- The Schur constant `C = Γ(1/4)² / (4 √π)`. -/
def schurC : ℝ := Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt π)

/-- The Gram kernel `G_{m,n} = 1 / (2 √(m² + n²))`. -/
def gram (m n : ℝ) : ℝ := 1 / (2 * Real.sqrt (m ^ 2 + n ^ 2))

/-- The Gamma integral `∫₀^∞ t^{-1/2} e^{-b t²} dt = b^{-1/4} Γ(1/4) / 2`. -/
theorem integral_theta {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-b * t ^ 2) =
      b ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := -(1 / 2 : ℝ)) (b := b)
    (by norm_num) (by norm_num) hb
  have e1 : -(-(1 / 2 : ℝ) + 1) / 2 = -(1 / 4 : ℝ) := by norm_num
  have e2 : (-(1 / 2 : ℝ) + 1) / 2 = 1 / 4 := by norm_num
  rw [e1, e2] at h
  simpa only [Real.rpow_two] using h

theorem integrableOn_theta {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * Real.exp (-b * t ^ 2)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := -(1 / 2 : ℝ)) (b := b)
    (by norm_num) (by norm_num) hb
  simpa only [Real.rpow_two] using this

/-- One `x`-slice of the row sum: `t ↦ t^{-1/2} e^{-π x² t²}`. -/
def slice (x t : ℝ) : ℝ := t ^ (-(1 / 2 : ℝ)) * Real.exp (-(π * x ^ 2) * t ^ 2)

theorem slice_nonneg (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ slice x t :=
  mul_nonneg (Real.rpow_nonneg ht _) (Real.exp_pos _).le

theorem slice_antitoneOn (x : ℝ) : AntitoneOn (slice x) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0 : ℝ) < s := hs
  have h1 : t ^ (-(1 / 2 : ℝ)) ≤ s ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hs' hst (by norm_num)
  have h2 : Real.exp (-(π * x ^ 2) * t ^ 2) ≤ Real.exp (-(π * x ^ 2) * s ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : s ^ 2 ≤ t ^ 2 := by nlinarith
    have hc : 0 ≤ π * x ^ 2 := by positivity
    nlinarith
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg hs'.le _)

theorem slice_eq (x t : ℝ) :
    slice x t = t ^ (-(1 / 2 : ℝ)) * Real.exp (-(π * x ^ 2) * t ^ 2) := rfl

/-- Antitone sum–integral comparison for one `x`-slice (`x > 0`):
`∑_{k < N} slice x (k+1) ≤ (π x²)^{-1/4} Γ(1/4) / 2`. -/
theorem sum_slice_le {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ∑ k ∈ Finset.range N, slice x ((k + 1 : ℕ) : ℝ) ≤
      (π * x ^ 2) ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4) := by
  have hb : 0 < π * x ^ 2 := by positivity
  have hint : IntegrableOn (slice x) (Ioi 0) := integrableOn_theta hb
  have hanti : AntitoneOn (slice x) (Ioc 0 (0 + (N : ℝ))) := by
    refine (slice_antitoneOn x).mono ?_
    intro t ht
    exact ht.1
  have hicc : IntegrableOn (slice x) (Icc 0 (0 + (N : ℝ))) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hint.mono_set (by intro t ht; exact ht.1)
  have h1 := hanti.sum_le_integral_of_integrableOn hicc
  have h2 : ∑ k ∈ Finset.range N, slice x ((k + 1 : ℕ) : ℝ) ≤ ∫ t in (0 : ℝ)..0 + N, slice x t := by
    simpa using h1
  refine h2.trans ?_
  rw [zero_add, intervalIntegral.integral_of_le (by positivity)]
  have h3 : ∫ t in Ioc (0 : ℝ) N, slice x t ≤ ∫ t in Ioi (0 : ℝ), slice x t := by
    refine setIntegral_mono_set hint ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact slice_nonneg x (le_of_lt ht)
    · exact Filter.Eventually.of_forall (fun t ht => ht.1)
  refine h3.trans (le_of_eq ?_)
  have := integral_theta hb
  simpa [slice_eq, neg_mul] using this

/-- The real Gaussian representation of the Gram kernel:
`∫₀^∞ e^{-π (m²+n²) x²} dx = G_{m,n}`. -/
theorem integral_gram {m n : ℝ} (hs : 0 < m ^ 2 + n ^ 2) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(π * (m ^ 2 + n ^ 2)) * x ^ 2) = gram m n := by
  rw [integral_gaussian_Ioi]
  have hpi : π / (π * (m ^ 2 + n ^ 2)) = (m ^ 2 + n ^ 2)⁻¹ := by
    field_simp
  rw [hpi, Real.sqrt_inv, gram]
  field_simp

theorem gram_nonneg (m n : ℝ) : 0 ≤ gram m n := by
  unfold gram
  positivity

theorem gram_symm (m n : ℝ) : gram m n = gram n m := by
  unfold gram
  rw [add_comm]

theorem rpow_quarter_sq {x : ℝ} (hx : 0 < x) :
    (π * x ^ 2) ^ (-(1 / 4 : ℝ)) = π ^ (-(1 / 4 : ℝ)) * x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.mul_rpow Real.pi_pos.le (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

theorem pi_quarter_sq : π ^ (-(1 / 4 : ℝ)) * π ^ (-(1 / 4 : ℝ)) = (Real.sqrt π)⁻¹ := by
  rw [← Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg Real.pi_pos.le]
  norm_num

/-- **Row-sum bound with the exact Schur constant.** For `m > 0` and every `N`,
`∑_{k < N} G_{m,k+1} (k+1)^{-1/2} ≤ C m^{-1/2}`, `C = Γ(1/4)² / (4 √π)`. -/
theorem row_sum_le {m : ℝ} (hm : 0 < m) (N : ℕ) :
    ∑ k ∈ Finset.range N, gram m ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      schurC * m ^ (-(1 / 2 : ℝ)) := by
  have hmpos : 0 < π * m ^ 2 := by positivity
  have hsplit : ∀ (n x : ℝ), Real.exp (-(π * (m ^ 2 + n ^ 2)) * x ^ 2) =
      Real.exp (-(π * m ^ 2) * x ^ 2) * Real.exp (-(π * x ^ 2) * n ^ 2) := by
    intro n x
    rw [← Real.exp_add]
    congr 1
    ring
  -- each term is an `x`-integral
  have hterm : ∀ k : ℕ, gram m ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-(π * m ^ 2) * x ^ 2) * slice x ((k + 1 : ℕ) : ℝ) := by
    intro k
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hs : 0 < m ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [← integral_gram hs, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [slice_eq]
    rw [hsplit]
    ring
  have hint : ∀ k : ℕ, IntegrableOn
      (fun x : ℝ => Real.exp (-(π * m ^ 2) * x ^ 2) * slice x ((k + 1 : ℕ) : ℝ)) (Ioi 0) := by
    intro k
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hs : 0 < π * (m ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have h : IntegrableOn (fun x : ℝ => ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(π * (m ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2)) * x ^ 2)) (Ioi 0) :=
      ((integrable_exp_neg_mul_sq hs).integrableOn (s := Ioi (0 : ℝ))).const_mul
        (((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [slice_eq]
    rw [hsplit]
    ring
  set c : ℝ := π ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4) with hc
  have hrhs : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-(π * m ^ 2) * x ^ 2) *
      ((π * x ^ 2) ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4)) =
      c * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(π * m ^ 2) * x ^ 2)) := by
    intro x hx
    rw [rpow_quarter_sq hx, hc]
    ring
  have hrint : IntegrableOn (fun x : ℝ => Real.exp (-(π * m ^ 2) * x ^ 2) *
      ((π * x ^ 2) ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4))) (Ioi 0) := by
    have h : IntegrableOn (fun x : ℝ => c * (x ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(π * m ^ 2) * x ^ 2))) (Ioi 0) := (integrableOn_theta hmpos).const_mul c
    exact h.congr_fun (fun x hx => (hrhs x hx).symm) measurableSet_Ioi
  calc ∑ k ∈ Finset.range N, gram m ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
      = ∑ k ∈ Finset.range N, ∫ x in Ioi (0 : ℝ),
          Real.exp (-(π * m ^ 2) * x ^ 2) * slice x ((k + 1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun k _ => hterm k
    _ = ∫ x in Ioi (0 : ℝ), ∑ k ∈ Finset.range N,
          Real.exp (-(π * m ^ 2) * x ^ 2) * slice x ((k + 1 : ℕ) : ℝ) :=
        (integral_finsetSum _ fun k _ => hint k).symm
    _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-(π * m ^ 2) * x ^ 2) *
          ((π * x ^ 2) ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4)) := by
        refine setIntegral_mono_on (integrable_finsetSum _ fun k _ => hint k) hrint
          measurableSet_Ioi (fun x hx => ?_)
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_slice_le hx N) (Real.exp_pos _).le
    _ = c * ∫ x in Ioi (0 : ℝ), x ^ (-(1 / 2 : ℝ)) * Real.exp (-(π * m ^ 2) * x ^ 2) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi hrhs
    _ = schurC * m ^ (-(1 / 2 : ℝ)) := by
        rw [integral_theta hmpos, rpow_quarter_sq hm, hc, schurC]
        have h4 := pi_quarter_sq
        have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
        calc π ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4) *
              (π ^ (-(1 / 4 : ℝ)) * m ^ (-(1 / 2 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4))
            = (π ^ (-(1 / 4 : ℝ)) * π ^ (-(1 / 4 : ℝ))) * (Real.Gamma (1 / 4)) ^ 2 / 4 *
                m ^ (-(1 / 2 : ℝ)) := by ring
          _ = _ := by rw [h4]; field_simp

end GppPhiG1Schur
