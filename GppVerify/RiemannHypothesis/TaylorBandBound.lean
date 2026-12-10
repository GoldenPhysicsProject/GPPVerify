/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statement from the GPT/D2 note §4)
-/
import GppVerify.RiemannHypothesis.TimeBandHS
import GppVerify.Upstream.ExpTaylorImaginary

/-!
# The Fourier–Taylor moment bound `‖P_R f − Q_{R,M} f‖² ≤ α_M(L,R) ‖f‖²` (D2 note §4, piece i-f)

On the Fourier side the rank-`M` moment operator `Q_{R,M}` replaces `f̂(λ)` on `|λ| ≤ R` by its Taylor
polynomial in the moments `∫_I x^m f`, so

  `‖P_R f − Q_{R,M} f‖² = (1/2π) ∫_{−R}^{R} |f̂(λ) − Σ_{m<M} (−iλ)^m/m! ∫_I x^m f(x) dx|² dλ`.

This file proves, for every `f ∈ L²(I)`,

  `(1/2π) ∫_{−R}^{R} |f̂(λ) − Σ_{m<M} (−iλ)^m/m! ∫_I x^m f|² dλ ≤ α_M(L,R) ‖f‖²`,
  `α_M(L,R) = (L R/π) ((R L/2)^M / M!)²`,

from the in-tree sharp Taylor remainder `Complex.norm_integral_mul_exp_I_sub_moments_le` and the
`L¹ ≤ √L · L²` bound on `I`. As in `TimeBandHS`, the left-hand side is the Fourier-side (Plancherel) form
of the squared norm. No zero of `ζ`.
-/

open MeasureTheory Complex Set

noncomputable section

namespace GppTimeBand

/-- The degree-`< M` Taylor moment polynomial of `f̂` at `λ`: `Σ_{m<M} (−iλ)^m/m! ∫_I x^m f(x) dx`. -/
def taylorMoments (L : ℝ) (f : Lp ℂ 2 (volume.restrict (Iset L))) (M : ℕ) (lam : ℝ) : ℂ :=
  ∑ m ∈ Finset.range M, (-(Complex.I * lam)) ^ m / (m.factorial : ℂ) *
    ∫ x in Iset L, f x * (x : ℂ) ^ m

/-- `‖P_R f − Q_{R,M} f‖²` on the Fourier side. -/
def taylorErr (L R : ℝ) (M : ℕ) (f : Lp ℂ 2 (volume.restrict (Iset L))) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ lam in Icc (-R) R, ‖fhat L f lam - taylorMoments L f M lam‖ ^ 2

/-- `α_M(L, R) = (L R / π) ((R L / 2)^M / M!)²`. -/
def alphaBound (L R : ℝ) (M : ℕ) : ℝ :=
  L * R / Real.pi * ((R * L / 2) ^ M / (Nat.factorial M : ℝ)) ^ 2

theorem integrableOn_f (L : ℝ) (f : Lp ℂ 2 (volume.restrict (Iset L))) :
    Integrable (f : ℝ → ℂ) (volume.restrict (Iset L)) :=
  (Lp.memLp f).integrable (by norm_num)

theorem set_to_interval {L : ℝ} (hL : 0 ≤ L) (g : ℝ → ℂ) :
    ∫ x in Iset L, g x = ∫ x in (-(L / 2))..(L / 2), g x := by
  rw [intervalIntegral.integral_of_le (by linarith), Iset, integral_Icc_eq_integral_Ioc]

theorem set_to_interval_real {L : ℝ} (hL : 0 ≤ L) (g : ℝ → ℝ) :
    ∫ x in Iset L, g x = ∫ x in (-(L / 2))..(L / 2), g x := by
  rw [intervalIntegral.integral_of_le (by linarith), Iset, integral_Icc_eq_integral_Ioc]

/-- **Pointwise Taylor bound for `f̂`:**
`‖f̂(λ) − Σ_{m<M} (−iλ)^m/m! ∫_I x^m f‖ ≤ (|λ| L/2)^M / M! · ∫_I ‖f‖`. -/
theorem fhat_sub_taylor_le {L : ℝ} (hL : 0 ≤ L) (f : Lp ℂ 2 (volume.restrict (Iset L))) (M : ℕ)
    (lam : ℝ) :
    ‖fhat L f lam - taylorMoments L f M lam‖ ≤
      (|lam| * (L / 2)) ^ M / (M.factorial : ℝ) * ∫ x in Iset L, ‖(f : ℝ → ℂ) x‖ := by
  have hint : IntervalIntegrable (f : ℝ → ℂ) volume (-(L / 2)) (L / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    exact integrableOn_f L f
  have h := norm_integral_mul_exp_I_sub_moments_le (by linarith : 0 ≤ L / 2) hint M (-lam)
  unfold fhat taylorMoments
  simp_rw [set_to_interval hL]
  rw [set_to_interval_real hL]
  have e1 : ∀ x : ℝ, Complex.exp (-(lam * x : ℝ) * Complex.I) * (f : ℝ → ℂ) x =
      (f : ℝ → ℂ) x * Complex.exp (Complex.I * ((-lam) * x : ℝ)) := by
    intro x; rw [mul_comm]; congr 2; push_cast; ring
  simp_rw [e1]
  have e2 : ∀ m : ℕ, ((-(Complex.I * lam)) ^ m) / (m.factorial : ℂ) *
      ∫ x in (-(L / 2))..(L / 2), (f : ℝ → ℂ) x * (x : ℂ) ^ m =
      (Complex.I * ((-lam : ℝ) : ℂ)) ^ m / (m.factorial : ℂ) *
        ∫ x in (-(L / 2))..(L / 2), (f : ℝ → ℂ) x * (x : ℂ) ^ m := by
    intro m; congr 3; push_cast; ring
  rw [Finset.sum_congr rfl (fun m _ => e2 m)]
  simpa [abs_neg] using h

/-- **`L¹(I) ≤ √L · L²(I)`:** `∫_I ‖f‖ ≤ √L ‖f‖`. -/
theorem integral_norm_le {L : ℝ} (hL : 0 ≤ L) (f : Lp ℂ 2 (volume.restrict (Iset L))) :
    ∫ x in Iset L, ‖(f : ℝ → ℂ) x‖ ≤ Real.sqrt L * ‖f‖ := by
  have hmeas : (volume.restrict (Iset L)) Set.univ = ENNReal.ofReal L := by
    rw [Measure.restrict_apply_univ, Iset, Real.volume_Icc]
    congr 1; ring
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Iset L)) (p := 1)
    (q := 2) (f := (f : ℝ → ℂ)) (by norm_num) (Lp.aestronglyMeasurable f)
  rw [hmeas] at h
  have h1 : ∫ x in Iset L, ‖(f : ℝ → ℂ) x‖ =
      (eLpNorm (f : ℝ → ℂ) 1 (volume.restrict (Iset L))).toReal := by
    rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f),
      eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
  rw [h1]
  have h2 : ‖f‖ = (eLpNorm (f : ℝ → ℂ) 2 (volume.restrict (Iset L))).toReal := Lp.norm_def f
  have hfin : eLpNorm (f : ℝ → ℂ) 2 (volume.restrict (Iset L)) ≠ ⊤ := (Lp.memLp f).eLpNorm_ne_top
  have hrpow : (ENNReal.ofReal L) ^ ((1 : ℝ) / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) =
      ENNReal.ofReal (Real.sqrt L) := by
    have : ((1 : ℝ) / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) = 1 / 2 := by norm_num
    rw [this, ENNReal.ofReal_rpow_of_nonneg hL (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.sqrt_eq_rpow]
  rw [hrpow] at h
  have hmul := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hmul
  rw [h2]; linarith

theorem continuous_taylorMoments (L : ℝ) (f : Lp ℂ 2 (volume.restrict (Iset L))) (M : ℕ) :
    Continuous (taylorMoments L f M) := by
  unfold taylorMoments
  fun_prop

/-- **The Fourier–Taylor moment bound.** For `f ∈ L²(I)`, `R ≥ 0`, `M : ℕ`:
`‖P_R f − Q_{R,M} f‖² ≤ α_M(L, R) ‖f‖²`. -/
theorem taylorErr_le {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (M : ℕ)
    (f : Lp ℂ 2 (volume.restrict (Iset L))) :
    taylorErr L R M f ≤ alphaBound L R M * ‖f‖ ^ 2 := by
  unfold taylorErr alphaBound
  set K : ℝ := (R * L / 2) ^ M / (M.factorial : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ lam ∈ Icc (-R) R, ‖fhat L f lam - taylorMoments L f M lam‖ ^ 2 ≤
      K ^ 2 * (L * ‖f‖ ^ 2) := by
    intro lam hlam
    have habs : |lam| ≤ R := abs_le.2 ⟨hlam.1, hlam.2⟩
    have h1 := fhat_sub_taylor_le hL f M lam
    have h2 := integral_norm_le hL f
    have h3 : (|lam| * (L / 2)) ^ M / (M.factorial : ℝ) ≤ K := by
      rw [hK]
      gcongr
      nlinarith [habs]
    have h4 : ‖fhat L f lam - taylorMoments L f M lam‖ ≤ K * (Real.sqrt L * ‖f‖) := by
      refine h1.trans ?_
      calc (|lam| * (L / 2)) ^ M / (M.factorial : ℝ) * ∫ x in Iset L, ‖(f : ℝ → ℂ) x‖
          ≤ K * ∫ x in Iset L, ‖(f : ℝ → ℂ) x‖ :=
            mul_le_mul_of_nonneg_right h3 (integral_nonneg fun x => norm_nonneg _)
        _ ≤ K * (Real.sqrt L * ‖f‖) := mul_le_mul_of_nonneg_left h2 hK0
    calc ‖fhat L f lam - taylorMoments L f M lam‖ ^ 2
        ≤ (K * (Real.sqrt L * ‖f‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = K ^ 2 * (L * ‖f‖ ^ 2) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hL]
  have hcont : Continuous fun lam => ‖fhat L f lam - taylorMoments L f M lam‖ ^ 2 :=
    ((continuous_fhat L f).sub (continuous_taylorMoments L f M)).norm.pow 2
  have hint := setIntegral_mono_on (hcont.integrableOn_Icc (a := -R) (b := R))
    (integrableOn_const (μ := volume) (s := Icc (-R) R) (C := K ^ 2 * (L * ‖f‖ ^ 2)) (by simp))
    measurableSet_Icc hpt
  have hc : ∫ _lam in Icc (-R) R, K ^ 2 * (L * ‖f‖ ^ 2) = 2 * R * (K ^ 2 * (L * ‖f‖ ^ 2)) := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc]
    have : (ENNReal.ofReal (R - -R)).toReal = 2 * R := by
      rw [ENNReal.toReal_ofReal (by linarith)]; ring
    rw [this, smul_eq_mul]
  rw [hc] at hint
  have hpi := Real.pi_pos
  calc 1 / (2 * Real.pi) * ∫ lam in Icc (-R) R, ‖fhat L f lam - taylorMoments L f M lam‖ ^ 2
      ≤ 1 / (2 * Real.pi) * (2 * R * (K ^ 2 * (L * ‖f‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = L * R / Real.pi * K ^ 2 * ‖f‖ ^ 2 := by field_simp

end GppTimeBand

#print axioms GppTimeBand.fhat_sub_taylor_le
#print axioms GppTimeBand.integral_norm_le
#print axioms GppTimeBand.taylorErr_le
