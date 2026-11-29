/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statement from the GPT/D2 note §2)
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The time-band Hilbert–Schmidt bound (D2 note §2, piece i-a)

Fix `L > 0`, `I = [−L/2, L/2]`, and for `f ∈ L²(I)` its Fourier transform `f̂(λ) = ∫_I e^{−iλx} f(x) dx`.
The band projection `P_R` onto `|λ| ≤ R` has, by Plancherel, `‖P_R f‖² = (1/2π) ∫_{−R}^{R} |f̂(λ)|² dλ`
(`bandEnergy`). The note's estimate is the Hilbert–Schmidt norm of the time-band operator
`P_R 1_I`, in the form its proof uses: for every orthonormal family `f_1, …, f_n` in `L²(I)`,

  `Σ_{j ≤ n} ‖P_R f_j‖² ≤ L R / π`     (`sum_bandEnergy_le`).

Proof: for each `λ`, `f̂_j(λ) = ⟨e_λ, f_j⟩` with `e_λ(x) = e^{iλx} 1_I`, `‖e_λ‖² = L`, so Bessel gives
`Σ_j |f̂_j(λ)|² ≤ L`; integrate over `[−R, R]` and divide by `2π`.

No zero of `ζ`.
-/

open MeasureTheory Complex Set

noncomputable section

namespace GppTimeBand

/-- `I = [−L/2, L/2]`. -/
def Iset (L : ℝ) : Set ℝ := Icc (-(L / 2)) (L / 2)

/-- The Fourier transform `f̂(λ) = ∫_I e^{−iλx} f(x) dx` of `f ∈ L²(I)`. -/
def fhat (L : ℝ) (f : Lp ℂ 2 (volume.restrict (Iset L))) (lam : ℝ) : ℂ :=
  ∫ x in Iset L, Complex.exp (-(lam * x : ℝ) * Complex.I) * f x

/-- `‖P_R f‖² = (1/2π) ∫_{−R}^{R} |f̂(λ)|² dλ`. -/
def bandEnergy (L R : ℝ) (f : Lp ℂ 2 (volume.restrict (Iset L))) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ lam in Icc (-R) R, ‖fhat L f lam‖ ^ 2

instance (L : ℝ) : IsFiniteMeasure (volume.restrict (Iset L)) :=
  ⟨by simp [Iset]⟩

theorem norm_cexp_real_mul_I (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by
  simp [Complex.norm_exp_ofReal_mul_I]

theorem memLp_eLam (L lam : ℝ) :
    MemLp (fun x : ℝ => Complex.exp (((lam * x : ℝ) : ℂ) * Complex.I)) 2
      (volume.restrict (Iset L)) := by
  refine MemLp.of_bound (C := 1) ?_ ?_
  · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (((lam * x : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => (norm_cexp_real_mul_I _).le

/-- `e_λ(x) = e^{iλx}` as an element of `L²(I)`. -/
def eLam (L lam : ℝ) : Lp ℂ 2 (volume.restrict (Iset L)) :=
  (memLp_eLam L lam).toLp _

theorem norm_eLam_sq {L : ℝ} (hL : 0 ≤ L) (lam : ℝ) : ‖eLam L lam‖ ^ 2 = L := by
  have h := L2.inner_def (𝕜 := ℂ) (eLam L lam) (eLam L lam)
  have hs := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (eLam L lam)
  have hae : ∀ᵐ x ∂(volume.restrict (Iset L)),
      inner ℂ ((eLam L lam) x) ((eLam L lam) x) = (1 : ℂ) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_eLam L lam)] with x hx
    rw [inner_self_eq_norm_sq_to_K]
    have : (eLam L lam) x = Complex.exp (((lam * x : ℝ) : ℂ) * Complex.I) := hx
    rw [this, norm_cexp_real_mul_I]; simp
  have h3 : inner ℂ (eLam L lam) (eLam L lam) = ((L : ℝ) : ℂ) := by
    rw [h, integral_congr_ae hae]
    simp [Iset, Measure.real]
    exact hL
  have h4 : ((‖eLam L lam‖ : ℝ) : ℂ) ^ 2 = ((L : ℝ) : ℂ) := by
    rw [← h3, hs]
    simp
  exact_mod_cast h4

/-- `f̂(λ) = ⟨e_λ, f⟩` in `L²(I)`. -/
theorem fhat_eq_inner (L : ℝ) (f : Lp ℂ 2 (volume.restrict (Iset L))) (lam : ℝ) :
    fhat L f lam = inner ℂ (eLam L lam) f := by
  rw [L2.inner_def]
  unfold fhat
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_eLam L lam)] with x hx
  have : (eLam L lam) x = Complex.exp (((lam * x : ℝ) : ℂ) * Complex.I) := hx
  rw [this]
  simp only [RCLike.inner_apply]
  rw [← Complex.exp_conj]
  simp [mul_comm]

/-- **Bessel at each frequency.** For an orthonormal family in `L²(I)`, `Σ_j |f̂_j(λ)|² ≤ L`. -/
theorem sum_norm_fhat_sq_le {L : ℝ} (hL : 0 ≤ L) {n : ℕ}
    (f : Fin n → Lp ℂ 2 (volume.restrict (Iset L))) (hf : Orthonormal ℂ f) (lam : ℝ) :
    ∑ j, ‖fhat L (f j) lam‖ ^ 2 ≤ L := by
  have h := hf.sum_inner_products_le (s := Finset.univ) (x := eLam L lam)
  rw [norm_eLam_sq hL] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fhat_eq_inner, ← norm_inner_symm]

theorem continuous_fhat (L : ℝ) (f : Lp ℂ 2 (volume.restrict (Iset L))) :
    Continuous (fhat L f) := by
  have hint : Integrable (fun x => ‖(f : ℝ → ℂ) x‖) (volume.restrict (Iset L)) :=
    (Lp.memLp f).integrable (by norm_num) |>.norm
  refine continuous_of_dominated (bound := fun x => ‖(f : ℝ → ℂ) x‖) ?_ ?_ hint ?_
  · intro lam
    exact ((by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (-(lam * x : ℝ) * Complex.I)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)
  · intro lam
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul]
    have : ‖Complex.exp (-(lam * x : ℝ) * Complex.I)‖ = 1 := by
      have := norm_cexp_real_mul_I (-(lam * x))
      simpa using this
    rw [this, one_mul]
  · refine Filter.Eventually.of_forall fun x => ?_
    fun_prop

/-- **The time-band Hilbert–Schmidt bound.** For every orthonormal family `f_1, …, f_n` in `L²(I)`,
`Σ_j ‖P_R f_j‖² ≤ L R / π`. -/
theorem sum_bandEnergy_le {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) {n : ℕ}
    (f : Fin n → Lp ℂ 2 (volume.restrict (Iset L))) (hf : Orthonormal ℂ f) :
    ∑ j, bandEnergy L R (f j) ≤ L * R / Real.pi := by
  unfold bandEnergy
  rw [← Finset.mul_sum]
  have hint : ∀ j, IntegrableOn (fun lam => ‖fhat L (f j) lam‖ ^ 2) (Icc (-R) R) := fun j =>
    ((continuous_fhat L (f j)).norm.pow 2).integrableOn_Icc
  rw [← integral_finsetSum _ (fun j _ => hint j)]
  have hle : ∫ lam in Icc (-R) R, ∑ j, ‖fhat L (f j) lam‖ ^ 2 ≤ ∫ _lam in Icc (-R) R, L := by
    refine setIntegral_mono_on (integrable_finsetSum _ (fun j _ => hint j))
      (integrableOn_const (by simp)) measurableSet_Icc (fun lam _ => ?_)
    exact sum_norm_fhat_sq_le hL f hf lam
  have hc : ∫ _lam in Icc (-R) R, L = 2 * R * L := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc]
    have : (ENNReal.ofReal (R - -R)).toReal = 2 * R := by
      rw [ENNReal.toReal_ofReal (by linarith)]; ring
    rw [this, smul_eq_mul]
  have hpi := Real.pi_pos
  calc 1 / (2 * Real.pi) * ∫ lam in Icc (-R) R, ∑ j, ‖fhat L (f j) lam‖ ^ 2
      ≤ 1 / (2 * Real.pi) * (2 * R * L) := by
        apply mul_le_mul_of_nonneg_left (hc ▸ hle) (by positivity)
    _ = L * R / Real.pi := by field_simp

end GppTimeBand

#print axioms GppTimeBand.norm_eLam_sq
#print axioms GppTimeBand.fhat_eq_inner
#print axioms GppTimeBand.continuous_fhat
#print axioms GppTimeBand.sum_bandEnergy_le
