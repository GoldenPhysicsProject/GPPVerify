/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ArchimedeanCelestial
import GppVerify.RiemannHypothesis.GlobalCompletedFactorization
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The Gaussian state, its dilates, and the orbit sum for the completed zeta function

The Gaussian `g(x) = e^{-πx²}` is the self-dual ground state (`mellin_gaussian`: its Mellin
transform is `½ Γℝ`). Three exact statements tie it to the celestial picture:

* `mellin_gaussian_dilate`: the dilate `g(n·)` has Mellin transform `n^{-s} · ½ Γℝ(s)`; dilation
  by `n` is the factor `n^{-s}`.
* `completedRiemannZeta_hasSum_orbit`: for `Re s > 1`, `Λ(s) = Σ_{n ≥ 1} 2 · Mellin[g(n·)](s)`,
  the completed zeta function is the sum of the Mellin transforms of the orbit of the Gaussian
  under the dilations `x ↦ n x`. Below the first prime frequency `log 2` only the term `n = 1`
  is visible in the dilation-density picture.
* `mellin_quartic_gaussian`: the celestial Gaussian `e^{-πω⁴}` has
  `∫₀^∞ e^{-πω⁴} ω^{Δ-1} dω = ¼ Γℝ(Δ/2)`; the substitution `x = ω²` is the dictionary `Δ = 2s`,
  and `quartic_gaussian_dilate_eq` records that the dilation `ω ↦ λω` of the celestial Gaussian
  is the dilation `x ↦ λ²x` of the arithmetic Gaussian.

Source: the book's Tate passage (Gaussian as the standard test function at infinity,
`Λ` as the Mellin transform of `θ − 1`, `θ` the sum of the Gaussian over its integer dilates),
restated with Mathlib's normalisations (`Λ = completedRiemannZeta`).
-/

open Complex MeasureTheory Set Real

namespace GppGaussianOrbit

/-- The Gaussian state `e^{-πx²}` as a complex-valued function. -/
noncomputable def gaussian (x : ℝ) : ℂ := (Real.exp (-Real.pi * x ^ 2) : ℂ)

/-- The Gaussian state is the function whose Mellin transform is `½ Γℝ`. -/
theorem mellin_gaussian' {s : ℂ} (hs : 0 < s.re) :
    mellin gaussian s = (1 / 2 : ℂ) * Gammaℝ s :=
  GppArchimedeanCelestial.mellin_gaussian hs

/-- Dilation by `n > 0` multiplies the Mellin transform of the Gaussian by `n^{-s}`. -/
theorem mellin_gaussian_dilate {n : ℝ} (hn : 0 < n) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ => gaussian (n * x)) s = (n : ℂ) ^ (-s) * ((1 / 2 : ℂ) * Gammaℝ s) := by
  rw [mellin_comp_mul_left gaussian s hn, mellin_gaussian' hs, smul_eq_mul]

/-- **The orbit sum.** For `Re s > 1`, the completed zeta function is the sum over `n ≥ 1` of twice
the Mellin transform of the Gaussian dilated by `n`. -/
theorem completedRiemannZeta_hasSum_orbit {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => 2 * mellin (fun x : ℝ => gaussian (((n : ℝ) + 1) * x)) s)
      (completedRiemannZeta s) := by
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    have := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    simpa using this
  have hterm : ∀ n : ℕ, 2 * mellin (fun x : ℝ => gaussian (((n : ℝ) + 1) * x)) s =
      Gammaℝ s * (1 / ((n : ℂ) + 1) ^ s) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [mellin_gaussian_dilate hn hs0, Complex.cpow_neg]
    push_cast
    ring
  have h := hsum.hasSum.mul_left (Gammaℝ s)
  have hΛ : completedRiemannZeta s = Gammaℝ s * ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s := by
    rw [GppGlobalCompleted.completedRiemannZeta_eq_GammaR_mul_zeta hs0,
      zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hf : (fun n : ℕ => 2 * mellin (fun x : ℝ => gaussian (((n : ℝ) + 1) * x)) s) =
      fun n : ℕ => Gammaℝ s * (1 / ((n : ℂ) + 1) ^ s) := funext hterm
  rw [hΛ, hf]
  exact h

/-- The celestial Gaussian `e^{-πω⁴}`. -/
noncomputable def quarticGaussian (ω : ℝ) : ℂ := (Real.exp (-Real.pi * ω ^ 4) : ℂ)

/-- The celestial Gaussian is the arithmetic Gaussian evaluated at `ω²`. -/
theorem quarticGaussian_eq (ω : ℝ) : quarticGaussian ω = gaussian (ω ^ (2 : ℝ)) := by
  simp only [quarticGaussian, gaussian]
  rw [show ω ^ (2 : ℝ) = ω ^ 2 from by exact_mod_cast Real.rpow_natCast ω 2]
  congr 2
  ring

/-- **The dictionary `Δ = 2s`.** `∫₀^∞ e^{-πω⁴} ω^{Δ-1} dω = ¼ Γℝ(Δ/2)` for `Re Δ > 0`. -/
theorem mellin_quartic_gaussian {Δ : ℂ} (hΔ : 0 < Δ.re) :
    mellin quarticGaussian Δ = (1 / 4 : ℂ) * Gammaℝ (Δ / 2) := by
  have hq : quarticGaussian = fun t : ℝ => gaussian (t ^ (2 : ℝ)) := funext quarticGaussian_eq
  have hre : 0 < (Δ / 2).re := by
    rw [Complex.div_ofNat_re]; positivity
  have h3 : (Δ / ((2 : ℝ) : ℂ)) = Δ / 2 := by push_cast; ring
  rw [hq, mellin_comp_rpow gaussian Δ 2, h3, mellin_gaussian' hre, Complex.real_smul, abs_two]
  push_cast
  ring

/-- The celestial dilation `ω ↦ λω` of the quartic Gaussian is the arithmetic dilation `x ↦ λ²x`. -/
theorem quarticGaussian_dilate_eq (l ω : ℝ) :
    quarticGaussian (l * ω) = gaussian (l ^ 2 * ω ^ 2) := by
  simp only [quarticGaussian, gaussian]
  congr 2
  ring

/-! ### The squaring map `ω = κ²` as an isometry and a Mellin relation -/

/-- Substitution `ω = κ²` on the half line: `∫ 2κ · g(κ²) dκ = ∫ g(ω) dω`. -/
theorem integral_two_mul_comp_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ κ in Ioi (0 : ℝ), (2 * κ) • g (κ ^ 2) = ∫ ω in Ioi (0 : ℝ), g ω := by
  have h := integral_comp_rpow_Ioi g (p := 2) two_ne_zero
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun κ _ => ?_
  simp only [abs_two, Real.rpow_two]
  norm_num

/-- **Isometry for the Lebesgue measure.** `h ↦ h(κ²)` carries `L²((0,∞), dω)` isometrically
onto `L²((0,∞), 2κ dκ)`: `∫ ‖h(κ²)‖² 2κ dκ = ∫ ‖h(ω)‖² dω`. -/
theorem integral_norm_sq_comp_sq (h : ℝ → ℂ) :
    ∫ κ in Ioi (0 : ℝ), ‖h (κ ^ 2)‖ ^ 2 * (2 * κ) = ∫ ω in Ioi (0 : ℝ), ‖h ω‖ ^ 2 := by
  have := integral_two_mul_comp_sq (fun ω : ℝ => ‖h ω‖ ^ 2)
  simp only [smul_eq_mul] at this
  rw [← this]
  exact setIntegral_congr_fun measurableSet_Ioi fun κ _ => by ring

/-- **The intertwining isometry of the book** (`Ψ h (κ) = √2 · h(κ²)`) for the multiplicative
measure: `∫ ‖√2 · h(κ²)‖² dκ/κ = ∫ ‖h(ω)‖² dω/ω`. -/
theorem integral_norm_sq_sqrt_two_comp_sq (h : ℝ → ℂ) :
    ∫ κ in Ioi (0 : ℝ), ‖(Real.sqrt 2 : ℂ) * h (κ ^ 2)‖ ^ 2 / κ =
      ∫ ω in Ioi (0 : ℝ), ‖h ω‖ ^ 2 / ω := by
  have := integral_two_mul_comp_sq (fun ω : ℝ => ‖h ω‖ ^ 2 / ω)
  simp only [smul_eq_mul] at this
  rw [← this]
  refine setIntegral_congr_fun measurableSet_Ioi fun κ hκ => ?_
  have hκ0 : (0 : ℝ) < κ := hκ
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

/-- **Mellin relation of the dictionary.** `∫₀^∞ h(κ²) κ^{Δ-1} dκ = ½ ∫₀^∞ h(ω) ω^{Δ/2-1} dω`, so
the celestial Mellin variable `Δ` is twice the arithmetic variable `s = Δ/2`. -/
theorem mellin_comp_sq (h : ℝ → ℂ) (Δ : ℂ) :
    mellin (fun κ : ℝ => h (κ ^ 2)) Δ = (1 / 2 : ℂ) * mellin h (Δ / 2) := by
  have := mellin_comp_rpow h Δ 2
  simp only [Real.rpow_two, abs_two, Complex.real_smul] at this
  rw [this]
  push_cast
  ring

/-- The book's normalisation: `M_cel[Ψ h](Δ) = (1/√2) · M_ad[h](Δ/2)` for `Ψ h (κ) = √2 · h(κ²)`. -/
theorem mellin_sqrt_two_comp_sq (h : ℝ → ℂ) (Δ : ℂ) :
    mellin (fun κ : ℝ => (Real.sqrt 2 : ℂ) * h (κ ^ 2)) Δ =
      (1 / (Real.sqrt 2 : ℂ)) * mellin h (Δ / 2) := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; simp
  have hc := mellin_const_smul (fun κ : ℝ => h (κ ^ 2)) Δ (Real.sqrt 2 : ℂ)
  simp only [smul_eq_mul] at hc
  rw [hc, mellin_comp_sq]
  field_simp
  linear_combination hs * mellin h (Δ / 2)

/-! ### The affine dictionary is forced, and the Casimir on the principal series -/

/-- An affine map `φ(s) = a s + b` that intertwines `s ↦ 1 - s` with `Δ ↦ 2 - Δ` and sends the
zeta pole `s = 1` to the stress-tensor dimension `Δ = 2` is `φ(s) = 2s`. -/
theorem affine_dictionary_unique {a b : ℂ}
    (hinv : ∀ s : ℂ, a * (1 - s) + b = 2 - (a * s + b)) (hpole : a * 1 + b = 2) :
    a = 2 ∧ b = 0 := by
  have h0 := hinv 0
  refine ⟨?_, ?_⟩
  · linear_combination 2 * hpole - h0
  · linear_combination h0 - hpole

/-- On the principal series `Δ = 1 + iλ` the quantity `Δ (Δ - 2)` equals `-(1 + λ²)`. -/
theorem principal_series_casimir (l : ℝ) :
    (1 + (l : ℂ) * Complex.I) * ((1 + (l : ℂ) * Complex.I) - 2) = -(1 + (l : ℂ) ^ 2) := by
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Under `Δ = 2 s` with `s = 1/2 + iH`, the same quantity is `-(1 + 4 H²)`. -/
theorem dictionary_casimir (H : ℝ) :
    (2 * (1 / 2 + (H : ℂ) * Complex.I)) * ((2 * (1 / 2 + (H : ℂ) * Complex.I)) - 2) =
      -(1 + 4 * (H : ℂ) ^ 2) := by
  ring_nf
  rw [Complex.I_sq]
  ring

end GppGaussianOrbit
