/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code, spec by Heart)
-/
import GppVerify.RiemannHypothesis.ArchimedeanScatteringRatio
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Strict unimodularity pinning of `σ = 1/2`, local places

`s = Δ` regardless; this is the mechanism layer, at exact scope.

Local scattering ratios at real `σ ∈ (0, 1)`:

* **Finite prime** `p ≥ 2`: `(1 - p^{-σ}) / (1 - p^{-(1-σ)}) = 1 ↔ σ = 1/2`.
* **`F_θ` form** for `|θ| < 1/2`: `(1 - p^{-(1/2+θ)}) / (1 - p^{-(1/2-θ)}) = 1 ↔ θ = 0`.
* **Archimedean place**: with `γ_ℝ(σ) = π^{-σ/2} Γ(σ/2)`,
  `γ_ℝ(1-σ) / γ_ℝ(σ) = 1 ↔ σ = 1/2`. The proof is log-convexity of `Γ`
  (Mathlib `Real.convexOn_log_Gamma`) with the slope bound `slope(1/2, 1) = -log π`:
  `y ↦ log Γ(y) - y log π` is strictly decreasing on `(0, 1/2]`, and both
  `σ/2` and `(1-σ)/2` lie in `(0, 1/2)`.

Scope, exact. These are real `r = 0` statements about the local ratios: the
hypothesis at a given place is unimodularity of the local scattering ratio at
real argument. At fixed `r ≠ 0` the finite-prime ratio can also reach modulus
one off the line, so the pinning takes `r = 0`, or unimodularity for all `r`.
The decomposition of the global sewing operator into local factors is the
adelic layer; this module covers the local lemmas.
-/

noncomputable section

open Real

namespace GppECorrScatteringSigmaHalf

/-! ### Finite prime -/

/-- **Finite prime.** For `p ≥ 2` and `σ ∈ (0, 1)`,
`(1 - p^{-σ}) / (1 - p^{-(1-σ)}) = 1 ↔ σ = 1/2`. -/
theorem finite_prime_unimodular_iff_half {p : ℕ} (hp : 1 < p) {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    (1 - (p : ℝ) ^ (-σ)) / (1 - (p : ℝ) ^ (-(1 - σ))) = 1 ↔ σ = 1 / 2 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hden : 0 < 1 - (p : ℝ) ^ (-(1 - σ)) := by
    have : (p : ℝ) ^ (-(1 - σ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp' (by linarith)
    linarith
  rw [div_eq_one_iff_eq hden.ne']
  constructor
  · intro h
    have h' : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (-(1 - σ)) := by linarith
    have hle := (Real.rpow_le_rpow_left_iff hp').mp h'.le
    have hge := (Real.rpow_le_rpow_left_iff hp').mp h'.ge
    linarith
  · intro h
    subst h
    norm_num

/-- **`F_θ` form.** For `p ≥ 2` and `|θ| < 1/2`,
`(1 - p^{-(1/2+θ)}) / (1 - p^{-(1/2-θ)}) = 1 ↔ θ = 0`. -/
theorem finite_prime_ftheta_unimodular_iff_zero {p : ℕ} (hp : 1 < p) {θ : ℝ} (hθ : |θ| < 1 / 2) :
    (1 - (p : ℝ) ^ (-(1 / 2 + θ))) / (1 - (p : ℝ) ^ (-(1 / 2 - θ))) = 1 ↔ θ = 0 := by
  have hb := abs_lt.mp hθ
  have h := finite_prime_unimodular_iff_half hp (σ := 1 / 2 + θ) (by linarith) (by linarith)
  have e : -(1 - (1 / 2 + θ)) = -(1 / 2 - θ) := by ring
  rw [e] at h
  rw [h]
  constructor <;> intro x <;> linarith

/-! ### Archimedean place -/

/-- `log Γ(y) - y log π` drops along `(0, 1/2]`: the slope of the convex `log Γ`
between `1/2` and `1` is `-log π`, which bounds every earlier slope. -/
theorem logGamma_sub_lt {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h12 : y₁ < y₂) (h2 : y₂ ≤ 1 / 2) :
    Real.log (Real.Gamma y₂) - y₂ * Real.log Real.pi
      < Real.log (Real.Gamma y₁) - y₁ * Real.log Real.pi := by
  have hc : ConvexOn ℝ (Set.Ioi 0) (Real.log ∘ Real.Gamma) := Real.convexOn_log_Gamma
  have hlogpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have hG1 : Real.log (Real.Gamma 1) = 0 := by simp
  have hGh : Real.log (Real.Gamma (1 / 2)) = Real.log Real.pi / 2 := by
    rw [Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le]
  -- slope of log Γ between 1/2 and 1
  have hs : (Real.log (Real.Gamma 1) - Real.log (Real.Gamma (1 / 2))) / (1 - 1 / 2)
      = -Real.log Real.pi := by
    rw [hG1, hGh]; ring
  have key : (Real.log (Real.Gamma y₂) - Real.log (Real.Gamma y₁)) / (y₂ - y₁)
      ≤ -Real.log Real.pi := by
    rcases lt_or_eq_of_le h2 with h2' | h2'
    · have a := hc.slope_mono_adjacent (x := y₁) (y := y₂) (z := 1 / 2)
        (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr (by norm_num)) h12 h2'
      have b := hc.slope_mono_adjacent (x := y₂) (y := 1 / 2) (z := 1)
        (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by norm_num)) h2' (by norm_num)
      simp only [Function.comp] at a b
      rw [hs] at b
      linarith
    · subst h2'
      have b := hc.slope_mono_adjacent (x := y₁) (y := 1 / 2) (z := 1)
        (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr (by norm_num)) h12 (by norm_num)
      simp only [Function.comp] at b
      rw [hs] at b
      exact b
  have hpos : 0 < y₂ - y₁ := by linarith
  rw [div_le_iff₀ hpos] at key
  nlinarith [key, hlogpi, hpos]

/-- `h(y) = π^{-y} Γ(y)` is strictly decreasing on `(0, 1/2]`. -/
theorem pi_rpow_Gamma_lt {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h12 : y₁ < y₂) (h2 : y₂ ≤ 1 / 2) :
    Real.pi ^ (-y₂) * Real.Gamma y₂ < Real.pi ^ (-y₁) * Real.Gamma y₁ := by
  have key := logGamma_sub_lt h1 h12 h2
  have rep : ∀ y : ℝ, 0 < y →
      Real.pi ^ (-y) * Real.Gamma y = Real.exp (Real.log (Real.Gamma y) - y * Real.log Real.pi) := by
    intro y hy
    have e : Real.exp (Real.log Real.pi * -y) = (Real.exp (y * Real.log Real.pi))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [Real.rpow_def_of_pos Real.pi_pos, e, Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos hy)]
    ring
  rw [rep y₁ h1, rep y₂ (by linarith)]
  exact Real.exp_lt_exp.mpr key

/-- **Archimedean place.** For `σ ∈ (0, 1)`,
`γ_ℝ(1-σ) / γ_ℝ(σ) = 1 ↔ σ = 1/2`, with `γ_ℝ(σ) = π^{-σ/2} Γ(σ/2)`. -/
theorem arch_unimodular_iff_half {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    ((Real.pi : ℝ) ^ (-(1 - σ) / 2) * Real.Gamma ((1 - σ) / 2)) /
      ((Real.pi : ℝ) ^ (-σ / 2) * Real.Gamma (σ / 2)) = 1 ↔ σ = 1 / 2 := by
  have e1 : -(1 - σ) / 2 = -((1 - σ) / 2) := by ring
  have e2 : -σ / 2 = -(σ / 2) := by ring
  rw [e1, e2]
  have hden : 0 < Real.pi ^ (-(σ / 2)) * Real.Gamma (σ / 2) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  rw [div_eq_one_iff_eq hden.ne']
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- σ < 1/2 : σ/2 < (1-σ)/2 ≤ 1/2, so the right side is larger
      have := pi_rpow_Gamma_lt (y₁ := σ / 2) (y₂ := (1 - σ) / 2) (by linarith) (by linarith)
        (by linarith)
      linarith
    · have := pi_rpow_Gamma_lt (y₁ := (1 - σ) / 2) (y₂ := σ / 2) (by linarith) (by linarith)
        (by linarith)
      linarith
  · intro h
    subst h
    norm_num

/-- At real `x`, the complex `γ_ℝ` is the real expression `π^{-x/2} Γ(x/2)`. -/
theorem gammaR_ofReal (x : ℝ) :
    Complex.Gammaℝ (x : ℂ) = ((Real.pi ^ (-x / 2) * Real.Gamma (x / 2) : ℝ) : ℂ) := by
  rw [Complex.Gammaℝ_def]
  have h1 : (-(x : ℂ) / 2) = ((-x / 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ← Complex.ofReal_cpow Real.pi_pos.le, Complex.Gamma_ofReal]
  push_cast
  rfl

/-- The complex scattering ratio at real `σ ∈ (0, 1)` has the real-ratio modulus, so
`arch_unimodular_iff_half` is the strict form of
`GppArchimedeanScattering.scattering_unimodular` off the critical line. -/
theorem norm_S_ofReal {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    ‖GppArchimedeanScattering.S (σ : ℂ)‖ =
      ((Real.pi : ℝ) ^ (-(1 - σ) / 2) * Real.Gamma ((1 - σ) / 2)) /
        ((Real.pi : ℝ) ^ (-σ / 2) * Real.Gamma (σ / 2)) := by
  have hnum : ((1 : ℂ) - σ) = ((1 - σ : ℝ) : ℂ) := by push_cast; ring
  unfold GppArchimedeanScattering.S
  rw [hnum, gammaR_ofReal, gammaR_ofReal, ← Complex.ofReal_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact div_nonneg
    (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by linarith)).le)
    (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by linarith)).le)

/-! ### Axiom audit -/

#print axioms finite_prime_unimodular_iff_half
#print axioms finite_prime_ftheta_unimodular_iff_zero
#print axioms logGamma_sub_lt
#print axioms pi_rpow_Gamma_lt
#print axioms arch_unimodular_iff_half
#print axioms gammaR_ofReal
#print axioms norm_S_ofReal

end GppECorrScatteringSigmaHalf
