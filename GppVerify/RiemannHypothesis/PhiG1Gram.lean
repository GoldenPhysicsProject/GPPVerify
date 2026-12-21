/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# `Φ_{g₁}`, layer 1: the Gaussian family `g_n` and its Gram identity

On `H = L²((0,∞), dx)` put `g_n(x) = e^{-π n² x²}` (`n ≥ 1`). This module
proves, concretely and with named hypotheses only:

* each `g_n` is a genuine element of `H`;
* the Gram identity `⟨g_m, g_n⟩ = 1 / (2 √(m² + n²))`;
* the pointwise product law `conj (g_m x) * g_n x = exp (-π (m² + n²) x²)`.

This is the first layer of the bounded spread-dilation intertwiner `Φ_{g₁}`
(source: the GPPDiscovery5 derivation note, audited at exact scope). The Schur
bound, the operator `Φ`, strict injectivity and the intertwinings are built on
top of this layer in the follow-up modules.
-/

noncomputable section

namespace GppPhiG1Gram

open MeasureTheory Set Real

/-- The half-line measure `dx` on `(0,∞)`. -/
abbrev μpos : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

/-- The Hilbert space `H = L²((0,∞), dx)` over `ℂ`. -/
abbrev H : Type := Lp ℂ 2 μpos

/-- The Gaussian `g_c(x) = exp(-π c² x²)` as a complex-valued function. -/
def gaussFn (c : ℝ) (x : ℝ) : ℂ := ((Real.exp (-(π * c ^ 2 * x ^ 2)) : ℝ) : ℂ)

theorem gaussFn_continuous (c : ℝ) : Continuous (gaussFn c) := by
  unfold gaussFn
  fun_prop

/-- The product law: `conj (g_a x) * g_b x = exp (-π (a² + b²) x²)`. -/
theorem conj_gaussFn_mul (a b x : ℝ) :
    (starRingEnd ℂ) (gaussFn a x) * gaussFn b x =
      ((Real.exp (-((π * (a ^ 2 + b ^ 2)) * x ^ 2)) : ℝ) : ℂ) := by
  unfold gaussFn
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem norm_gaussFn_sq (c x : ℝ) :
    ‖gaussFn c x‖ ^ 2 = Real.exp (-((π * (2 * c ^ 2)) * x ^ 2)) := by
  unfold gaussFn
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
  congr 1
  ring

theorem memLp_gaussFn {c : ℝ} (hc : c ≠ 0) : MemLp (gaussFn c) 2 μpos := by
  rw [memLp_two_iff_integrable_sq_norm (gaussFn_continuous c).aestronglyMeasurable]
  simp_rw [norm_gaussFn_sq]
  have hb : 0 < π * (2 * c ^ 2) := by positivity
  have := (integrable_exp_neg_mul_sq hb).integrableOn (s := Ioi (0 : ℝ))
  have h : IntegrableOn (fun x : ℝ => Real.exp (-(π * (2 * c ^ 2) * x ^ 2))) (Ioi 0) volume := by
    simpa only [neg_mul] using this
  exact h

theorem pnat_cast_ne_zero (n : ℕ+) : (n : ℝ) ≠ 0 := by
  have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  exact this.ne'

/-- `g_n` as an element of `H = L²((0,∞), dx)`. -/
def gL (n : ℕ+) : H := (memLp_gaussFn (pnat_cast_ne_zero n)).toLp (gaussFn (n : ℝ))

theorem gL_ae (n : ℕ+) : (gL n : ℝ → ℂ) =ᵐ[μpos] gaussFn (n : ℝ) :=
  MemLp.coeFn_toLp _

/-- **Gram identity.** `⟨g_m, g_n⟩ = 1 / (2 √(m² + n²))`. -/
theorem inner_gL (m n : ℕ+) :
    inner ℂ (gL m) (gL n) =
      (((1 : ℝ) / (2 * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  have h1 : ∀ᵐ x ∂μpos, inner ℂ ((gL m : H) x) ((gL n : H) x) =
      ((Real.exp (-(π * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) * x ^ 2) : ℝ) : ℂ) := by
    filter_upwards [gL_ae m, gL_ae n] with x hm hn
    rw [hm, hn, RCLike.inner_apply, mul_comm, conj_gaussFn_mul, neg_mul]
  rw [integral_congr_ae h1, integral_complex_ofReal]
  congr 1
  have hs : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.pos
    positivity
  have := integral_gaussian_Ioi (π * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
  show ∫ x in Ioi (0 : ℝ), Real.exp (-(π * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) * x ^ 2) = _
  rw [this]
  have hpi : π / (π * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) = ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)⁻¹ := by
    field_simp
  rw [hpi, Real.sqrt_inv]
  field_simp

end GppPhiG1Gram
