/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.Analysis.MellinPlancherelL2
import Mathlib.Tactic

/-!
# `s` as spectral parameter: conjugation, eigenmodes, affine rigidity

The Mellin–Plancherel isometry onto `L²` is already in tree
(`GppMellinPlancherelL2.mellinL2`, `mellinL2_surjective`,
`mellinL2_norm`): on `Re s = 1/2` the Mellin transform is the
Fourier transform in log coordinates, an isometry onto, so `s`
is the spectral parameter of the unitary dilation group with
multiplicity one. This module adds the three identification
facts around it:

* `logCoord_dilation`: the log-coordinate map
  `(Uf)(t) = e^{t/2} f(e^t)` conjugates the unitary dilation
  `(D_a f)(x) = a^{1/2} f(ax)` to translation by `log a`:
  `U (D_a f) (t) = (Uf) (t + log a)`.
* `eigenmode_classification`: a function on `(0,∞)` homogeneous
  of degree `Δ - 1`, `f(ax) = a^{Δ-1} f(x)` for all `a, x > 0`,
  is a scalar multiple of the mode `x^{Δ-1}`. The joint dilation
  eigenspace is one-dimensional; the Mellin kernel is the mode.
* `affine_rigidity`: a relabelling `Δ = αs + β` preserving the
  shadow and the unitary axis is `Δ = α(s - 1/2) + 1/2` with
  `α` real, one real parameter; additionally preserving the
  Casimir collapses it to `Δ ∈ {s, 1 - s}`, and orientation
  picks `Δ = s`. No continuous freedom remains given the
  generator normalization.
-/

open Complex

namespace GppMellinSpectralParameter

/-- Log-coordinate map `(Uf)(t) = e^{t/2} f(e^t)`. -/
noncomputable def logCoord (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  Real.exp (t / 2) * f (Real.exp t)

/-- Unitary dilation `(D_a f)(x) = a^{1/2} f(ax)`. -/
noncomputable def dilation (a : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  Real.sqrt a * f (a * x)

/-- **Conjugation:** log coordinates turn dilation into
translation by `log a`. -/
theorem logCoord_dilation (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    logCoord (dilation a f) t = logCoord f (t + Real.log a) := by
  unfold logCoord dilation
  have h1 : Real.exp (t + Real.log a) = a * Real.exp t := by
    rw [Real.exp_add, Real.exp_log ha]; ring
  have h2 : (Real.exp ((t + Real.log a) / 2) : ℂ) =
      Real.sqrt a * Real.exp (t / 2) := by
    have h3 : Real.exp ((t + Real.log a) / 2) =
        Real.sqrt a * Real.exp (t / 2) := by
      have h4 : Real.sqrt a = Real.exp (Real.log a / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha]
        congr 1
        ring
      rw [h4, ← Real.exp_add]
      congr 1
      ring
    exact_mod_cast h3
  rw [h1, h2]
  ring

/-- **Eigenmode classification:** homogeneous of degree `Δ - 1`
on `(0,∞)` means scalar multiple of the mode `x^{Δ-1}`. -/
theorem eigenmode_classification (Δ : ℂ) (f : ℝ → ℂ)
    (hf : ∀ a x : ℝ, 0 < a → 0 < x →
      f (a * x) = (a : ℂ) ^ (Δ - 1) * f x) :
    ∀ x : ℝ, 0 < x → f x = f 1 * (x : ℂ) ^ (Δ - 1) := by
  intro x hx
  have h := hf x 1 hx one_pos
  rw [mul_one] at h
  rw [h]
  ring

/-- The mode itself is homogeneous, with dilation eigenvalue
`a^{Δ-1/2}` in unitary normalization. -/
theorem mode_dilation_eigenvalue (Δ : ℂ) {a x : ℝ} (ha : 0 < a)
    (hx : 0 < x) :
    dilation a (fun y => (y : ℂ) ^ (Δ - 1)) x =
      (a : ℂ) ^ (Δ - 1 / 2) * (x : ℂ) ^ (Δ - 1) := by
  unfold dilation
  simp only []
  have hsqrt : (Real.sqrt a : ℂ) = (a : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow]
    rw [Complex.ofReal_cpow ha.le]
    norm_num
  rw [hsqrt]
  have hmul : ((a * x : ℝ) : ℂ) ^ (Δ - 1) =
      (a : ℂ) ^ (Δ - 1) * (x : ℂ) ^ (Δ - 1) := by
    rw [Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg ha.le hx.le (Δ - 1)
  rw [hmul, ← mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast ha.ne')]
  congr 2
  ring

/-- **Affine rigidity, shadow + axis:** `Δ = αs + β` preserving
the shadow `s ↦ 1 - s` and the unitary axis `Re s = 1/2` has
`α` real and `β = (1 - α)/2`. -/
theorem affine_shadow_axis {α β : ℂ}
    (hshadow : ∀ s : ℂ, α * (1 - s) + β = 1 - (α * s + β))
    (haxis : ∀ γ : ℝ, (α * (1 / 2 + γ * I) + β).re = 1 / 2) :
    α.im = 0 ∧ β = (1 - α) / 2 := by
  have h1 := hshadow 0
  have h2 := hshadow 1
  simp at h1 h2
  have hβ : β = (1 - α) / 2 := by linear_combination h1 / 2
  refine ⟨?_, hβ⟩
  have h3 := haxis 1
  rw [hβ] at h3
  simp [Complex.add_re, Complex.mul_re] at h3
  linarith

/-- **Affine rigidity, Casimir collapse:** additionally
preserving the Casimir `Δ(1 - Δ) = s(1 - s)` at two distinct
points forces `α = 1` or `α = -1`, i.e. `Δ = s` or `Δ = 1 - s`;
orientation `α > 0` picks `Δ = s`. -/
theorem affine_casimir_collapse {α : ℝ}
    (hcas : ∀ s : ℝ, (α * (s - 1 / 2) + 1 / 2) *
      (1 - (α * (s - 1 / 2) + 1 / 2)) = s * (1 - s)) :
    α = 1 ∨ α = -1 := by
  have h1 := hcas 0
  have h2 := hcas 1
  have h3 := hcas 2
  have hα : α ^ 2 = 1 := by linarith [h3]
  have : (α - 1) * (α + 1) = 0 := by linarith [hα]
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end GppMellinSpectralParameter

#print axioms GppMellinSpectralParameter.logCoord_dilation
#print axioms GppMellinSpectralParameter.eigenmode_classification
#print axioms GppMellinSpectralParameter.mode_dilation_eigenvalue
#print axioms GppMellinSpectralParameter.affine_shadow_axis
#print axioms GppMellinSpectralParameter.affine_casimir_collapse
