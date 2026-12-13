/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.Analysis.GaussianSelfDualCentre
import Mathlib.Tactic

/-!
# Reflection positivity for the free Euclidean field

Trunk span 4 of the formalization pipeline (Daniel, 2026-12-11: Euclidean
trunk first, reflection positivity on the trunk, Wick rotation as the proved
bridge to Lorentzian).

Euclidean time reflection is `θ t = -t`. For a free field the two-point
kernel across the reflection plane factorizes through the plane: the
reflected pairing of test data supported at positive times is a squared
norm. Concretely, for times `t i` and amplitudes `c i`,

`∑ i, ∑ j, conj (c i) * c j * exp (-(t i + t j)) = ‖∑ i, c i * exp (-t i)‖ ^ 2 ≥ 0`,

the Osterwalder–Schrader reflection-positivity form for the free-field
kernel `K(s, t) = exp (-(s + t))` on the positive half-line. The general
factorized form is proved first: any kernel `K i j = conj (φ i) * φ j`
gives a reflection form that is a squared norm.
-/

namespace GppReflectionPositivity

open Complex Finset

/-- Euclidean time reflection. -/
def theta (t : ℝ) : ℝ := -t

theorem theta_theta (t : ℝ) : theta (theta t) = t := by simp [theta]

theorem theta_pos_of_neg {t : ℝ} (ht : t < 0) : 0 < theta t := by
  simp [theta, ht]

/-- **Reflection positivity, factorized kernel.** If the reflected kernel
factorizes through the reflection plane, `K i j = conj (φ i) * φ j`, the
reflection form is a squared norm, hence nonnegative. -/
theorem reflection_form_factorized {m : ℕ} (φ : Fin m → ℂ) (c : Fin m → ℂ) :
    ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j * ((starRingEnd ℂ) (φ i) * φ j)
      = (starRingEnd ℂ) (∑ i, c i * φ i) * (∑ i, c i * φ i) := by
  rw [map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [map_mul]
  ring

/-- The reflection form of a factorized kernel is nonnegative: it is
`‖∑ i, c i * φ i‖ ^ 2`. -/
theorem reflection_form_nonneg {m : ℕ} (φ : Fin m → ℂ) (c : Fin m → ℂ) :
    0 ≤ (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j *
      ((starRingEnd ℂ) (φ i) * φ j)).re := by
  rw [reflection_form_factorized]
  have h := Complex.mul_conj' (∑ i, c i * φ i)
  rw [mul_comm, h]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re, pow_two]
  exact mul_self_nonneg (‖∑ i, c i * φ i‖)

/-- **Reflection positivity for the free Euclidean field.** The kernel
`K(s, t) = exp (-(s + t))` across the reflection plane gives a nonnegative
reflection form for test data at any finite set of times: it factorizes as
`exp (-s) * exp (-t)` through the plane. -/
theorem free_field_reflection_positivity {m : ℕ} (t : Fin m → ℝ)
    (c : Fin m → ℂ) :
    0 ≤ (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j *
      (Real.exp (-(t i + t j)) : ℂ)).re := by
  have hker : ∀ i j : Fin m, (Real.exp (-(t i + t j)) : ℂ)
      = (starRingEnd ℂ) ((Real.exp (-t i) : ℂ)) * (Real.exp (-t j) : ℂ) := by
    intro i j
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hker]
  exact reflection_form_nonneg (fun i => (Real.exp (-t i) : ℂ)) c

/-- The free-field reflection form is exactly a squared norm. -/
theorem free_field_reflection_form_eq_norm_sq {m : ℕ} (t : Fin m → ℝ)
    (c : Fin m → ℂ) :
    (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j *
      (Real.exp (-(t i + t j)) : ℂ))
      = (starRingEnd ℂ) (∑ i, c i * (Real.exp (-t i) : ℂ)) *
        (∑ i, c i * (Real.exp (-t i) : ℂ)) := by
  have hker : ∀ i j : Fin m, (Real.exp (-(t i + t j)) : ℂ)
      = (starRingEnd ℂ) ((Real.exp (-t i) : ℂ)) * (Real.exp (-t j) : ℂ) := by
    intro i j
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hker]
  exact reflection_form_factorized (fun i => (Real.exp (-t i) : ℂ)) c

end GppReflectionPositivity

#print axioms GppReflectionPositivity.theta_theta
#print axioms GppReflectionPositivity.reflection_form_factorized
#print axioms GppReflectionPositivity.reflection_form_nonneg
#print axioms GppReflectionPositivity.free_field_reflection_positivity
#print axioms GppReflectionPositivity.free_field_reflection_form_eq_norm_sq
