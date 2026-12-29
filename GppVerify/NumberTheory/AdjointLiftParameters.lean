/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Adjoint lift Satake parameters

Langlands joint (Daniel, 2026-12-28). Parameter algebra only: a `GL₂`
parameter `(α, β)`, `β ≠ 0`, lifts to the `GL₃` adjoint parameters
`α / β, 1, β / α`. Trace, determinant, and Euler denominator are
exact; temperedness is preserved forward; the unitary trace identity
holds only under unit hypotheses; the shifted control doubles the
exponent. Automorphic existence of the lift is prose only.
-/

noncomputable section

namespace GppAdjointLift

/-- **Determinant one:** the adjoint parameters multiply to `1`. -/
theorem determinant_one {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (α / β) * 1 * (β / α) = 1 := by
  field_simp

/-- **Euler denominator factorization.** -/
theorem euler_factorization {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (X : ℂ) :
    (1 - (α / β) * X) * (1 - X) * (1 - (β / α) * X) =
      1 - (α / β + 1 + β / α) * X + (α / β + 1 + β / α) * X ^ 2 -
        X ^ 3 := by
  field_simp
  ring

/-- **Temperedness preserved, forward only.** -/
theorem tempered_preserved {α β : ℂ}
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    ‖α / β‖ = 1 ∧ ‖(1 : ℂ)‖ = 1 ∧ ‖β / α‖ = 1 := by
  refine ⟨?_, by simp, ?_⟩ <;> simp [norm_div, hα, hβ]

/-- **Unitary trace identity, unit hypotheses only:** if `‖α‖ = 1`,
then `α / conj α + conj α / α = ‖α + conj α‖² - 2` as reals cast. -/
theorem unitary_trace {α : ℂ} (hα : ‖α‖ = 1) :
    α / (starRingEnd ℂ α) + (starRingEnd ℂ α) / α =
      ((‖α + starRingEnd ℂ α‖ ^ 2 - 2 : ℝ) : ℂ) := by
  have hα0 : α ≠ 0 := by
    intro h
    rw [h] at hα
    simp at hα
  have hnorm : α.re ^ 2 + α.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq α
    rw [hα] at h
    simp [Complex.normSq] at h
    nlinarith [h]
  have hsum : α + starRingEnd ℂ α = ((2 * α.re : ℝ) : ℂ) := by
    simp only [Complex.ext_iff, Complex.add_re, Complex.conj_re,
      Complex.ofReal_re, Complex.add_im, Complex.conj_im,
      Complex.ofReal_im]
    constructor <;> ring
  rw [hsum]
  have hnorm2 : ‖((2 * α.re : ℝ) : ℂ)‖ ^ 2 = 4 * α.re ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [hnorm2]
  have hns : Complex.normSq α = 1 := by
    rw [Complex.normSq_eq_norm_sq, hα]
    norm_num
  have hnsc : Complex.normSq (starRingEnd ℂ α) = 1 := by
    rw [Complex.normSq_conj, hns]
  rw [Complex.ext_iff]
  constructor
  · simp only [Complex.div_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.add_re]
    rw [hns, hnsc]
    field_simp
    nlinarith [hnorm, sq_nonneg α.re, sq_nonneg α.im]
  · simp only [Complex.div_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im, Complex.add_im]
    rw [hns, hnsc]
    field_simp
    ring

/-- **Shifted control:** `α = p^θ`, `β = p^{-θ}`, `θ > 0`, `p > 1`
gives adjoint parameter of norm exactly `p^{2θ}`, exponent doubled,
hence non-tempered. -/
theorem shifted_control {p θ : ℝ} (hp : 1 < p) (hθ : 0 < θ) :
    ‖(((p ^ θ : ℝ) : ℂ)) / ((p ^ (-θ) : ℝ) : ℂ)‖ = p ^ (2 * θ) ∧
      ‖(((p ^ θ : ℝ) : ℂ)) / ((p ^ (-θ) : ℝ) : ℂ)‖ ≠ 1 := by
  have hdiv : p ^ θ / p ^ (-θ) = p ^ (2 * θ) := by
    rw [← Real.rpow_sub (show (0:ℝ) < p by linarith)]
    ring_nf
  have hnorm : ‖(((p ^ θ : ℝ) : ℂ)) / ((p ^ (-θ) : ℝ) : ℂ)‖ =
      p ^ (2 * θ) := by
    rw [← Complex.ofReal_div, hdiv]
    simp [Complex.norm_real,
      abs_of_pos (Real.rpow_pos_of_pos (show (0:ℝ) < p by linarith)
        (2 * θ))]
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  exact ne_of_gt (Real.one_lt_rpow hp (by linarith))

end GppAdjointLift

end

#print axioms GppAdjointLift.determinant_one
#print axioms GppAdjointLift.euler_factorization
#print axioms GppAdjointLift.tempered_preserved
#print axioms GppAdjointLift.unitary_trace
#print axioms GppAdjointLift.shifted_control
