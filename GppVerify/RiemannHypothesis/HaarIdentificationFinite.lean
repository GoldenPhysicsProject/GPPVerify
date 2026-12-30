/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ResolventFiniteSection
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Haar identification, literal scope

Abstract bilinear form `B`, linear `Ψ : E →ₗ[ℝ] (ℝ → ℂ)`.
`HaarIdentification B Ψ` is the literal statement
`B f f = ∫ t, ‖Ψ f t‖ ^ 2` with integrability, Lebesgue measure
on `ℝ`. Theorems: positivity from identification, diagonal zero
iff `Ψ f = 0` a.e., coset constancy iff `K ≤ ker Ψ`, negative
diagonal admits no identification. Construction of `Ψ` for the
Weil form is separate work.
-/
open MeasureTheory

noncomputable section

namespace GppHaarIdentification

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
variable {Ψ : E →ₗ[ℝ] (ℝ → ℂ)}

/-- The identification statement, literal. -/
def HaarIdentification (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (Ψ : E →ₗ[ℝ] (ℝ → ℂ)) : Prop :=
  ∀ f : E, Integrable (fun t => ‖Ψ f t‖ ^ 2) ∧
    B f f = ∫ t, ‖Ψ f t‖ ^ 2

/-- Positivity is free once the identification is exact. -/
theorem nonneg_of_identification (h : HaarIdentification B Ψ)
    (f : E) : 0 ≤ B f f := by
  rw [(h f).2]
  exact integral_nonneg_of_ae (Filter.Eventually.of_forall
    fun t => sq_nonneg ‖Ψ f t‖)

/-- Diagonal zero iff `Ψ f = 0` a.e., under identification. -/
theorem diagonal_zero_iff_ae (h : HaarIdentification B Ψ) (f : E) :
    B f f = 0 ↔ ∀ᵐ t, Ψ f t = 0 := by
  rw [(h f).2]
  constructor
  · intro h0
    have := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => sq_nonneg ‖Ψ f t‖)
      (h f).1).mp h0
    filter_upwards [this] with t ht
    simp only [Pi.zero_apply] at ht
    exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp ht)
  · intro h0
    apply integral_eq_zero_of_ae
    filter_upwards [h0] with t ht
    simp [ht]

/-- Coset constancy iff `K ≤ ker Ψ`. -/
theorem constant_on_cosets_iff (K : Submodule ℝ E) :
    (∀ f : E, ∀ k ∈ K, Ψ (f + k) = Ψ f) ↔ K ≤ LinearMap.ker Ψ := by
  constructor
  · intro h k hk
    have := h 0 k hk
    simp only [zero_add, map_zero] at this
    exact this
  · intro h f k hk
    rw [map_add, h hk, add_zero]

/-- Negative diagonal admits no identification. -/
theorem no_identification_of_negative {f : E} (hf : B f f < 0) :
    ¬ HaarIdentification B Ψ :=
  fun h => not_lt_of_ge (nonneg_of_identification h f) hf

end GppHaarIdentification

end

#print axioms GppHaarIdentification.nonneg_of_identification
#print axioms GppHaarIdentification.diagonal_zero_iff_ae
#print axioms GppHaarIdentification.constant_on_cosets_iff
#print axioms GppHaarIdentification.no_identification_of_negative
