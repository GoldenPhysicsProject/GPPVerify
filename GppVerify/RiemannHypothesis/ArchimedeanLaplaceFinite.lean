/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.HeatTraceCriterion
import GppVerify.RiemannHypothesis.FiniteHeatSemigroupGram
import Mathlib.Tactic

/-!
# Archimedean Laplace completion: the finite atomic layer

The finite mode sum `K(t) = Σ_a w_a e^{-λ_a t}` (`atomicHeat`) has
exact Laplace transform `Σ_a w_a / (s + λ_a)`
(`integral_atomicHeat_eq_atomicLaplace`). At the archimedean shift
`s = 1 + u` with rates `λ_a = γ_a ^ 2` this is the finite form of
the partial-fraction sum `Σ m_γ / (u + 1 + γ ^ 2)`
(`atomicLaplace_shift_gamma`). Positive weights give a nonnegative
transform, antitone in `s`. Signed weights can cancel exactly
(`signed_cancellation`): positivity or distinct rates are essential
for any uniqueness reading. The infinite completed transform and
the Bernstein converse are not stated here.
-/

open MeasureTheory Set Filter Topology GppHeatTrace
  GppFiniteHeatSemigroupGram

namespace GppArchimedeanLaplaceFinite

/-- Finite atomic Laplace transform `Σ_a w_a / (s + λ_a)`. -/
noncomputable def atomicLaplace {α : Type*} (atoms : Finset α)
    (weight rate : α → ℝ) (s : ℝ) : ℝ :=
  ∑ a ∈ atoms, weight a / (s + rate a)

/-- **Finite Laplace identity:** the Laplace transform of the finite
atomic heat sum is the finite partial-fraction sum. -/
theorem integral_atomicHeat_eq_atomicLaplace {α : Type*}
    (atoms : Finset α) (weight rate : α → ℝ) {s : ℝ}
    (hs : ∀ a ∈ atoms, 0 < s + rate a) :
    ∫ t : ℝ in Ioi (0:ℝ), Real.exp (-(s * t)) *
        atomicHeat atoms weight rate t =
      atomicLaplace atoms weight rate s := by
  have hpt : ∀ t : ℝ, Real.exp (-(s * t)) *
      atomicHeat atoms weight rate t =
      ∑ a ∈ atoms, weight a * Real.exp (-((s + rate a) * t)) := by
    intro t
    unfold atomicHeat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : Real.exp (-(s * t)) * (weight a * Real.exp (-(rate a) * t)) =
        weight a * (Real.exp (-(s * t)) * Real.exp (-(rate a) * t)) := by ring
    rw [this, ← Real.exp_add]
    ring_nf
  simp only [hpt]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_const_mul, resolvent_laplace (hs a ha)]
    ring
  · intro a ha
    have hInt : IntegrableOn
        (fun t : ℝ => Real.exp (-((s + rate a) * t))) (Ioi 0) := by
      simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 (hs a ha)
    exact hInt.const_mul (weight a)

/-- Archimedean shift form: rates `γ_a ^ 2` at `s = 1 + u` give the
finite partial-fraction sum `Σ w_a / (u + 1 + γ_a ^ 2)`. -/
theorem atomicLaplace_shift_gamma {α : Type*} (atoms : Finset α)
    (weight γ : α → ℝ) (u : ℝ) :
    atomicLaplace atoms weight (fun a => γ a ^ 2) (1 + u) =
      ∑ a ∈ atoms, weight a / (u + 1 + γ a ^ 2) := by
  unfold atomicLaplace
  refine Finset.sum_congr rfl fun a _ => ?_
  ring_nf

/-- Positive weights and rates give a nonnegative transform at
positive `s`. -/
theorem atomicLaplace_nonneg {α : Type*} (atoms : Finset α)
    (weight rate : α → ℝ) {s : ℝ} (hs : 0 < s)
    (hw : ∀ a ∈ atoms, 0 ≤ weight a)
    (hr : ∀ a ∈ atoms, 0 ≤ rate a) :
    0 ≤ atomicLaplace atoms weight rate s := by
  unfold atomicLaplace
  refine Finset.sum_nonneg fun a ha => ?_
  exact div_nonneg (hw a ha) (by linarith [hr a ha])

/-- Positive weights give a transform antitone in `s` on the
positive half-line. -/
theorem atomicLaplace_antitoneOn {α : Type*} (atoms : Finset α)
    (weight rate : α → ℝ)
    (hw : ∀ a ∈ atoms, 0 ≤ weight a)
    (hr : ∀ a ∈ atoms, 0 ≤ rate a) :
    AntitoneOn (atomicLaplace atoms weight rate) (Ioi 0) := by
  intro s hs t ht hst
  unfold atomicLaplace
  refine Finset.sum_le_sum fun a ha => ?_
  have h1 : (0:ℝ) < s + rate a := by have hs' : 0 < s := hs; linarith [hr a ha]
  have h2 : s + rate a ≤ t + rate a := by linarith
  exact div_le_div_of_nonneg_left (hw a ha) h1 h2

/-- **Signed cancellation falsifier:** opposite weights at one rate
give the zero transform with nonzero weights. -/
theorem signed_cancellation :
    atomicLaplace (Finset.univ : Finset (Fin 2))
        (fun a => if a = 0 then (1:ℝ) else -1) (fun _ => 1) = (fun _ => (0:ℝ)) ∧
      (fun a : Fin 2 => if a = 0 then (1:ℝ) else -1) 0 ≠ 0 := by
  constructor
  · funext s
    unfold atomicLaplace
    rw [Fin.sum_univ_two]
    simp
    ring
  · simp

end GppArchimedeanLaplaceFinite

#print axioms GppArchimedeanLaplaceFinite.integral_atomicHeat_eq_atomicLaplace
#print axioms GppArchimedeanLaplaceFinite.atomicLaplace_shift_gamma
#print axioms GppArchimedeanLaplaceFinite.atomicLaplace_nonneg
#print axioms GppArchimedeanLaplaceFinite.atomicLaplace_antitoneOn
#print axioms GppArchimedeanLaplaceFinite.signed_cancellation
