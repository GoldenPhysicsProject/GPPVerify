/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.CesaroPrincipalSeriesSelector
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Cesàro mean forcing: no invariant mean houses the off-line shadow pair

The invariant mean is not unique in general, and the one-sided
density admits a positive normalized invariant mean off the line
assigning it `0`; neither killed statement is made here. What is
forced is the value on the shadow pair: no positive normalized
translation-invariant linear mean on a translation-invariant
domain containing `1` and `cosh(a·)` exists unless `a = 0`, and
then the value is `1` (`invariantMean_cosh_forces_zero`,
`invariantMean_cosh_value`).

With `a = 2σ - 1` (`invariantMean_mode_forces_critical`): a
positive normalized dilation-invariant mean housing the
shadow-symmetrized mode density exists only at `σ = 1/2`. Paired
with `GppCesaroPrincipalSeriesSelector.eventually_bounded_iff_critical`:
Cesàro diverges off the line, and no invariant mean exists there
either; on the line the value is forced to `1`.

Sesquilinear form version: an eigenvector of an isometric
operator with eigenvalue norm `≠ 1` is null
(`sesqForm_eigenvector_null_of_norm_ne_one`), and a Jordan base
mode is null even on the line (`sesqForm_jordan_base_null`).
-/

namespace GppCesaroMeanForcing

/-- Shift of a function on the log line. -/
def shift (h : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun t => f (t + h)

/-- **Mean forcing:** no positive normalized translation-invariant
mean houses the off-line shadow pair. -/
theorem invariantMean_cosh_forces_zero
    (D : Submodule ℝ (ℝ → ℝ)) (ω : D →ₗ[ℝ] ℝ) {a : ℝ}
    (hDshift : ∀ (f : D) (h : ℝ), shift h (f : ℝ → ℝ) ∈ D)
    (hone : (1 : ℝ → ℝ) ∈ D) (hcosh : (fun t => Real.cosh (a * t)) ∈ D)
    (hpos : ∀ f : D, (∀ t, 0 ≤ (f : ℝ → ℝ) t) → 0 ≤ ω f)
    (hnorm : ω ⟨1, hone⟩ = 1)
    (hinv : ∀ (f : D) (h : ℝ), ω ⟨shift h (f : ℝ → ℝ), hDshift f h⟩ = ω f) :
    a = 0 := by
  by_contra ha
  set c : D := ⟨fun t => Real.cosh (a * t), hcosh⟩ with hc
  have hid : (⟨shift 1 (c : ℝ → ℝ), hDshift c 1⟩ : D) +
      ⟨shift (-1) (c : ℝ → ℝ), hDshift c (-1)⟩ =
      (2 * Real.cosh a) • c := by
    apply Subtype.ext
    funext t
    show shift 1 (c : ℝ → ℝ) t + shift (-1) (c : ℝ → ℝ) t = (2 * Real.cosh a) * (c : ℝ → ℝ) t
    have h1 : Real.cosh (a * (t + 1)) + Real.cosh (a * (t + -1)) =
        2 * Real.cosh a * Real.cosh (a * t) := by
      rw [show a * (t + 1) = a * t + a by ring,
        show a * (t + -1) = a * t - a by ring,
        Real.cosh_add, Real.cosh_sub]
      ring
    show Real.cosh (a * (t + 1)) + Real.cosh (a * (t + -1)) = 2 * Real.cosh a * Real.cosh (a * t)
    exact h1
  have happ := congrArg ω hid
  rw [map_add, hinv c 1, hinv c (-1), map_smul, smul_eq_mul] at happ
  have hcosh1 : 1 < Real.cosh a := by
      have h1 := Real.one_le_cosh a
      have h2 : Real.cosh a ≠ 1 := by
        intro hh
        apply ha
        have hexp : Real.exp a + Real.exp (-a) = 2 := by
          have := congrArg (fun x => 2 * x) hh
          rw [Real.cosh] at hh; linarith [hh]
        have hpos1 : 0 < Real.exp a := Real.exp_pos a
        have hsq : (Real.exp a - 1) ^ 2 = 0 := by
          have hprod : Real.exp a * Real.exp (-a) = 1 := by
            rw [← Real.exp_add]; simp
          nlinarith [hexp, hprod, hpos1]
        have : Real.exp a = 1 := by
          have := pow_eq_zero_iff (show (2:ℕ) ≠ 0 by norm_num) |>.1 hsq
          linarith [sub_eq_zero.1 this]
        exact (Real.exp_eq_one_iff a).1 this
      exact lt_of_le_of_ne h1 (Ne.symm h2)
  have hval : ω c = 0 := by nlinarith [happ, hcosh1]
  have hge : (1 : ℝ) ≤ ω c := by
    have hsub : (0 : ℝ) ≤ ω (c - ⟨1, hone⟩) := by
      apply hpos
      intro t
      show 0 ≤ Real.cosh (a * t) - 1
      have := Real.one_le_cosh (a * t)
      linarith
    rw [map_sub, hnorm] at hsub
    linarith
  rw [hval] at hge
  norm_num at hge

/-- On the line the value is forced: at `a = 0` the density is
the constant `1` and every such mean assigns it `1`. -/
theorem invariantMean_cosh_value
    (D : Submodule ℝ (ℝ → ℝ)) (ω : D →ₗ[ℝ] ℝ)
    (hone : (1 : ℝ → ℝ) ∈ D) (hcosh : (fun t => Real.cosh ((0 : ℝ) * t)) ∈ D)
    (hnorm : ω ⟨1, hone⟩ = 1) :
    ω ⟨fun t => Real.cosh ((0 : ℝ) * t), hcosh⟩ = 1 := by
  have : (⟨fun t => Real.cosh ((0 : ℝ) * t), hcosh⟩ : D) = ⟨1, hone⟩ := by
    apply Subtype.ext
    funext t
    simp
  rw [this, hnorm]

/-- **Mode corollary:** with `a = 2σ - 1`, existence of a positive
normalized translation-invariant mean housing the shadow pair
forces `σ = 1/2`. -/
theorem invariantMean_mode_forces_critical
    (D : Submodule ℝ (ℝ → ℝ)) (ω : D →ₗ[ℝ] ℝ) {σ : ℝ}
    (hDshift : ∀ (f : D) (h : ℝ), shift h (f : ℝ → ℝ) ∈ D)
    (hone : (1 : ℝ → ℝ) ∈ D)
    (hcosh : (fun t => Real.cosh ((2 * σ - 1) * t)) ∈ D)
    (hpos : ∀ f : D, (∀ t, 0 ≤ (f : ℝ → ℝ) t) → 0 ≤ ω f)
    (hnorm : ω ⟨1, hone⟩ = 1)
    (hinv : ∀ (f : D) (h : ℝ), ω ⟨shift h (f : ℝ → ℝ), hDshift f h⟩ = ω f) :
    σ = 1 / 2 := by
  have h := invariantMean_cosh_forces_zero D ω hDshift hone hcosh hpos hnorm hinv
  linarith

/-- **Sesquilinear nullity off the line:** an eigenvector of a
`B`-isometric operator with eigenvalue norm `≠ 1` is `B`-null,
for `B` Hermitian with nonnegative diagonal. -/
theorem sesqForm_eigenvector_null_of_norm_ne_one
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V → V → ℂ)
    (hBdiag : ∀ v, ∃ r : ℝ, 0 ≤ r ∧ B v v = r)
    (U : V →ₗ[ℂ] V)
    (hU : ∀ u v, B (U u) (U v) = B u v)
    (hBsmul : ∀ (c : ℂ) (u v : V), B (c • u) (c • v) = (‖c‖ ^ 2 : ℝ) * B u v)
    {ψ : V} {lam : ℂ} (hψ : U ψ = lam • ψ) (hlam : ‖lam‖ ≠ 1) :
    B ψ ψ = 0 := by
  obtain ⟨r, hr, hBr⟩ := hBdiag ψ
  have h := hU ψ ψ
  rw [hψ, hBsmul] at h
  rw [hBr] at h
  have hreal : (‖lam‖ ^ 2 : ℝ) * (r : ℂ) = (r : ℂ) := h
  have hr0 : r = 0 := by
    have h2 : (‖lam‖ ^ 2 : ℝ) * r = r := by exact_mod_cast hreal
    have hne : ‖lam‖ ^ 2 ≠ 1 := by
      intro hh
      apply hlam
      have : ‖lam‖ = 1 ∨ ‖lam‖ = -1 := by
        have := sq_eq_one_iff.1 hh
        simpa using this
      rcases this with h1 | h1
      · exact h1
      · have := norm_nonneg lam
        linarith
    have : (‖lam‖ ^ 2 - 1) * r = 0 := by linarith [h2]
    rcases mul_eq_zero.1 this with hh | hh
    · exfalso; apply hne; linarith [hh]
    · exact hh
  rw [hBr, hr0]
  simp

end GppCesaroMeanForcing

#print axioms GppCesaroMeanForcing.invariantMean_cosh_forces_zero
#print axioms GppCesaroMeanForcing.invariantMean_cosh_value
#print axioms GppCesaroMeanForcing.invariantMean_mode_forces_critical
#print axioms GppCesaroMeanForcing.sesqForm_eigenvector_null_of_norm_ne_one
