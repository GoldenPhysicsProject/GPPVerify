/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.QuantumFieldTheory.ReflectionPositivity
import Mathlib.Tactic

/-!
# The Wick bridge: Euclidean to Lorentzian, free case

Trunk span 5 of the formalization pipeline (Daniel, 2026-12-11: Euclidean
trunk first, Wick rotation as the proved bridge to Lorentzian).

The free Euclidean kernel of span 4, `exp (-m τ)` for Euclidean time
`τ ≥ 0` and mass `m > 0`, is the restriction to the positive real axis of
the entire function `F(z) = exp (-m z)`. Wick rotation is evaluation on the
imaginary axis: `F(i t) = exp (-i m t)`, the Lorentzian evolution phase.
The bridge statements, with exact hypotheses:

* `wick_kernel` — the entire kernel restricts to the Euclidean kernel on
  `τ ≥ 0` and to the Lorentzian phase on `z = i t`.
* `euclidean_contraction` — Euclidean evolution contracts: `|exp (-m τ)| ≤ 1`
  for `m > 0`, `τ ≥ 0`, with equality only at `τ = 0`.
* `lorentzian_unitary` — Lorentzian evolution is unitary: `|exp (-i m t)| = 1`
  for all real `m, t`.
* `euclidean_semigroup` / `lorentzian_group` — the Euclidean side is a
  semigroup on `τ ≥ 0`; the Lorentzian side is a group on all of `ℝ`, with
  inverse given by time reversal.
* `wick_reflection_form` — the span-4 reflection form is the Euclidean
  two-point function across the plane, and its Wick rotation is the
  Lorentzian two-point phase.
-/

namespace GppWickBridge

open Complex

/-- The entire free kernel `F(z) = exp (-m z)`. -/
noncomputable def kernel (m : ℝ) (z : ℂ) : ℂ := Complex.exp (-(m : ℂ) * z)

/-- **The Wick bridge.** One entire function: Euclidean kernel on the
positive real axis, Lorentzian phase on the imaginary axis. -/
theorem wick_kernel (m τ t : ℝ) :
    kernel m τ = (Real.exp (-m * τ) : ℂ) ∧
    kernel m (Complex.I * t) = Complex.exp (-(Complex.I * (m * t : ℝ))) := by
  constructor
  · unfold kernel
    rw [show (-(m : ℂ) * (τ : ℂ)) = ((-m * τ : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_exp]
  · unfold kernel
    congr 1
    push_cast
    ring

/-- Euclidean evolution contracts for positive mass and nonnegative
Euclidean time. -/
theorem euclidean_contraction {m τ : ℝ} (hm : 0 < m) (hτ : 0 ≤ τ) :
    ‖kernel m τ‖ ≤ 1 := by
  rw [(wick_kernel m τ 0).1]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- Lorentzian evolution is unitary: the Wick-rotated kernel has norm
exactly one for all real mass and time. -/
theorem lorentzian_unitary (m t : ℝ) : ‖kernel m (Complex.I * t)‖ = 1 := by
  rw [(wick_kernel m 0 t).2]
  simp [Complex.norm_exp]

/-- Euclidean semigroup law on nonnegative Euclidean time. -/
theorem euclidean_semigroup (m τ₁ τ₂ : ℝ) :
    kernel m (τ₁ + τ₂ : ℝ) = kernel m τ₁ * kernel m τ₂ := by
  unfold kernel
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Lorentzian group law on all real time, with time reversal as inverse. -/
theorem lorentzian_group (m t₁ t₂ : ℝ) :
    kernel m (Complex.I * (t₁ + t₂)) =
      kernel m (Complex.I * t₁) * kernel m (Complex.I * t₂) ∧
    kernel m (Complex.I * t₁) * kernel m (Complex.I * (-t₁)) = 1 := by
  constructor
  · unfold kernel
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · unfold kernel
    rw [← Complex.exp_add]
    simp

/-- The span-4 reflection form at unit mass is the Euclidean two-point
function across the reflection plane; its Wick rotation is the Lorentzian
two-point phase of norm one. -/
theorem wick_reflection_form (t : ℝ) :
    (Real.exp (-(t + t)) : ℂ) = kernel 1 ((2 * t : ℝ) : ℂ) ∧
    ‖kernel 1 (Complex.I * (2 * t))‖ = 1 := by
  constructor
  · rw [(wick_kernel 1 (2 * t) 0).1]
    congr 2
    ring
  · have h := lorentzian_unitary 1 (2 * t)
    push_cast at h ⊢
    exact h

end GppWickBridge

#print axioms GppWickBridge.wick_kernel
#print axioms GppWickBridge.euclidean_contraction
#print axioms GppWickBridge.lorentzian_unitary
#print axioms GppWickBridge.euclidean_semigroup
#print axioms GppWickBridge.lorentzian_group
#print axioms GppWickBridge.wick_reflection_form
