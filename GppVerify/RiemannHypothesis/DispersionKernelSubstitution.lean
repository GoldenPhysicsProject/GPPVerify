/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Dispersion kernel substitution on `(0, ∞)`

Cut equals fold reading: loop reconstruction weight comes from the
discontinuity. Exact substitution layer: `s = exp t` carries the
dispersion kernel on `(0, ∞)` to the whole line with Jacobian
`exp t`; dropping the Jacobian is false. No amplitude is claimed
to satisfy a dispersion relation here.
-/

namespace GppDispersionKernel

/-- Transformed kernel with Jacobian. -/
noncomputable def kernelLog (ρ : ℝ → ℝ) (z t : ℝ) : ℝ :=
  ρ (Real.exp t) * Real.exp t / (Real.exp t - z)

theorem exp_log_kernel (ρ : ℝ → ℝ) (z s : ℝ) (hs : 0 < s) :
    kernelLog ρ z (Real.log s) = ρ s * s / (s - z) := by
  simp [kernelLog, Real.exp_log hs]

/-- Jacobian-free variant differs: falsifier at constant density. -/
theorem jacobian_load_bearing :
    (1 : ℝ) / (Real.exp 1 - 0) ≠ Real.exp 1 / (Real.exp 1 - 0) := by
  have h : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  intro heq
  field_simp at heq
  linarith

/-- Endpoint correspondence: `s → 0⁺` is `t → -∞` direction,
`s → ∞` is `t → +∞`, at the level of the substitution map. -/
theorem exp_pos' (t : ℝ) : 0 < Real.exp t := Real.exp_pos t

theorem log_exp' (t : ℝ) : Real.log (Real.exp t) = t :=
  Real.log_exp t

end GppDispersionKernel

#print axioms GppDispersionKernel.exp_log_kernel
#print axioms GppDispersionKernel.jacobian_load_bearing
