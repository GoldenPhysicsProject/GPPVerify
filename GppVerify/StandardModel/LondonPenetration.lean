/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# London penetration, finite exact form

Dynamics joint (Daniel, 2026-12-28). Form `B(x) = B₀ exp(-x/λ)`
stated: ratio at penetration depth, half-depth, surface
field. Derivation prose only.
-/

noncomputable section

namespace GppLondon

def field (B₀ lam x : ℝ) : ℝ := B₀ * Real.exp (-x / lam)

theorem ratio_at_depth {B₀ lam : ℝ} (hB : B₀ ≠ 0) (hlam : lam ≠ 0) :
    field B₀ lam lam / B₀ = Real.exp (-1) := by
  unfold field
  field_simp

theorem half_depth {lam : ℝ} (hlam : lam ≠ 0) :
    Real.exp (-(lam * Real.log 2) / lam) = 1 / 2 := by
  rw [show -(lam * Real.log 2) / lam = -Real.log 2 by field_simp,
    Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

/-- Surface field: at `x = 0` no attenuation for any `λ ≠ 0`.
(The `λ = 0` division convention would be perfect screening, the
opposite limit; large `λ` is the unscreened limit, prose only.) -/
theorem control {B₀ lam : ℝ} (hlam : lam ≠ 0) :
    field B₀ lam 0 = B₀ := by
  unfold field
  simp

end GppLondon

end

#print axioms GppLondon.ratio_at_depth
#print axioms GppLondon.half_depth
#print axioms GppLondon.control
