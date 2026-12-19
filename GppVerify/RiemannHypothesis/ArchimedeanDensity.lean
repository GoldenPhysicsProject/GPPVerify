/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ZeroCountingFinite
import Mathlib.Tactic

/-!
# Archimedean density, finite layer

`s = Δ` regardless; mechanism layer. Smooth zero density is
archimedean: `(1/2π) log(T/2π)`. Finite form: density is
positive above `2π`, increasing in height, and phase
accumulation over an interval is density times length in the
constant-density approximation. Primes supply fluctuation
around this archimedean mean.
-/

noncomputable section

namespace GppArchimedeanDensity

/-- Smooth archimedean density at height `T`. -/
def archDensity (T : ℝ) : ℝ :=
  Real.log (T / (2 * Real.pi)) / (2 * Real.pi)

theorem archDensity_pos {T : ℝ} (hT : 2 * Real.pi < T) :
    0 < archDensity T := by
  unfold archDensity
  apply div_pos _ (by positivity)
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 * Real.pi)]
  linarith

/-- Density increases with height: zeros crowd logarithmically. -/
theorem archDensity_mono {T₁ T₂ : ℝ}
    (h₁ : 0 < T₁) (h : T₁ ≤ T₂) :
    archDensity T₁ ≤ archDensity T₂ := by
  unfold archDensity
  apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ 2 * Real.pi)
  apply Real.log_le_log (by positivity)
  apply div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2 * Real.pi)

/-- Phase accumulation, constant-density form. -/
def phaseAccum (T len : ℝ) : ℝ :=
  archDensity T * len

theorem phaseAccum_pos {T len : ℝ}
    (hT : 2 * Real.pi < T) (hlen : 0 < len) :
    0 < phaseAccum T len :=
  mul_pos (archDensity_pos hT) hlen

end GppArchimedeanDensity

end

#print axioms GppArchimedeanDensity.archDensity_mono
