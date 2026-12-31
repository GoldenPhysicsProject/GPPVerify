/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.SmoothPacket
import Mathlib.Tactic

/-!
# Uniform spread family constants

The scaled Gaussian family `a * gaussianPacket (a * u)`,
`a > 0`, has `L¹` integral exactly one at every scale
(`scaledGaussian_integral_abs`), so amplitude at most one
uniformly in scale and frequency
(`scaledGaussian_amplitude_le`).  Its moment integral is at
most `√2 / a` (`scaledGaussian_moment_integral_le`), hence
at most `√2` uniformly for `a ≥ 1`
(`scaledGaussian_moment_uniform`), with moment amplitude
likewise (`scaledGaussian_moment_le`).  Heuristic reading:
normalization plus a lower scale bound gives uniform spread
constants for this family; arbitrary packet families remain
named obligations.  Heuristic reading: shifted control fails
prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppUniformSpread

open MeasureTheory GppSmoothPacket GppNormalizedPackets

/-- Scaled Gaussian packet at scale `a`. -/
def scaledGaussian (a : ℝ) : ℝ → ℝ :=
  fun u => a * gaussianPacket (a * u)

/-- Scaled Gaussian `L¹` integral is exactly one. -/
theorem scaledGaussian_integral_abs {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, |scaledGaussian a u|) = 1 := by
  have h : (fun u : ℝ => |scaledGaussian a u|) =
      fun u => a * |gaussianPacket (a * u)| := by
    funext u
    unfold scaledGaussian
    rw [abs_mul, abs_of_pos ha]
  rw [h, integral_const_mul]
  have hcomp := Measure.integral_comp_mul_left
    (fun v : ℝ => |gaussianPacket v|) a
  rw [abs_of_pos (inv_pos.mpr ha), smul_eq_mul, gaussianPacket_integral_abs] at hcomp
  rw [hcomp]
  field_simp

/-- Scaled Gaussian amplitude at most one, uniformly. -/
theorem scaledGaussian_amplitude_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖GppArchimedeanId.hline (scaledGaussian a) t‖ ≤ 1 :=
  normalized_amplitude_le (scaledGaussian a)
    (le_of_eq (scaledGaussian_integral_abs ha)) t

/-- Scaled Gaussian moment integral at most `√2 / a`. -/
theorem scaledGaussian_moment_integral_le {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, |u * scaledGaussian a u|) ≤ Real.sqrt 2 / a := by
  have h : (fun u : ℝ => |u * scaledGaussian a u|) =
      fun u => |(a * u) * gaussianPacket (a * u)| := by
    funext u
    unfold scaledGaussian
    ring_nf
  rw [h]
  have hcomp := Measure.integral_comp_mul_left
    (fun v : ℝ => |v * gaussianPacket v|) a
  rw [abs_of_pos (inv_pos.mpr ha), smul_eq_mul] at hcomp
  rw [hcomp]
  have hle := gaussianPacket_moment_integral_le
  have hpos : (0 : ℝ) < a⁻¹ := inv_pos.mpr ha
  calc a⁻¹ * ∫ v : ℝ, |v * gaussianPacket v|
      ≤ a⁻¹ * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_left hle hpos.le
    _ = Real.sqrt 2 / a := by ring

/-- Uniform moment bound for scales at least one. -/
theorem scaledGaussian_moment_uniform {a : ℝ} (ha : 1 ≤ a) :
    (∫ u : ℝ, |u * scaledGaussian a u|) ≤ Real.sqrt 2 := by
  refine le_trans (scaledGaussian_moment_integral_le
    (lt_of_lt_of_le one_pos ha)) ?_
  rw [div_le_iff₀ (lt_of_lt_of_le one_pos ha)]
  calc Real.sqrt 2 = Real.sqrt 2 * 1 := by ring
    _ ≤ Real.sqrt 2 * a :=
        mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg 2)

/-- Uniform moment amplitude for scales at least one. -/
theorem scaledGaussian_moment_le {a : ℝ} (ha : 1 ≤ a) (t : ℝ) :
    ‖GppArchimedeanId.hline (fun u => u * scaledGaussian a u) t‖ ≤
      Real.sqrt 2 :=
  normalized_moment_le (scaledGaussian a)
    (scaledGaussian_moment_uniform ha) t

end GppUniformSpread

end

#print axioms GppUniformSpread.scaledGaussian_integral_abs
#print axioms GppUniformSpread.scaledGaussian_amplitude_le
#print axioms GppUniformSpread.scaledGaussian_moment_integral_le
#print axioms GppUniformSpread.scaledGaussian_moment_uniform
#print axioms GppUniformSpread.scaledGaussian_moment_le
