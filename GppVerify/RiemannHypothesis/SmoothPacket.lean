/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.NormalizedPackets
import Mathlib.Tactic

/-!
# Smooth packet integral bounds

The Gaussian packet `(1 / √π) * exp (-u ^ 2)` is smooth
(`gaussianPacket_contDiff`), its `L¹` integral is exactly one
(`gaussianPacket_integral_abs`), so its critical-line
amplitude is at most one everywhere
(`gaussianPacket_amplitude_le`).  Its moment integral is at
most `√2` (`gaussianPacket_moment_integral_le`), so the
moment-weighted amplitude is at most `√2`
(`gaussianPacket_moment_le`).  Heuristic reading: smoothness
plus normalization controls both integrals for this packet;
uniform spread constants over packet families remain named
obligations.  Heuristic reading: shifted control fails
prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppSmoothPacket

open MeasureTheory GppNormalizedPackets
open scoped ContDiff

/-- The normalized Gaussian packet. -/
def gaussianPacket : ℝ → ℝ :=
  fun u => (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2)

/-- Gaussian packet is smooth. -/
theorem gaussianPacket_contDiff :
    ContDiff ℝ ∞ gaussianPacket := by
  unfold gaussianPacket
  fun_prop

/-- Gaussian packet is positive. -/
theorem gaussianPacket_pos (u : ℝ) : 0 < gaussianPacket u := by
  unfold gaussianPacket
  positivity

/-- Gaussian packet `L¹` integral is exactly one. -/
theorem gaussianPacket_integral_abs :
    (∫ u : ℝ, |gaussianPacket u|) = 1 := by
  have h : (fun u : ℝ => |gaussianPacket u|) = gaussianPacket := by
    funext u
    exact abs_of_pos (gaussianPacket_pos u)
  rw [h]
  unfold gaussianPacket
  rw [integral_const_mul]
  have hg := integral_gaussian (1 : ℝ)
  simp at hg
  rw [hg]
  field_simp

/-- Gaussian packet amplitude at most one everywhere. -/
theorem gaussianPacket_amplitude_le (t : ℝ) :
    ‖GppArchimedeanId.hline gaussianPacket t‖ ≤ 1 :=
  normalized_amplitude_le gaussianPacket
    (le_of_eq gaussianPacket_integral_abs) t

/-- Pointwise moment domination by the wider Gaussian. -/
theorem moment_pointwise (u : ℝ) :
    |u * gaussianPacket u| ≤
      (1 / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
  have hu : |u| ≤ Real.exp (u ^ 2 / 2) := by
    rw [← sq_le_sq₀ (abs_nonneg u) (Real.exp_pos _).le]
    rw [sq_abs]
    have hsq : (Real.exp (u ^ 2 / 2)) ^ 2 = Real.exp (u ^ 2) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hsq]
    have := Real.add_one_le_exp (u ^ 2)
    linarith [sq_nonneg u]
  unfold gaussianPacket
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) <
    (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))]
  have hprod : |u| * Real.exp (-u ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    calc |u| * Real.exp (-u ^ 2)
        ≤ Real.exp (u ^ 2 / 2) * Real.exp (-u ^ 2) :=
          mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
          rw [← Real.exp_add]
          ring_nf
  calc |u| * ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))
      = (1 / Real.sqrt Real.pi) * (|u| * Real.exp (-u ^ 2)) := by ring
    _ ≤ (1 / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)

/-- Gaussian packet moment integral at most `√2`. -/
theorem gaussianPacket_moment_integral_le :
    (∫ u : ℝ, |u * gaussianPacket u|) ≤ Real.sqrt 2 := by
  have hint : Integrable
      (fun u : ℝ => (1 / Real.sqrt Real.pi) *
        Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hle := integral_mono_ae
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (1 / Real.sqrt Real.pi) |>.mono' ((continuous_id.mul gaussianPacket_contDiff.continuous).abs.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_abs]
        exact moment_pointwise u))
    hint
    (Filter.Eventually.of_forall moment_pointwise)
  refine le_trans hle ?_
  rw [integral_const_mul]
  have hg := integral_gaussian (1 / 2 : ℝ)
  rw [hg]
  have h2 : Real.sqrt (Real.pi / (1 / 2 : ℝ)) =
      Real.sqrt Real.pi * Real.sqrt 2 := by
    rw [show Real.pi / (1 / 2 : ℝ) = Real.pi * 2 by ring,
      Real.sqrt_mul Real.pi_pos.le]
  rw [h2]
  field_simp
  norm_num

/-- Gaussian packet moment amplitude at most `√2`. -/
theorem gaussianPacket_moment_le (t : ℝ) :
    ‖GppArchimedeanId.hline (fun u => u * gaussianPacket u) t‖ ≤
      Real.sqrt 2 :=
  normalized_moment_le gaussianPacket
    gaussianPacket_moment_integral_le t

end GppSmoothPacket

end

#print axioms GppSmoothPacket.gaussianPacket_contDiff
#print axioms GppSmoothPacket.gaussianPacket_integral_abs
#print axioms GppSmoothPacket.gaussianPacket_amplitude_le
#print axioms GppSmoothPacket.gaussianPacket_moment_integral_le
#print axioms GppSmoothPacket.gaussianPacket_moment_le
