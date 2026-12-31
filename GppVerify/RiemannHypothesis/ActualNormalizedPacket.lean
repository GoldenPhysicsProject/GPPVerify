/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.NormalizedPackets
import Mathlib.Tactic

/-!
# Actual normalized packet integral bounds

The unit packet, indicator of `[0, 1]`, has `L¹` integral
exactly one (`unitPacket_integral_abs`), so its critical-line
amplitude is at most one everywhere
(`unitPacket_amplitude_le`).  Its moment integral is exactly
one half (`unitPacket_moment_integral_abs`), so the
moment-weighted amplitude is at most one half
(`unitPacket_moment_le`).  Heuristic reading: this verifies
the integral bounds for one actual normalized packet; smooth
packets and uniform spread constants remain named
obligations.  Heuristic reading: shifted control fails
prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppActualNormalizedPacket

open MeasureTheory Set GppNormalizedPackets

/-- The unit packet: indicator of `[0, 1]`. -/
def unitPacket : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ => 1)

/-- Unit packet `L¹` integral is exactly one. -/
theorem unitPacket_integral_abs :
    (∫ u : ℝ, |unitPacket u|) = 1 := by
  have h : (fun u : ℝ => |unitPacket u|) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ => 1) := by
    funext u
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1 <;>
      simp [unitPacket, Set.indicator_of_mem, Set.indicator_of_notMem, hu]
  rw [h, integral_indicator_const]
  · simp
  · exact measurableSet_Icc

/-- Unit packet amplitude at most one everywhere. -/
theorem unitPacket_amplitude_le (t : ℝ) :
    ‖GppArchimedeanId.hline unitPacket t‖ ≤ 1 :=
  normalized_amplitude_le unitPacket (le_of_eq unitPacket_integral_abs) t

/-- Unit packet moment integral is exactly one half. -/
theorem unitPacket_moment_integral_abs :
    (∫ u : ℝ, |u * unitPacket u|) = 1 / 2 := by
  have h : (fun u : ℝ => |u * unitPacket u|) =
      (Set.Icc (0 : ℝ) 1).indicator (fun u => |u|) := by
    funext u
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1 <;>
      simp [unitPacket, Set.indicator_of_mem, Set.indicator_of_notMem, hu]
  rw [h, integral_indicator measurableSet_Icc]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [show (∫ x in (0 : ℝ)..1, |x|) = ∫ x in (0 : ℝ)..1, x ^ 1 from
    intervalIntegral.integral_congr fun x hx => by
      have hx0 : (0 : ℝ) ≤ x := by simpa using hx.left
      simp [abs_of_nonneg hx0]]
  norm_num [integral_pow]

/-- Unit packet moment amplitude at most one half. -/
theorem unitPacket_moment_le (t : ℝ) :
    ‖GppArchimedeanId.hline (fun u => u * unitPacket u) t‖ ≤ 1 / 2 :=
  normalized_moment_le unitPacket
    (le_of_eq unitPacket_moment_integral_abs) t

end GppActualNormalizedPacket

end

#print axioms GppActualNormalizedPacket.unitPacket_integral_abs
#print axioms GppActualNormalizedPacket.unitPacket_amplitude_le
#print axioms GppActualNormalizedPacket.unitPacket_moment_integral_abs
#print axioms GppActualNormalizedPacket.unitPacket_moment_le
