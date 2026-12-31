/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ActualIntegrals
import Mathlib.Tactic

/-!
# Normalized packet amplitude

Packet with `L¹` integral at most `K` has amplitude at most
`K` everywhere (`normalized_amplitude_le`), and moment packet
likewise (`normalized_moment_le`).  Heuristic reading:
normalization must control packet and moment integrals, not
only total density mass, for spread constants uniform;
verifying those integral bounds for actual normalized packets
is named obligation.  Heuristic reading: shifted control fails
prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppNormalizedPackets

open GppActualIntegrals

/-- Normalized packet amplitude bound. -/
theorem normalized_amplitude_le
    (f : ℝ → ℝ) {K : ℝ} (hK : (∫ u : ℝ, |f u|) ≤ K) (t : ℝ) :
    ‖GppArchimedeanId.hline f t‖ ≤ K :=
  le_trans (actual_amplitude_le f t) hK

/-- Normalized moment packet amplitude bound. -/
theorem normalized_moment_le
    (f : ℝ → ℝ) {K : ℝ}
    (hK : (∫ u : ℝ, |u * f u|) ≤ K) (t : ℝ) :
    ‖GppArchimedeanId.hline (fun u => u * f u) t‖ ≤ K :=
  le_trans (actual_moment_amplitude_le f t) hK

end GppNormalizedPackets

end

#print axioms GppNormalizedPackets.normalized_amplitude_le
#print axioms GppNormalizedPackets.normalized_moment_le
