/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.MomentBounds
import GppVerify.RiemannHypothesis.PairingDensity
import Mathlib.Tactic

/-!
# Actual integral bounds

Actual packet amplitude bounded by packet `L¹` integral
(`actual_amplitude_le`), tree `norm_hline_le`.  Moment-weighted
packet amplitude bounded by moment integral
(`actual_moment_amplitude_le`).  Heuristic reading: these are
actual integral inputs for derivative bound; computing packet
and moment integrals for normalized packets, and identifying
derivative amplitude with moment-weighted transform, are named
obligations.  Heuristic reading: shifted control fails
prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppActualIntegrals

open GppPairingDensity GppMeyerSpectralWeil GppArchimedeanId

/-- Actual packet amplitude `L¹` bound. -/
theorem actual_amplitude_le (f : ℝ → ℝ) (t : ℝ) :
    ‖hline f t‖ ≤ ∫ u : ℝ, |f u| :=
  norm_hline_le t

/-- Moment-weighted packet amplitude bound. -/
theorem actual_moment_amplitude_le (f : ℝ → ℝ) (t : ℝ) :
    ‖hline (fun u => u * f u) t‖ ≤ ∫ u : ℝ, |u * f u| :=
  norm_hline_le t

end GppActualIntegrals

end

#print axioms GppActualIntegrals.actual_amplitude_le
#print axioms GppActualIntegrals.actual_moment_amplitude_le
