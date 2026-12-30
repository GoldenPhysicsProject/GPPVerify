/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.DerivativeBound
import Mathlib.Tactic

/-!
# Moment bounds form

Amplitude integral bounded by moment integral
(`amplitude_le_moment`): pointwise amplitude bound integrates
to moment bound on finite interval.  Heuristic reading: actual
packet amplitude and derivative amplitude are Fourier integrals
against compactly supported packet and moment-weighted packet,
so moment integrals are verifiable amplitude bounds; computing
them for actual normalized packets is named obligation.
Heuristic reading: shifted control fails prime-lag matching
earlier, at prime step.
-/

noncomputable section

namespace GppMomentBounds

open MeasureTheory intervalIntegral

/-- Pointwise amplitude bound integrates to moment bound. -/
theorem amplitude_le_moment
    (amp mom : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hpoint : ∀ t ∈ Set.Icc a b, amp t ≤ mom t)
    (hampi : IntervalIntegrable amp MeasureTheory.volume a b)
    (hmomi : IntervalIntegrable mom MeasureTheory.volume a b) :
    (∫ t in a..b, amp t) ≤ ∫ t in a..b, mom t :=
  intervalIntegral.integral_mono_on hab hampi hmomi
    (fun t ht => hpoint t (Set.uIcc_of_le hab ▸ ht))

end GppMomentBounds

end

#print axioms GppMomentBounds.amplitude_le_moment
