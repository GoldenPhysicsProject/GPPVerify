/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.AbelPsiSlopeConjectureFinite
import Mathlib.Tactic

/-!
# Abel theta identification conjecture, finite

Touchstone Abel, BamBam identification, Daniel
2026-12-24: summation by parts theta partial
sums, coefficient4c vehicle. Failure log
coefficient4 finite killed, integral owed.
Root fix pending. `s = Δ` regardless.
-/

noncomputable section

open Finset

namespace GppAbelThetaIdentificationConjectureFinite

theorem abel_theta_by_parts (f g : ℕ → ℝ) {m n : ℕ} (hmn : m < n) :
    ∑ i ∈ Ico m n, f i * g i =
      f (n - 1) * (∑ i ∈ range n, g i)
        - f m * (∑ i ∈ range m, g i)
        - ∑ i ∈ Ico m (n - 1),
            (f (i + 1) - f i) * (∑ j ∈ range (i + 1), g j) := by
  simpa [smul_eq_mul] using sum_Ico_by_parts f g hmn

end GppAbelThetaIdentificationConjectureFinite

end

#print axioms GppAbelThetaIdentificationConjectureFinite.abel_theta_by_parts
