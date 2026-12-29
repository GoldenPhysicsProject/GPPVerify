/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Wiedemann-Franz law, finite exact form

Dynamics joint (Daniel, 2026-12-28). Conductivity form stated;
ratio, doubling and zero control exact. Transport prose only.
-/

noncomputable section

namespace GppWiedemannFranz

def kappa (L sigma T : ℝ) : ℝ := L * sigma * T

theorem ratio {L sigma T : ℝ} (hs : sigma ≠ 0) (hT : T ≠ 0) :
    kappa L sigma T / (sigma * T) = L := by
  unfold kappa
  field_simp

theorem doubling (L sigma T : ℝ) :
    kappa L sigma (2 * T) = 2 * kappa L sigma T := by
  unfold kappa
  ring

theorem zero_control (L T : ℝ) : kappa L 0 T = 0 := by
  unfold kappa
  ring

end GppWiedemannFranz

end

#print axioms GppWiedemannFranz.ratio
#print axioms GppWiedemannFranz.doubling
#print axioms GppWiedemannFranz.zero_control
