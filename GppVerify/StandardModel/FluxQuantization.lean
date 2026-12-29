/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Flux quantization, finite exact form

Dynamics joint (Daniel, 2026-12-28). Form `Φ_n = n h/(2e)` stated:
spacing, two-quantum value, single-charge control. Derivation
prose only.
-/

noncomputable section

namespace GppFlux

def flux (h e : ℝ) (n : ℕ) : ℝ := n * (h / (2 * e))

theorem spacing (h e : ℝ) (n : ℕ) :
    flux h e (n + 1) - flux h e n = h / (2 * e) := by
  unfold flux
  push_cast
  ring

theorem two_quantum {h e : ℝ} (he : e ≠ 0) :
    flux h e 2 = h / e := by
  unfold flux
  field_simp
  ring

theorem control_single_charge {h e : ℝ} (he : e ≠ 0) :
    h / e = 2 * (h / (2 * e)) := by
  field_simp
  ring

end GppFlux

end

#print axioms GppFlux.spacing
#print axioms GppFlux.two_quantum
#print axioms GppFlux.control_single_charge
