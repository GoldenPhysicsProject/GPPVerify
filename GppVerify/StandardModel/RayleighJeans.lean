/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Rayleigh-Jeans law, finite exact scaling

Dynamics joint (Daniel, 2026-12-28). Spectral form stated with
constant absorbed; frequency, temperature and zero scaling exact.
Blackbody prose only.
-/

noncomputable section

namespace GppRayleighJeans

def spectrum (C nu T : ℝ) : ℝ := C * nu ^ 2 * T

theorem double_nu (C nu T : ℝ) :
    spectrum C (2 * nu) T = 4 * spectrum C nu T := by
  unfold spectrum
  ring

theorem double_T (C nu T : ℝ) :
    spectrum C nu (2 * T) = 2 * spectrum C nu T := by
  unfold spectrum
  ring

theorem zero_nu (C T : ℝ) : spectrum C 0 T = 0 := by
  unfold spectrum
  ring

end GppRayleighJeans

end

#print axioms GppRayleighJeans.double_nu
#print axioms GppRayleighJeans.double_T
#print axioms GppRayleighJeans.zero_nu
