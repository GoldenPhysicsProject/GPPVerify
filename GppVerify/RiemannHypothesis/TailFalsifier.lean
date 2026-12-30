/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.LogProfile
import Mathlib.Tactic

/-!
# Tail falsifier: harmonic lower bound on a subsequence

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. For the log-corrected profile, lag-`2` tail terms at
prime indices carry `log² p / p` shape, heuristic reading. This module
proves the exact falsifier mechanism: if tail terms along an injective
subsequence are bounded below by a harmonic profile `c / (j+2)` with
`c > 0`, the full tail diverges
(`not_summable_of_subsequence_harmonic_lower`), since summability
passes to subsequences and harmonic comparison applies. Verifying the
lower bound for the log profile at prime indices, with `Ω` read as
total prime factor count, is the named obligation; it is not asserted.
The shifted control fails prime-lag matching earlier.
-/

noncomputable section

namespace GppTailFalsifier

/-- Harmonic lower bound along an injective subsequence kills the tail. -/
theorem not_summable_of_subsequence_harmonic_lower
    {w : ℕ → ℝ} {φ : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c) (hφ : Function.Injective φ)
    (hlower : ∀ j : ℕ,
      c / (j + 2 : ℝ) ≤ w (φ j + 2) * w (2 * (φ j + 2))) :
    ¬ Summable (fun k : ℕ => w (k + 2) * w (2 * (k + 2))) := by
  intro hsumm
  have hsub : Summable (fun j : ℕ => w (φ j + 2) * w (2 * (φ j + 2))) :=
    hsumm.comp_injective hφ
  have hcomp : Summable (fun j : ℕ => c / (j + 2 : ℝ)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hlower hsub
  have hscaled : Summable (fun j : ℕ => (1 : ℝ) / (j + 2 : ℝ)) := by
    have h := hcomp.mul_left c⁻¹
    simp only [← mul_div_assoc, inv_mul_cancel₀ hc.ne'] at h
    exact h
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / n) := by
    apply (summable_nat_add_iff 2).mp
    have hcast : (fun j : ℕ => (1 : ℝ) / ((j + 2 : ℕ) : ℝ))
        = fun j : ℕ => (1 : ℝ) / (j + 2 : ℝ) := by
      funext j
      norm_cast
    rw [hcast]
    exact hscaled
  exact Real.not_summable_one_div_natCast hnat

end GppTailFalsifier

end

#print axioms GppTailFalsifier.not_summable_of_subsequence_harmonic_lower
