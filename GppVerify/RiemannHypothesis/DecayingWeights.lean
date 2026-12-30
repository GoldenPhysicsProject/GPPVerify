/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.WeightsCandidate
import Mathlib.Tactic

/-!
# Decaying weights: harmonic lower bound kills the tail

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. Weights must decay for tail summability, but prime
growth pushes them up. This module proves the impossibility side at
exact scope: if tail terms at lag `2` are bounded below by a harmonic
profile `c / (k+2)` with `c > 0`, the tail diverges
(`not_summable_tail_of_harmonic_lower`), by comparison with the
harmonic series. Half-density weights `w n ≳ 1/√n` give exactly such
a lower bound at lag `2`, since `w k * w (2k) ≳ 1/k`; that
identification is heuristic scope here, the proved statement is the
harmonic-lower-bound falsifier. A decaying candidate must therefore
beat half-density at composites while staying large at primes, an
arithmetic profile, or the sup-norm contraction route is impossible
and a different norm is required. Existence of such a profile for
the prime targets is the named obligation; it is not asserted. The
shifted control fails prime-lag matching earlier.
-/

noncomputable section

namespace GppDecayingWeights

/-- Harmonic lower bound on lag-`2` tail terms kills summability. -/
theorem not_summable_tail_of_harmonic_lower {w : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hlower : ∀ k : ℕ, c / (k + 2 : ℝ) ≤ w (k + 2) * w (2 * (k + 2))) :
    ¬ Summable (fun k : ℕ => w (k + 2) * w (2 * (k + 2))) := by
  intro hsumm
  have hcomp : Summable (fun k : ℕ => c / (k + 2 : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun k => by positivity)
      hlower hsumm
  have hscaled : Summable (fun k : ℕ => (1 : ℝ) / (k + 2 : ℝ)) := by
    have h := hcomp.mul_left c⁻¹
    simp only [← mul_div_assoc, inv_mul_cancel₀ hc.ne', one_div] at h
    exact h
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / n) := by
    apply (summable_nat_add_iff 2).mp
    have hcast : (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ))
        = fun k : ℕ => (1 : ℝ) / (k + 2 : ℝ) := by
      funext k
      norm_cast
    rw [hcast]
    exact hscaled
  exact Real.not_summable_one_div_natCast hnat

end GppDecayingWeights

end

#print axioms GppDecayingWeights.not_summable_tail_of_harmonic_lower
