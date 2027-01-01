/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.UniformSpread
import GppVerify.RiemannHypothesis.FamilyUniform
import Mathlib.Tactic

/-!
# Actual prime family uniform bound

Prime packet at prime `p` is the scaled Gaussian at Haar
scale `log p` (`primePacket`).  Its `L¹` integral is exactly
one (`primePacket_integral_abs`), amplitude at most one for
every prime and frequency (`primePacket_amplitude_le`), and
moment integral at most `√2 / log 2` uniformly over primes
(`primePacket_moment_uniform`), since `log p ≥ log 2`, with
moment amplitude likewise (`primePacket_moment_le`).
Heuristic reading: prime scale `log p` is bounded below by
the smallest prime, so the prime family inherits uniform
spread constants; identifying this packet family with the
actual prime-side operator remains named obligation.
Heuristic reading: shifted control fails prime-lag matching
earlier, at prime step.
-/

noncomputable section

namespace GppPrimeFamilyUniform

open MeasureTheory GppUniformSpread GppNormalizedPackets

/-- Prime packet: scaled Gaussian at Haar scale `log p`. -/
def primePacket (p : ℕ) : ℝ → ℝ :=
  scaledGaussian (Real.log p)

/-- Prime scale is positive. -/
theorem prime_log_pos {p : ℕ} (hp : p.Prime) :
    0 < Real.log p :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

/-- Prime scale at least `log 2`. -/
theorem prime_log_ge {p : ℕ} (hp : p.Prime) :
    Real.log 2 ≤ Real.log p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)

/-- Prime packet `L¹` integral exactly one. -/
theorem primePacket_integral_abs {p : ℕ} (hp : p.Prime) :
    (∫ u : ℝ, |primePacket p u|) = 1 :=
  scaledGaussian_integral_abs (prime_log_pos hp)

/-- Prime packet amplitude at most one, uniformly. -/
theorem primePacket_amplitude_le {p : ℕ} (hp : p.Prime) (t : ℝ) :
    ‖GppArchimedeanId.hline (primePacket p) t‖ ≤ 1 :=
  scaledGaussian_amplitude_le (prime_log_pos hp) t

/-- Prime packet moment integral uniform over primes. -/
theorem primePacket_moment_uniform {p : ℕ} (hp : p.Prime) :
    (∫ u : ℝ, |u * primePacket p u|) ≤
      Real.sqrt 2 / Real.log 2 := by
  refine le_trans (scaledGaussian_moment_integral_le
    (prime_log_pos hp)) ?_
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 2)
    (Real.log_pos (by norm_num)) (prime_log_ge hp)

/-- Prime packet moment amplitude uniform over primes. -/
theorem primePacket_moment_le {p : ℕ} (hp : p.Prime) (t : ℝ) :
    ‖GppArchimedeanId.hline (fun u => u * primePacket p u) t‖ ≤
      Real.sqrt 2 / Real.log 2 :=
  normalized_moment_le (primePacket p)
    (primePacket_moment_uniform hp) t

end GppPrimeFamilyUniform

end

#print axioms GppPrimeFamilyUniform.primePacket_integral_abs
#print axioms GppPrimeFamilyUniform.primePacket_amplitude_le
#print axioms GppPrimeFamilyUniform.primePacket_moment_uniform
#print axioms GppPrimeFamilyUniform.primePacket_moment_le
