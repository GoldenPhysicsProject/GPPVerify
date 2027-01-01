/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PrimeFamilyUniform
import GppVerify.RiemannHypothesis.PrimeCoeffShell
import GppVerify.RiemannHypothesis.ArithmeticReflectionPositivity
import Mathlib.Tactic

/-!
# Prime packet family identified with prime-side operator

Prime packet height at zero is `log p / √π`
(`primePacket_zero`), so prime coefficient `log p / √p` is
exactly `√π / √p` times packet height
(`coeff_eq_packet_height`).  The prime term of the actual
prime-side operator `primeSide` at a prime is coefficient
times the two shadow samples `g (log p) + g (-log p)`
(`primeSide_prime_term`), hence packet height times those
samples with factor `√π / √p`
(`primeSide_prime_term_packet`).  Heuristic reading: packet
family and prime-side operator carry same prime data, Haar
scale `log p` in packet, coefficient and lag in operator;
prime powers, summability and positivity remain named
obligations.  Heuristic reading: shifted control fails
prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppPrimeOperatorId

open ArithmeticFunction GppPrimeFamilyUniform GppUniformSpread
  GppSmoothPacket GppWeilLadder

/-- Prime packet height at zero. -/
theorem primePacket_zero (p : ℕ) :
    primePacket p 0 = Real.log p / Real.sqrt Real.pi := by
  unfold primePacket scaledGaussian gaussianPacket
  simp [div_eq_mul_inv, mul_comm]

/-- Prime coefficient is packet height times `√π / √p`. -/
theorem coeff_eq_packet_height {p : ℕ} (hp : p.Prime) :
    GppPrimeCoeff.coeff p =
      (Real.sqrt Real.pi / Real.sqrt p) * primePacket p 0 := by
  rw [primePacket_zero]
  unfold GppPrimeCoeff.coeff
  have hpi : Real.sqrt Real.pi ≠ 0 :=
    Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hp' : Real.sqrt (p : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp.pos)
  field_simp

/-- Prime term of actual prime-side operator. -/
theorem primeSide_prime_term {p : ℕ} (hp : p.Prime)
    (g : ℝ → ℝ) :
    (Λ p / Real.sqrt p) *
        (g (Real.log p) + g (-(Real.log p))) =
      GppPrimeCoeff.coeff p *
        (g (Real.log p) + g (-(Real.log p))) := by
  rw [vonMangoldt_apply_prime hp]
  rfl

/-- Prime term through packet height. -/
theorem primeSide_prime_term_packet {p : ℕ} (hp : p.Prime)
    (g : ℝ → ℝ) :
    (Λ p / Real.sqrt p) *
        (g (Real.log p) + g (-(Real.log p))) =
      ((Real.sqrt Real.pi / Real.sqrt p) * primePacket p 0) *
        (g (Real.log p) + g (-(Real.log p))) := by
  rw [primeSide_prime_term hp, coeff_eq_packet_height hp]

end GppPrimeOperatorId

end

#print axioms GppPrimeOperatorId.primePacket_zero
#print axioms GppPrimeOperatorId.coeff_eq_packet_height
#print axioms GppPrimeOperatorId.primeSide_prime_term
#print axioms GppPrimeOperatorId.primeSide_prime_term_packet
