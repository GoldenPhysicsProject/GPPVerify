/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PrimeOperatorIdentification
import Mathlib.Tactic

/-!
# Prime powers term of prime-side operator

At prime power `p ^ k`, `k ≠ 0`, von Mangoldt weight is
still `log p` (`vonMangoldt_prime_pow_eq`), lag is
`k * log p` (`log_prime_pow_eq`), and prime-side term is
`(log p / √(p ^ k)) * (g (k * log p) + g (-(k * log p)))`
(`primeSide_prime_pow_term`), equivalently packet height
form with factor `√π / √(p ^ k)`
(`primeSide_prime_pow_term_packet`).  Heuristic reading:
prime powers are same prime repeated at integer multiples
of Haar lag, weight decaying by half-density; summability
over powers and positivity remain named obligations.
Heuristic reading: shifted control fails prime-lag matching
earlier, at prime step.
-/

noncomputable section

namespace GppPrimePowersTerm

open ArithmeticFunction GppPrimeFamilyUniform GppPrimeOperatorId

/-- Von Mangoldt weight at prime power. -/
theorem vonMangoldt_prime_pow_eq {p k : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) :
    Λ (p ^ k) = Real.log p := by
  rw [vonMangoldt_apply_pow hk, vonMangoldt_apply_prime hp]

/-- Prime power lag is multiple of prime lag. -/
theorem log_prime_pow_eq (p k : ℕ) :
    Real.log ((p ^ k : ℕ) : ℝ) = k * Real.log p := by
  rw [Nat.cast_pow, Real.log_pow]

/-- Prime power term of actual prime-side operator. -/
theorem primeSide_prime_pow_term {p k : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) (g : ℝ → ℝ) :
    (Λ (p ^ k) / Real.sqrt ((p ^ k : ℕ) : ℝ)) *
        (g (Real.log ((p ^ k : ℕ) : ℝ)) +
          g (-(Real.log ((p ^ k : ℕ) : ℝ)))) =
      (Real.log p / Real.sqrt ((p ^ k : ℕ) : ℝ)) *
        (g (k * Real.log p) + g (-(k * Real.log p))) := by
  rw [vonMangoldt_prime_pow_eq hp hk, log_prime_pow_eq]

/-- Prime power term through packet height. -/
theorem primeSide_prime_pow_term_packet {p k : ℕ}
    (hp : p.Prime) (hk : k ≠ 0) (g : ℝ → ℝ) :
    (Λ (p ^ k) / Real.sqrt ((p ^ k : ℕ) : ℝ)) *
        (g (Real.log ((p ^ k : ℕ) : ℝ)) +
          g (-(Real.log ((p ^ k : ℕ) : ℝ)))) =
      ((Real.sqrt Real.pi / Real.sqrt ((p ^ k : ℕ) : ℝ)) *
          primePacket p 0) *
        (g (k * Real.log p) + g (-(k * Real.log p))) := by
  rw [primeSide_prime_pow_term hp hk, primePacket_zero]
  have hpi : Real.sqrt Real.pi ≠ 0 :=
    Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hpk : Real.sqrt ((p ^ k : ℕ) : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by exact_mod_cast pow_pos hp.pos k)
  field_simp

end GppPrimePowersTerm

end

#print axioms GppPrimePowersTerm.vonMangoldt_prime_pow_eq
#print axioms GppPrimePowersTerm.log_prime_pow_eq
#print axioms GppPrimePowersTerm.primeSide_prime_pow_term
#print axioms GppPrimePowersTerm.primeSide_prime_pow_term_packet
