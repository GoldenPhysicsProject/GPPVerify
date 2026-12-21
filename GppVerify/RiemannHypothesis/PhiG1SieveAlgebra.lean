/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1Summary
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Theta-kernel Euler sieve, layer 1: the Möbius sieve on `ℓ²(ℕ₊)`

For `d ≥ 1` the spread `C_d` is an isometry onto `ℓ²(dℕ₊)` and `P_d := C_d D_d` is the
coordinate restriction to the multiples of `d`: `(P_d a)(n) = a n` if `d ∣ n`, else `0`.
With `P_N = primorial N` (the product of the primes `≤ N`) the Möbius combination
`Q_N := ∑_{d ∣ P_N} μ(d) P_d` is the coordinate restriction to the integers coprime to `P_N`:
`(Q_N a)(n) = a n` if `gcd(n, P_N) = 1`, else `0`.
-/

noncomputable section

namespace GppPhiG1SieveAlgebra

open GppPhiG1Operator GppPhiG1Intertwine ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- `∑_{d ∣ m} μ(d) = [m = 1]`. -/
theorem sum_moebius_divisors (m : ℕ) :
    ∑ d ∈ m.divisors, (μ d : ℤ) = if m = 1 then 1 else 0 := by
  have h := coe_mul_zeta_apply (f := (μ : ArithmeticFunction ℤ)) (x := m)
  rw [← h, moebius_mul_coe_zeta]
  simp [one_apply]

/-- The projection onto the multiples of `d`. -/
def Pd (d : ℕ+) : L2seq →L[ℂ] L2seq := (C d).comp (D d)

theorem Pd_apply (d : ℕ+) (a : L2seq) (n : ℕ+) :
    Pd d a n = if (d : ℕ) ∣ (n : ℕ) then a n else 0 := by
  by_cases h : d ∣ n
  · obtain ⟨k, rfl⟩ := h
    have h1 : (d : ℕ) ∣ ((d * k : ℕ+) : ℕ) := ⟨(k : ℕ), by simp⟩
    simp only [h1, ↓reduceIte]
    show C d (D d a) (d * k) = a (d * k)
    rw [C_apply_mul]
    rfl
  · have h1 : ¬ (d : ℕ) ∣ (n : ℕ) := fun h' => h (PNat.dvd_iff.mpr h')
    simp only [h1, ↓reduceIte]
    exact C_apply_of_not_dvd d n h _

/-- `P_d` for a natural number `d` (zero for `d = 0`). -/
def PdN (d : ℕ) : L2seq →L[ℂ] L2seq := if h : 0 < d then Pd ⟨d, h⟩ else 0

theorem PdN_apply (d : ℕ) (hd : 0 < d) (a : L2seq) (n : ℕ+) :
    PdN d a n = if d ∣ (n : ℕ) then a n else 0 := by
  simp only [PdN, hd, ↓reduceDIte]
  exact Pd_apply ⟨d, hd⟩ a n

/-- The Möbius sieve `Q_N = ∑_{d ∣ P_N} μ(d) P_d`. -/
def Qsieve (N : ℕ) : L2seq →L[ℂ] L2seq :=
  ∑ d ∈ (primorial N).divisors, ((μ d : ℤ) : ℂ) • PdN d

/-- **The sieve is the coprime restriction**: `(Q_N a)(n) = a n` when `gcd(P_N, n) = 1`, else `0`. -/
theorem Qsieve_apply (N : ℕ) (a : L2seq) (n : ℕ+) :
    Qsieve N a n = if Nat.Coprime (primorial N) (n : ℕ) then a n else 0 := by
  have hcoord : ∀ (s : Finset ℕ) (f : ℕ → L2seq →L[ℂ] L2seq) (c : ℕ → ℂ),
      (∑ d ∈ s, c d • f d) a n = ∑ d ∈ s, c d * f d a n := by
    intro s f c
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, _root_.add_apply, lp.coeFn_add,
        Pi.add_apply, ih]
      simp
  unfold Qsieve
  rw [hcoord]
  have hdiv : ∀ d ∈ (primorial N).divisors, ((μ d : ℤ) : ℂ) * PdN d a n =
      if d ∣ (n : ℕ) then ((μ d : ℤ) : ℂ) * a n else 0 := by
    intro d hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [PdN_apply d hd0]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hdiv, ← Finset.sum_filter]
  have hfilt : ((primorial N).divisors).filter (fun d => d ∣ (n : ℕ)) =
      (Nat.gcd (primorial N) (n : ℕ)).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_right n.ne_zero⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨⟨h1, primorial_ne_zero N⟩, h2⟩
  rw [hfilt, ← Finset.sum_mul]
  have hs := sum_moebius_divisors (Nat.gcd (primorial N) (n : ℕ))
  have hs' : ∑ d ∈ (Nat.gcd (primorial N) (n : ℕ)).divisors, ((μ d : ℤ) : ℂ) =
      if Nat.gcd (primorial N) (n : ℕ) = 1 then 1 else 0 := by
    have := congrArg (fun z : ℤ => (z : ℂ)) hs
    simpa [Int.cast_sum] using this
  rw [hs']
  unfold Nat.Coprime
  split_ifs <;> simp

end GppPhiG1SieveAlgebra
