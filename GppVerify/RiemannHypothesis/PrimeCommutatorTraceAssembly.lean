/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.MobiusCancellationMatrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Prime commutator trace assembly, finite exact layer

On the finite index set `{1, ..., N}` let `D` be the diagonal
logarithm operator, `D_{a,a} = log a`, and for a prime `p` let
`T_p` be the prime shift, `(T_p)_{a,b} = [a = p * b]`, truncated
at the cutoff `N`. The commutator is exact at every cutoff:

  `[D, T_p] = (log p) • T_p`  (`commutator_eq_log_smul_shift`),

because on the support `a = p * b` the diagonal difference is
`log a - log b = log p`. No cutoff error appears in the commutator
itself; truncation only cuts which pairs `(a, b)` exist.

The plain trace carries nothing: `trace [D, T_p] = 0`
(`trace_commutator_eq_zero`), as every finite commutator trace
must. The assembly is the weighted trace against the transpose
shift, which counts the surviving pairs:

  `trace (T_pᵀ * [D, T_p]) = (log p) * (N / p)`
  (`weighted_trace_eq`),

with `N / p` natural division, the number of `b` with `p * b ≤ N`.
Summed over a finite set of primes this is the finite assembly
`∑ p ∈ P, (log p) * (N / p)` (`assembly_eq_sum`).

Numeric falsifier checked before formalization: the surviving-pair
count equals `N / p` for `N = 1, ..., 12` and `p = 2, 3, 5`, and
the diagonal condition `a = p * a` has no solution with `a ≥ 1`,
`p ≥ 2`, so the plain trace vanishes identically. This is the
finite layer only: no limit, no trace-class statement, and no
identification with a zero sum is made here.
-/

open Finset Matrix GppMobiusMatrix

namespace GppPrimeCommutatorTrace

/-- Diagonal logarithm operator on `{1, ..., N}`. -/
noncomputable def logDiag (N : ℕ) : Matrix (Idx N) (Idx N) ℝ :=
  Matrix.diagonal (fun a => Real.log a.1)

/-- Prime shift on `{1, ..., N}`: `(T_p)_{a,b} = [a = p * b]`. -/
def primeShift (N p : ℕ) : Matrix (Idx N) (Idx N) ℝ :=
  fun a b => if a.1 = p * b.1 then 1 else 0

/-- Commutator entries: `log p` on the support `a = p * b`, else `0`. -/
theorem commutator_apply (N p : ℕ) (hp : p.Prime) (a b : Idx N) :
    (logDiag N * primeShift N p - primeShift N p * logDiag N) a b =
      if a.1 = p * b.1 then Real.log p else 0 := by
  obtain ⟨ha1, -⟩ := Finset.mem_Icc.1 a.2
  obtain ⟨hb1, -⟩ := Finset.mem_Icc.1 b.2
  simp only [Matrix.sub_apply, logDiag, primeShift, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases h : a.1 = p * b.1
  · rw [if_pos h, if_pos h]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    have hb0 : (b.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : b.1 ≠ 0)
    have hlog : Real.log a.1 = Real.log p + Real.log b.1 := by
      rw [h]
      push_cast
      rw [Real.log_mul hp0 hb0]
    rw [hlog]
    ring
  · rw [if_neg h, if_neg h]
    ring

/-- **The commutator is exact:** `[D, T_p] = (log p) • T_p` at every
cutoff. -/
theorem commutator_eq_log_smul_shift (N p : ℕ) (hp : p.Prime) :
    logDiag N * primeShift N p - primeShift N p * logDiag N =
      Real.log p • primeShift N p := by
  ext a b
  rw [commutator_apply N p hp a b]
  simp only [Matrix.smul_apply, primeShift, smul_eq_mul]
  by_cases h : a.1 = p * b.1
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

/-- **Plain trace vanishes:** the diagonal condition `a = p * a` has
no solution on the index set. -/
theorem trace_commutator_eq_zero (N p : ℕ) (hp : p.Prime) :
    Matrix.trace (logDiag N * primeShift N p -
      primeShift N p * logDiag N) = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun a _ => ?_
  show (logDiag N * primeShift N p - primeShift N p * logDiag N) a a = 0
  rw [commutator_apply N p hp a a]
  obtain ⟨ha1, -⟩ := Finset.mem_Icc.1 a.2
  have hne : a.1 ≠ p * a.1 := by
    intro h
    have h2 : 2 * a.1 ≤ p * a.1 :=
      Nat.mul_le_mul_right a.1 hp.two_le
    omega
  rw [if_neg hne]

/-- Surviving pairs count: `b ∈ {1, ..., N}` with `p * b ≤ N` are
exactly `b ∈ {1, ..., N / p}`. -/
theorem filter_prime_mul_le (N p : ℕ) (hp : 0 < p) :
    (Finset.Icc 1 N).filter (fun b => p * b ≤ N) = Finset.Icc 1 (N / p) := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hb1, -⟩, hpb⟩
    exact ⟨hb1, (Nat.le_div_iff_mul_le hp).2 (by rwa [mul_comm] at hpb)⟩
  · rintro ⟨hb1, hb⟩
    have hpb : b * p ≤ N := (Nat.le_div_iff_mul_le hp).1 hb
    refine ⟨⟨hb1, ?_⟩, by rwa [mul_comm] at hpb⟩
    calc b ≤ b * p := Nat.le_mul_of_pos_right b hp
      _ ≤ N := hpb

/-- **Weighted trace assembly for one prime:**
`trace (T_pᵀ * [D, T_p]) = (log p) * (N / p)`. -/
theorem weighted_trace_eq (N p : ℕ) (hp : p.Prime) :
    Matrix.trace ((primeShift N p)ᵀ *
      (logDiag N * primeShift N p - primeShift N p * logDiag N)) =
      Real.log p * (N / p : ℕ) := by
  rw [commutator_eq_log_smul_shift N p hp, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.trace]
  have hterm : ∀ a : Idx N,
      ((primeShift N p)ᵀ * primeShift N p) a a =
        if p * a.1 ≤ N then 1 else 0 := by
    intro a
    obtain ⟨ha1, haN⟩ := Finset.mem_Icc.1 a.2
    rw [Matrix.mul_apply]
    by_cases hpa : p * a.1 ≤ N
    · rw [if_pos hpa]
      have hmem : p * a.1 ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.2 ⟨Nat.mul_pos hp.pos ha1, hpa⟩
      rw [Finset.sum_eq_single ⟨p * a.1, hmem⟩]
      · simp [primeShift, Matrix.transpose_apply]
      · intro b _ hb
        simp only [primeShift, Matrix.transpose_apply]
        by_cases h1 : b.1 = p * a.1
        · exact absurd (Subtype.ext h1) hb
        · rw [if_neg h1, zero_mul]
      · intro hcon
        exact absurd (Finset.mem_univ _) hcon
    · rw [if_neg hpa]
      refine Finset.sum_eq_zero fun b _ => ?_
      obtain ⟨-, hbN⟩ := Finset.mem_Icc.1 b.2
      simp only [primeShift, Matrix.transpose_apply]
      by_cases h1 : b.1 = p * a.1
      · rw [h1] at hbN
        exact absurd hbN hpa
      · rw [if_neg h1, zero_mul]
  have hdiag : ∀ a : Idx N, ((primeShift N p)ᵀ * primeShift N p).diag a =
      if p * a.1 ≤ N then 1 else 0 := fun a => hterm a
  rw [Finset.sum_congr rfl (fun a _ => hdiag a)]
  rw [Finset.sum_coe_sort (Finset.Icc 1 N)
    (fun b => if p * b ≤ N then (1 : ℝ) else 0)]
  rw [← Finset.sum_filter]
  rw [filter_prime_mul_le N p hp.pos]
  simp [Nat.card_Icc]

/-- **Finite assembly over a set of primes:** the summed weighted
traces are `∑ p ∈ P, (log p) * (N / p)`. -/
theorem assembly_eq_sum (N : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, Matrix.trace ((primeShift N p)ᵀ *
      (logDiag N * primeShift N p - primeShift N p * logDiag N)) =
      ∑ p ∈ P, Real.log p * (N / p : ℕ) :=
  Finset.sum_congr rfl fun p hp => weighted_trace_eq N p (hP p hp)

end GppPrimeCommutatorTrace

#print axioms GppPrimeCommutatorTrace.commutator_eq_log_smul_shift
#print axioms GppPrimeCommutatorTrace.trace_commutator_eq_zero
#print axioms GppPrimeCommutatorTrace.weighted_trace_eq
#print axioms GppPrimeCommutatorTrace.assembly_eq_sum
