/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.FrontBDilation
import Mathlib.Tactic

/-!
# Finite Möbius cancellation matrix identity

On the finite index set `{1, ..., N}` the divisibility (zeta)
matrix `Z_{a,b} = [a ∣ b]` and the Möbius matrix
`M_{a,b} = [a ∣ b] · μ(b/a)` are exact two-sided inverses over
`ℚ`, for every cutoff `N`:

  `Z * M = 1`  (`zetaMatrix_mul_mobiusMatrix`),
  `M * Z = 1`  (`mobiusMatrix_mul_zetaMatrix`).

This is Möbius cancellation in finite matrix form: the
off-diagonal entries are the divisor sums `Σ_{a ∣ k ∣ b} μ(b/k)`
and `Σ_{a ∣ k ∣ b} μ(k/a)`, each collapsing to the Kronecker
delta by `GppSmith.sum_moebius_between` and
`GppSmith.sum_moebius_divisors`. No cutoff error appears: the
intermediate index `k` ranges over divisors of `b ≤ N`, so
truncation at `N` never cuts a nonzero term. Numeric falsifier
checked before formalization: exact identity at every
`N = 1, ..., 8` in rational arithmetic.
-/

open Finset Matrix
open scoped ArithmeticFunction.Moebius

namespace GppMobiusMatrix

/-- Finite index set `{1, ..., N}`. -/
abbrev Idx (N : ℕ) := ↥(Finset.Icc 1 N)

/-- Divisibility entry on natural indices. -/
def zetaEntry (a b : ℕ) : ℚ := if a ∣ b then 1 else 0

/-- Möbius entry on natural indices: `μ(b/a)` when `a ∣ b`. -/
def mobiusEntry (a b : ℕ) : ℚ :=
  if a ∣ b then ((μ (b / a) : ℤ) : ℚ) else 0

/-- Divisibility (zeta) matrix on `{1, ..., N}` over `ℚ`. -/
def zetaMatrix (N : ℕ) : Matrix (Idx N) (Idx N) ℚ :=
  fun a b => zetaEntry a.1 b.1

/-- Möbius matrix on `{1, ..., N}` over `ℚ`. -/
def mobiusMatrix (N : ℕ) : Matrix (Idx N) (Idx N) ℚ :=
  fun a b => mobiusEntry a.1 b.1

/-- The intermediate sum of the zeta–Möbius product is the divisor
sum `Σ_{a ∣ k ∣ b} μ(b/k)`. -/
theorem zeta_mul_mobius_apply (N : ℕ) (a b : Idx N) :
    (zetaMatrix N * mobiusMatrix N) a b = if b.1 = a.1 then 1 else 0 := by
  obtain ⟨ha1, haN⟩ := Finset.mem_Icc.1 a.2
  obtain ⟨hb1, hbN⟩ := Finset.mem_Icc.1 b.2
  rw [Matrix.mul_apply]
  simp only [zetaMatrix, mobiusMatrix]
  rw [Finset.sum_coe_sort (Finset.Icc 1 N)
    (fun k => zetaEntry a.1 k * mobiusEntry k b.1)]
  rw [← Finset.sum_subset (s₁ := b.1.divisors.filter (a.1 ∣ ·))
    (s₂ := Finset.Icc 1 N)]
  · trans ∑ k ∈ b.1.divisors.filter (a.1 ∣ ·), ((μ (b.1 / k) : ℤ) : ℚ)
    · refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hkd, hka⟩ := Finset.mem_filter.1 hk
      obtain ⟨hkb, -⟩ := Nat.mem_divisors.1 hkd
      simp [zetaEntry, mobiusEntry, hka, hkb]
    · exact GppSmith.sum_moebius_between ha1 hb1
  · intro k hk
    obtain ⟨hkd, -⟩ := Finset.mem_filter.1 hk
    obtain ⟨hkb, -⟩ := Nat.mem_divisors.1 hkd
    exact Finset.mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos hkb hb1,
      (Nat.le_of_dvd hb1 hkb).trans hbN⟩
  · intro k _ hk
    by_cases hka : a.1 ∣ k
    · by_cases hkb : k ∣ b.1
      · exact absurd (Finset.mem_filter.2
          ⟨Nat.mem_divisors.2 ⟨hkb, by omega⟩, hka⟩) hk
      · simp [zetaEntry, mobiusEntry, hkb]
    · simp [zetaEntry, hka]

/-- The intermediate sum of the Möbius–zeta product is the divisor
sum `Σ_{a ∣ k ∣ b} μ(k/a)`. -/
theorem mobius_mul_zeta_apply (N : ℕ) (a b : Idx N) :
    (mobiusMatrix N * zetaMatrix N) a b = if b.1 = a.1 then 1 else 0 := by
  obtain ⟨ha1, haN⟩ := Finset.mem_Icc.1 a.2
  obtain ⟨hb1, hbN⟩ := Finset.mem_Icc.1 b.2
  rw [Matrix.mul_apply]
  simp only [zetaMatrix, mobiusMatrix]
  rw [Finset.sum_coe_sort (Finset.Icc 1 N)
    (fun k => mobiusEntry a.1 k * zetaEntry k b.1)]
  by_cases hab : a.1 ∣ b.1
  · obtain ⟨e, he⟩ := hab
    rw [he] at hb1 hbN
    rw [he]
    have hepos : 0 < e := Nat.pos_of_mul_pos_left hb1
    have hapos : 0 < a.1 * e := hb1
    rw [← Finset.sum_subset (s₁ := (a.1 * e).divisors.filter (a.1 ∣ ·))
      (s₂ := Finset.Icc 1 N)]
    · trans ∑ k ∈ (a.1 * e).divisors.filter (a.1 ∣ ·),
            ((μ (k / a.1) : ℤ) : ℚ)
      · refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨hkd, hka⟩ := Finset.mem_filter.1 hk
        obtain ⟨hkb, -⟩ := Nat.mem_divisors.1 hkd
        simp [mobiusEntry, zetaEntry, hka, hkb]
      have hre : ∑ k ∈ (a.1 * e).divisors.filter (a.1 ∣ ·),
            ((μ (k / a.1) : ℤ) : ℚ)
          = ∑ d ∈ e.divisors, ((μ d : ℤ) : ℚ) := by
        refine Finset.sum_nbij' (fun k => k / a.1) (fun d => a.1 * d)
          ?_ ?_ ?_ ?_ ?_
        · intro k hk
          obtain ⟨hkd, hka⟩ := Finset.mem_filter.1 hk
          obtain ⟨hkb, -⟩ := Nat.mem_divisors.1 hkd
          obtain ⟨c, rfl⟩ := hka
          rw [Nat.mul_div_cancel_left _ ha1]
          exact Nat.mem_divisors.2
            ⟨(Nat.mul_dvd_mul_iff_left ha1).1 hkb, hepos.ne'⟩
        · intro d hd
          obtain ⟨hde, -⟩ := Nat.mem_divisors.1 hd
          exact Finset.mem_filter.2
            ⟨Nat.mem_divisors.2 ⟨Nat.mul_dvd_mul_left a.1 hde,
              by positivity⟩, dvd_mul_right a.1 d⟩
        · intro k hk
          obtain ⟨-, hka⟩ := Finset.mem_filter.1 hk
          exact Nat.mul_div_cancel' hka
        · intro d _
          exact Nat.mul_div_cancel_left _ ha1
        · intro k hk
          obtain ⟨-, hka⟩ := Finset.mem_filter.1 hk
          rw [Nat.mul_div_cancel' hka]
      rw [hre, GppSmith.sum_moebius_divisors e hepos]
      by_cases he1 : e = 1
      · subst he1
        simp
      · have hba : ¬ (a.1 * e = a.1) := by
          intro h
          apply he1
          have := Nat.mul_right_cancel ha1 (by simpa using h.symm)
          simpa using this
        simp [he1, hba]
    · intro k hk
      obtain ⟨hkd, -⟩ := Finset.mem_filter.1 hk
      obtain ⟨hkb, -⟩ := Nat.mem_divisors.1 hkd
      exact Finset.mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos hkb hb1,
        (Nat.le_of_dvd hb1 hkb).trans hbN⟩
    · intro k _ hk
      by_cases hka : a.1 ∣ k
      · by_cases hkb : k ∣ a.1 * e
        · exact absurd (Finset.mem_filter.2
            ⟨Nat.mem_divisors.2 ⟨hkb, by positivity⟩, hka⟩) hk
        · simp [mobiusEntry, zetaEntry, hkb]
      · simp [mobiusEntry, hka]
  · have hba : ¬ (b.1 = a.1) := fun h => hab (h ▸ dvd_refl a.1)
    rw [if_neg hba]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hka : a.1 ∣ k
    · have hkb : ¬ k ∣ b.1 := fun h => hab (dvd_trans hka h)
      simp [mobiusEntry, zetaEntry, hkb]
    · simp [mobiusEntry, hka]

/-- **Finite Möbius cancellation, zeta after Möbius:**
`Z * M = 1` on `{1, ..., N}` for every cutoff `N`. -/
theorem zetaMatrix_mul_mobiusMatrix (N : ℕ) :
    zetaMatrix N * mobiusMatrix N = 1 := by
  ext a b
  rw [zeta_mul_mobius_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · have hba : ¬ (b.1 = a.1) := fun hb => h (Subtype.ext hb.symm)
    simp [h, hba]

/-- **Finite Möbius cancellation, Möbius after zeta:**
`M * Z = 1` on `{1, ..., N}` for every cutoff `N`. -/
theorem mobiusMatrix_mul_zetaMatrix (N : ℕ) :
    mobiusMatrix N * zetaMatrix N = 1 := by
  ext a b
  rw [mobius_mul_zeta_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · have hba : ¬ (b.1 = a.1) := fun hb => h (Subtype.ext hb.symm)
    simp [h, hba]

end GppMobiusMatrix

#print axioms GppMobiusMatrix.zetaMatrix_mul_mobiusMatrix
#print axioms GppMobiusMatrix.mobiusMatrix_mul_zetaMatrix
