/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# The rough-centre identity for twin primes

Twin joint (Daniel, 2026-12-25). For a centre `m`, write
`a = λ(m-1)`, `b = λ(m+1)` for the Liouville signs. Both neighbours
prime gives `a = b = -1`, and the indicator of that event is exactly
`(1-a)(1-b)/4`. Summing over a finite set `M` of rough centres:

`4 π₂ = |M| - S₋ - S₊ + S_prod`,

where `S₋ = ∑ λ(m-1)`, `S₊ = ∑ λ(m+1)`,
`S_prod = ∑ λ(m-1)λ(m+1) = ∑ λ(m²-1)`, and `π₂` counts centres in `M`
with both signs `-1`. The identity is exact algebra; the mathematics is
in the biases. Numerics recomputed with Liouville signs including multiplicity
(centres `m ≤ 10⁶`, `6 ∣ m`, neighbours `y`-rough): `y = 30` gives
`|M| = 33185`, `S₋ = -2525`, `S₊ = -2603`, `S_prod = 167`, both-sign
count `9620` against `8164` true twin centres in `M`, excess `1456`
from composite neighbours with odd `Ω`. At `y = 100` a rough composite
below `10⁶` has even `Ω`, so `λ = -1` iff prime there: `|M| = 19296`,
`S₋ = -5690`, `S₊ = -5726`, `S_prod = 1932`, both-sign count `8161`,
exactly the twin count, zero excess. '' A proof of infinitely many twins through this identity needs a
parity-breaking estimate on `S_prod`; local sieve data alone cannot
supply one (Selberg parity barrier).
-/

open Finset

noncomputable section

namespace GppTwinRoughCentre

/-- Indicator algebra: for signs `a b ∈ {±1}`, `(1-a)(1-b) = 4` iff
`a = b = -1`, else `0`. -/
theorem indicator_eq (a b : ℤ) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) :
    (1 - a) * (1 - b) = if a = -1 ∧ b = -1 then 4 else 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- **The rough-centre identity.** For a finite centre set `M` and sign
functions `a b : ℕ → ℤ` taking values in `{±1}` on `M`,

`4 · #{m ∈ M | a m = -1 ∧ b m = -1} = |M| - ∑ a - ∑ b + ∑ a·b`. -/
theorem rough_centre_identity (M : Finset ℕ) (a b : ℕ → ℤ)
    (ha : ∀ m ∈ M, a m = 1 ∨ a m = -1)
    (hb : ∀ m ∈ M, b m = 1 ∨ b m = -1) :
    4 * (M.filter (fun m => a m = -1 ∧ b m = -1)).card =
      M.card - ∑ m ∈ M, a m - ∑ m ∈ M, b m + ∑ m ∈ M, a m * b m := by
  have hsum : ∑ m ∈ M, (1 - a m) * (1 - b m) =
      4 * (M.filter (fun m => a m = -1 ∧ b m = -1)).card := by
    rw [Finset.sum_congr rfl (g := fun m =>
      if a m = -1 ∧ b m = -1 then (4 : ℤ) else 0)
      (fun m hm => indicator_eq (a m) (b m) (ha m hm) (hb m hm))]
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hexp : ∑ m ∈ M, (1 - a m) * (1 - b m) =
      M.card - ∑ m ∈ M, a m - ∑ m ∈ M, b m + ∑ m ∈ M, a m * b m := by
    rw [Finset.sum_congr rfl (g := fun m => 1 - a m - b m + a m * b m)
      (fun m _ => by ring)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    simp [Finset.sum_const]
  rw [← hsum, hexp]

/-- **Parity barrier, exact form:** the identity determines the twin
count from the three biases, so any argument using only `|M|` and
local densities must estimate `S_prod = ∑ λ(m²-1)`; replacing the signs
by a parity model with `S₋ = S₊ = S_prod = 0` predicts `|M|/4`, which
the numerics at `y = 30` refute (`8296` predicted by `|M|/4` rounded
down, `9620` actual both-sign count): the biases are the whole content. -/
theorem parity_model_prediction (M : Finset ℕ) (a b : ℕ → ℤ)
    (ha : ∀ m ∈ M, a m = 1 ∨ a m = -1)
    (hb : ∀ m ∈ M, b m = 1 ∨ b m = -1)
    (hSm : ∑ m ∈ M, a m = 0) (hSp : ∑ m ∈ M, b m = 0)
    (hSprod : ∑ m ∈ M, a m * b m = 0) :
    (4 * (M.filter (fun m => a m = -1 ∧ b m = -1)).card : ℤ) =
      M.card := by
  rw [rough_centre_identity M a b ha hb, hSm, hSp, hSprod]
  simp

end GppTwinRoughCentre

end

#print axioms GppTwinRoughCentre.indicator_eq
#print axioms GppTwinRoughCentre.rough_centre_identity
#print axioms GppTwinRoughCentre.parity_model_prediction
