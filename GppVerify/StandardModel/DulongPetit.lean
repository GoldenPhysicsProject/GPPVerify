/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Dulong-Petit heat capacity, finite exact form

Dynamics joint (Daniel, 2026-12-28). Capacity form stated;
per-atom value, doubling and dimension ratio exact. Statistical
prose only.
-/

noncomputable section

namespace GppDulongPetit

def capacity (N kB : ℝ) : ℝ := 3 * N * kB

theorem per_atom (kB : ℝ) : capacity 1 kB = 3 * kB := by
  unfold capacity
  ring

theorem doubling (N kB : ℝ) :
    capacity (2 * N) kB = 2 * capacity N kB := by
  unfold capacity
  ring

theorem ratio_1d {kB : ℝ} (hk : kB ≠ 0) :
    capacity 1 kB / kB = 3 := by
  unfold capacity
  field_simp
  ring

end GppDulongPetit

end

#print axioms GppDulongPetit.per_atom
#print axioms GppDulongPetit.doubling
#print axioms GppDulongPetit.ratio_1d
