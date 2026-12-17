/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.WittVirasoroModes
import Mathlib.Tactic

/-!
# Virasoro bracket: bilinear extension, Jacobi, convention bridge

B1 completion for the Why String Theory Works v5 queue. The tree
convention is `[L_m, L_n] = (n - m) L_{m+n}` with central term
`δ_{m+n,0} · (c/12)(m³ - m) K` (`WittVirasoroModes.bracketGen`).
This module extends the generator bracket bilinearly to the whole
finite-mode space `(ℤ →₀ ℂ) × ℂ`, proves antisymmetry and the Jacobi
identity on generators from the coefficient identities already in
the tree (`witt_jacobi_coeff`, `central_cocycle_jacobi`), and gives
the explicit bridge to the standard convention
`[l_m, l_n] = (m - n) l_{m+n} + (c/12)(m³ - m) δ_{m,-n}` via
`l_m = -L_m`, under which the central charge is unchanged.

The carrier is finite linear combinations of modes plus the central
generator: the algebraic Virasoro algebra. Completions, Verma
modules, and any identification of `L₀` eigenvalues with zeta zeros
or celestial dimensions are separate constructions, stated where
they are built.
-/

open GppWittVirasoro GppWInfinityCentralSewing

noncomputable section

namespace GppVirasoroJacobi

/-- Finite-mode Virasoro carrier: mode coefficients and central
coefficient. -/
abbrev Vir := (ℤ →₀ ℂ) × ℂ

/-- Bilinear Virasoro bracket at central charge `c`, tree convention
`[L_m, L_n] = (n - m) L_{m+n} + δ_{m+n,0} central c m · K`. -/
def virBracket (c : ℝ) (x y : Vir) : Vir :=
  (x.1.sum fun m a => y.1.sum fun n b =>
      (a * b * ((n - m : ℤ) : ℂ)) • Finsupp.single (m + n) 1,
    x.1.sum fun m a => y.1.sum fun n b =>
      if m + n = 0 then a * b * (central c m : ℂ) else 0)

/-- The bilinear bracket restricts to the generator bracket. -/
theorem virBracket_gen_gen (c : ℝ) (m n : ℤ) :
    virBracket c (gen m) (gen n) = bracketGen c m n := by
  unfold virBracket gen bracketGen
  simp [Finsupp.sum_single_index]

/-- The central generator brackets to zero on the left. -/
theorem virBracket_centralGen_left (c : ℝ) (y : Vir) :
    virBracket c centralGen y = 0 := by
  unfold virBracket centralGen
  simp

/-- The central generator brackets to zero on the right. -/
theorem virBracket_centralGen_right (c : ℝ) (x : Vir) :
    virBracket c x centralGen = 0 := by
  unfold virBracket centralGen
  simp

/-- Bracket of single-mode pairs in closed form. -/
theorem virBracket_single_pair (c : ℝ) (a b : ℤ) (α β u v : ℂ) :
    virBracket c (Finsupp.single a α, u) (Finsupp.single b β, v) =
      ((α * β * ((b - a : ℤ) : ℂ)) • Finsupp.single (a + b) 1,
        if a + b = 0 then α * β * (central c a : ℂ) else 0) := by
  unfold virBracket
  simp [Finsupp.sum_single_index]

/-- Bracket of a generator pair against a third generator, in closed
form: Witt coefficient times `gen (m + n + p)` plus the cocycle
central term. -/
theorem virBracket_bracketGen_gen (c : ℝ) (m n p : ℤ) :
    virBracket c (bracketGen c m n) (gen p) =
      (((n - m : ℤ) : ℂ) * ((p - (m + n) : ℤ) : ℂ)) •
          gen (m + n + p) +
        (if m + n + p = 0 then
          ((n - m : ℤ) : ℂ) * (central c (m + n) : ℂ) else 0) •
          centralGen := by
  have hb : bracketGen c m n =
      (Finsupp.single (m + n) (((n - m : ℤ) : ℂ)),
        if m + n = 0 then (central c m : ℂ) else 0) := by
    simp [bracketGen, Finsupp.smul_single]
  rw [hb]
  show virBracket c _ (Finsupp.single p 1, 0) = _
  rw [virBracket_single_pair]
  apply Prod.ext <;> simp [gen, centralGen] <;> split_ifs <;> simp <;>
    ring

/-- **Jacobi identity on Virasoro generators**, every central charge
`c`: the cyclic sum of double brackets vanishes. The Witt part is
`witt_jacobi_coeff`; the central part is `central_cocycle_jacobi`. -/
theorem virBracket_jacobi_gen (c : ℝ) (m n p : ℤ) :
    virBracket c (virBracket c (gen m) (gen n)) (gen p) +
      virBracket c (virBracket c (gen n) (gen p)) (gen m) +
      virBracket c (virBracket c (gen p) (gen m)) (gen n) = 0 := by
  rw [virBracket_gen_gen, virBracket_gen_gen, virBracket_gen_gen,
    virBracket_bracketGen_gen, virBracket_bracketGen_gen,
    virBracket_bracketGen_gen]
  have hmode : m + n + p = n + p + m ∧ n + p + m = p + m + n := by
    constructor <;> omega
  rw [hmode.1, hmode.2]
  by_cases h : p + m + n = 0
  · have h1 : m + n + p = 0 := by omega
    have h2 : n + p + m = 0 := by omega
    simp only [h, ↓reduceIte]
    have hwitt := witt_jacobi_coeff m n p
    have hcentral := central_cocycle_jacobi c h1
    apply Prod.ext
    · ext k
      simp [gen, centralGen, Finsupp.single_apply] <;> split_ifs <;>
        push_cast <;> ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, gen, centralGen,
        smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
      linear_combination hcentral
  · have h1 : m + n + p ≠ 0 := by omega
    have h2 : n + p + m ≠ 0 := by omega
    simp only [h, ↓reduceIte]
    have hwitt := witt_jacobi_coeff m n p
    apply Prod.ext
    · ext k
      simp [gen, centralGen, Finsupp.single_apply] <;> split_ifs <;>
        push_cast <;> ring
    · simp [gen, centralGen]

/-- Antisymmetry on generators. -/
theorem virBracket_antisymm_gen (c : ℝ) (m n : ℤ) :
    virBracket c (gen m) (gen n) = -virBracket c (gen n) (gen m) := by
  rw [virBracket_gen_gen, virBracket_gen_gen, bracketGen_antisymm]

/-! ## Standard-convention bridge: `l_m = -L_m` -/

/-- Standard-convention generator `l_m = -L_m`. -/
def stdGen (m : ℤ) : Vir := -gen m

/-- **Convention bridge.** In the standard convention the bracket is
`[l_m, l_n] = (m - n) l_{m+n} + δ_{m+n,0} · (c/12)(m³ - m) K`:
the Witt coefficient flips sign with `l = -L` and the central charge
is unchanged. -/
theorem virBracket_stdGen (c : ℝ) (m n : ℤ) :
    virBracket c (stdGen m) (stdGen n) =
      ((m - n : ℤ) : ℂ) • stdGen (m + n) +
        (if m + n = 0 then (central c m : ℂ) else 0) • centralGen := by
  unfold stdGen
  have hneg : ∀ x y : Vir, virBracket c (-x) (-y) = virBracket c x y := by
    intro x y
    unfold virBracket
    simp [Finsupp.sum_neg_index]
  rw [hneg, virBracket_gen_gen]
  unfold bracketGen gen centralGen
  apply Prod.ext
  · ext k
    simp [Finsupp.single_apply] <;> (try split_ifs) <;> simp_all <;>
      push_cast <;> ring
  · split_ifs <;> simp

end GppVirasoroJacobi

end

#print axioms GppVirasoroJacobi.virBracket_gen_gen
#print axioms GppVirasoroJacobi.virBracket_jacobi_gen
#print axioms GppVirasoroJacobi.virBracket_stdGen
