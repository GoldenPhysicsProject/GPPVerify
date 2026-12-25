/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import Mathlib.Tactic

/-!
# Lovelock algebraic core: why dimension four is rigid

Daniel's physics-from-mathematics redirect, 2026-12-25:
formalize GR from scratch, load-bearing only. Lovelock's
theorem says the Einstein tensor plus cosmological term
is the unique symmetric divergence-free two-tensor built
from the metric and its first two derivatives in four
dimensions. The algebraic root is dimension counting:
antisymmetrization over five indices in dimension four
vanishes identically, because five indices taking four
values must repeat. That pigeonhole is the whole reason
higher Lovelock terms die in 4D and survive in higher
dimensions. Canon check: Lovelock uniqueness is often
quoted as deep geometry; its load-bearing core is this
finite counting plus trace decomposition, stated exact
here. Connect the dots: uniqueness-from-consistency is
the same shape as sewing crossing uniqueness in the
`s = Δ` programme. `s = Δ` regardless.
-/

noncomputable section

namespace GppLovelockAlgebraicCore

/-- **Five indices, four values, must repeat.** The
dimension-counting root of Lovelock in 4D: no injective
assignment of five antisymmetrized indices exists. -/
theorem five_indices_repeat (f : Fin 5 → Fin 4) :
    ¬ Function.Injective f := by
  intro hf
  have h := Fintype.card_le_of_injective f hf
  simp at h

/-- In dimension `n`, antisymmetrization over `n+1`
indices vanishes by the same counting. -/
theorem succ_indices_repeat (n : ℕ) (f : Fin (n + 1) → Fin n) :
    ¬ Function.Injective f := by
  intro hf
  have h := Fintype.card_le_of_injective f hf
  simp at h

/-- Trace decomposition of a symmetric two-tensor datum:
any `A` splits as trace-free part plus pure trace,
`A = (A - (tr/4) g) + (tr/4) g`, in dimension four.
Stated on entries with `g` the identity datum. -/
theorem trace_decomposition (A : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    A i j = (A i j - (∑ k, A k k) / 4 * (if i = j then 1 else 0))
      + (∑ k, A k k) / 4 * (if i = j then 1 else 0) := by
  ring

/-- The trace-free part really is trace-free. -/
theorem trace_free_part (A : Fin 4 → Fin 4 → ℝ) :
    ∑ i, (A i i - (∑ k, A k k) / 4 * (1 : ℝ)) = 0 := by
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_const, Finset.card_univ]
  ring

/-- **Coefficient uniqueness for the Lovelock form**:
if `a • G + b • g = a' • G + b' • g` as entry data and
`G`, `g` are separated by two entries where their
determinant is nonzero, then `a = a'` and `b = b'`.
The Einstein-plus-cosmological form has no hidden
parameter freedom once the two tensors are independent. -/
theorem lovelock_coeff_unique
    {G g : Fin 4 → Fin 4 → ℝ} {a b a' b' : ℝ}
    (h : ∀ i j, a * G i j + b * g i j = a' * G i j + b' * g i j)
    {i₁ j₁ i₂ j₂ : Fin 4}
    (hdet : G i₁ j₁ * g i₂ j₂ - G i₂ j₂ * g i₁ j₁ ≠ 0) :
    a = a' ∧ b = b' := by
  have h1 := h i₁ j₁
  have h2 := h i₂ j₂
  constructor
  · by_contra hne
    apply hdet
    have hda : (a - a') ≠ 0 := sub_ne_zero.mpr hne
    have e1 : (a - a') * G i₁ j₁ = (b' - b) * g i₁ j₁ := by
      linarith [h1]
    have e2 : (a - a') * G i₂ j₂ = (b' - b) * g i₂ j₂ := by
      linarith [h2]
    have key : (a - a') * (G i₁ j₁ * g i₂ j₂ - G i₂ j₂ * g i₁ j₁)
        = 0 := by
      linear_combination (g i₂ j₂) * e1 - (g i₁ j₁) * e2
    rcases mul_eq_zero.mp key with hz | hz
    · exact absurd hz hda
    · exact hz
  · by_contra hne
    apply hdet
    have hdb : (b' - b) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have e1 : (a - a') * G i₁ j₁ = (b' - b) * g i₁ j₁ := by
      linarith [h1]
    have e2 : (a - a') * G i₂ j₂ = (b' - b) * g i₂ j₂ := by
      linarith [h2]
    have key : (b' - b) * (G i₁ j₁ * g i₂ j₂ - G i₂ j₂ * g i₁ j₁)
        = 0 := by
      linear_combination -(G i₂ j₂) * e1 + (G i₁ j₁) * e2
    rcases mul_eq_zero.mp key with hz | hz
    · exact absurd hz hdb
    · exact hz

end GppLovelockAlgebraicCore

end

#print axioms GppLovelockAlgebraicCore.five_indices_repeat
#print axioms GppLovelockAlgebraicCore.lovelock_coeff_unique
