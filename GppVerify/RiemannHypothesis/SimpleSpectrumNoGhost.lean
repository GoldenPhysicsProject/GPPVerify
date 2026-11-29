/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; Lemma B from the GPT/D2 filing, audited by
Turbo and Touchstone)
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic.LinearCombination

/-!
# No-ghost Lemma B: a nilpotent operator commuting with a simple-spectrum `H` is zero

**General form.** Let `V` be a complex vector space with a basis `b` of eigenvectors of `H`,
`H (b i) = d i • b i`, with pairwise distinct eigenvalues `d` (a diagonalisable `H` with simple
spectrum). If `Q` commutes with `H` and is nilpotent, then `Q = 0`
(`nilpotent_commuting_simple`).

**The reflected pair** (the statement as filed). For `H = diag(γ − iδ, γ + iδ)` over `ℂ` with
`δ ≠ 0` (eigenvalues `λ₁ − λ₂ = −2iδ`, distinct), a complex `2 × 2` matrix `Q` with `Q² = 0` and
`QH = HQ` is `0` (`reflected_pair_nilpotent_zero`).

**Consequence.** `Q = 0` gives `ker Q = V` and `im Q = 0`, so `ker Q / im Q = V`
(`quotient_is_everything`): a nilpotent charge commuting with `H` on this simple spectrum leaves the
whole space in its cohomology. Read in the Krein-space setting of the no-ghost programme, the
indefinite direction of the pair is therefore not removed by such a `Q`; removing it would need
independently supplied auxiliary modes. That last sentence is the interpretation attached to the
formal statements; the formal content is `Q = 0` and `ker Q / im Q = V`.

Pure finite-dimensional linear algebra over `ℂ`: no zero of `ζ`, no positivity input.
-/

open Module

noncomputable section

namespace GppNoGhost

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

omit [DecidableEq ι] in
/-- On an eigenbasis, `H` scales the `j`-th coordinate by `d j`. -/
theorem repr_apply_of_eigen (b : Basis ι ℂ V) (d : ι → ℂ) (H : V →ₗ[ℂ] V)
    (hH : ∀ i, H (b i) = d i • b i) (x : V) (j : ι) :
    b.repr (H x) j = d j * b.repr x j := by
  have h : H x = ∑ k, (d k * b.repr x k) • b k := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hH, smul_smul, mul_comm]
  rw [h, Basis.repr_sum_self]

/-- **Lemma B, general form.** A nilpotent operator commuting with a diagonalisable `H` of simple
spectrum is zero. -/
theorem nilpotent_commuting_simple (b : Basis ι ℂ V) (d : ι → ℂ) (hd : Function.Injective d)
    (H Q : V →ₗ[ℂ] V) (hH : ∀ i, H (b i) = d i • b i) (hcomm : H ∘ₗ Q = Q ∘ₗ H)
    (hnil : IsNilpotent Q) : Q = 0 := by
  -- `Q` preserves each eigenline: `Q (b i) = c i • b i`
  have hdiag : ∀ i j, j ≠ i → b.repr (Q (b i)) j = 0 := by
    intro i j hji
    have h1 : H (Q (b i)) = d i • Q (b i) := by
      have := congrArg (fun F => F (b i)) hcomm
      simp only [LinearMap.comp_apply, hH, map_smul] at this
      exact this
    have h2 := congrArg (fun v => b.repr v j) h1
    simp only [repr_apply_of_eigen b d H hH, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    have h3 : (d j - d i) * b.repr (Q (b i)) j = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (hd (sub_eq_zero.1 h)) hji
    · exact h
  have hQb : ∀ i, Q (b i) = b.repr (Q (b i)) i • b i := by
    intro i
    refine b.ext_elem fun j => ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [hdiag i j hji, hji]
  obtain ⟨c, hc⟩ : ∃ c : ι → ℂ, ∀ i, Q (b i) = c i • b i := ⟨fun i => b.repr (Q (b i)) i, hQb⟩
  obtain ⟨k, hk⟩ := hnil
  have hpow : ∀ (n : ℕ) (i : ι), (Q ^ n) (b i) = (c i) ^ n • b i := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hc i, smul_smul, ← pow_succ]
  refine b.ext fun i => ?_
  have h := hpow k i
  rw [hk, LinearMap.zero_apply] at h
  have hck : (c i) ^ k = 0 := by
    by_contra hne
    rcases smul_eq_zero.1 h.symm with h' | h'
    · exact hne h'
    · exact b.ne_zero i h'
  have hc0 : c i = 0 := pow_eq_zero_iff'.1 hck |>.1
  rw [LinearMap.zero_apply, hc i, hc0, zero_smul]

/-- **The quotient is everything.** Under the hypotheses of `nilpotent_commuting_simple`,
`ker Q = ⊤` and `im Q = ⊥`, so `ker Q / im Q = V`. -/
theorem quotient_is_everything (b : Basis ι ℂ V) (d : ι → ℂ) (hd : Function.Injective d)
    (H Q : V →ₗ[ℂ] V) (hH : ∀ i, H (b i) = d i • b i) (hcomm : H ∘ₗ Q = Q ∘ₗ H)
    (hnil : IsNilpotent Q) : LinearMap.ker Q = ⊤ ∧ LinearMap.range Q = ⊥ := by
  have h := nilpotent_commuting_simple b d hd H Q hH hcomm hnil
  subst h
  exact ⟨LinearMap.ker_zero, LinearMap.range_zero⟩

/-- **The reflected pair, as filed.** `H = diag(γ − iδ, γ + iδ)` with `δ ≠ 0`; a complex `2 × 2`
matrix `Q` with `Q² = 0` and `QH = HQ` is zero. -/
theorem reflected_pair_nilpotent_zero (γ δ : ℝ) (hδ : δ ≠ 0) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (hQ2 : Q * Q = 0)
    (hcomm : Q * Matrix.diagonal ![(γ : ℂ) - δ * Complex.I, (γ : ℂ) + δ * Complex.I] =
      Matrix.diagonal ![(γ : ℂ) - δ * Complex.I, (γ : ℂ) + δ * Complex.I] * Q) :
    Q = 0 := by
  have hne : ((γ : ℂ) - δ * Complex.I) - ((γ : ℂ) + δ * Complex.I) ≠ 0 := by
    intro h
    have h2 : (-2 * (δ : ℂ)) * Complex.I = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have : (δ : ℂ) = 0 := by linear_combination (-1 / 2 : ℂ) * h3
      exact hδ (by exact_mod_cast this)
    · exact Complex.I_ne_zero h3
  have e01 := congrFun (congrFun hcomm 0) 1
  have e10 := congrFun (congrFun hcomm 1) 0
  simp [Matrix.mul_apply, Matrix.diagonal_apply] at e01 e10
  have q01 : Q 0 1 = 0 := by
    have : (Q 0 1) * (((γ : ℂ) - δ * Complex.I) - ((γ : ℂ) + δ * Complex.I)) = 0 := by
      linear_combination -e01
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hne
  have q10 : Q 1 0 = 0 := by
    have : (Q 1 0) * (((γ : ℂ) - δ * Complex.I) - ((γ : ℂ) + δ * Complex.I)) = 0 := by
      linear_combination e10
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hne
  have s00 := congrFun (congrFun hQ2 0) 0
  have s11 := congrFun (congrFun hQ2 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, q01, q10] at s00 s11
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q01, q10, s00, s11]

end GppNoGhost

#print axioms GppNoGhost.nilpotent_commuting_simple
#print axioms GppNoGhost.quotient_is_everything
#print axioms GppNoGhost.reflected_pair_nilpotent_zero
