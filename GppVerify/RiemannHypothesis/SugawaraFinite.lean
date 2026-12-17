/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.VirasoroJacobi
import Mathlib.Tactic

/-!
# Sugawara construction, finite-algebra layer

B2 of the Why String Theory Works v5 queue. For a finite-dimensional
Lie algebra `𝔤` with basis indexed by `Fin d`, structure constants
`f`, invariant form `κ`, level `k`, and dual Coxeter number `h∨`,
the Sugawara stress tensor is
`T(z) = (1 / (2 (k + h∨))) Σ_{a,b} κ^{ab} :J_a J_b:(z)`
with central charge `c = k · dim 𝔤 / (k + h∨)`.

This module is the exact finite layer: the current-algebra generator
bracket with `f` antisymmetry and Jacobi as named hypotheses, the
Sugawara coefficient and central charge as explicit rational
functions with their exact identities, and the finite-window partial
sum for a Sugawara mode. The infinite normal-ordered sum over modes
needs a completion (restricted dual / graded completion of the
current algebra); that completion is the named open datum, and no
statement here uses it.
-/

noncomputable section

namespace GppSugawaraFinite

variable {d : ℕ}

/-- Structure constants of a finite-dimensional Lie algebra in a
chosen basis: `[e_a, e_b] = Σ_c f a b c • e_c`. -/
abbrev StructureConstants (d : ℕ) := Fin d → Fin d → Fin d → ℂ

/-- Antisymmetry hypothesis on structure constants. -/
def Antisymm (f : StructureConstants d) : Prop :=
  ∀ a b c, f a b c = -f b a c

/-- Jacobi hypothesis on structure constants:
`Σ_e (f a b e * f e c g + f b c e * f e a g + f c a e * f e b g) = 0`. -/
def Jacobi (f : StructureConstants d) : Prop :=
  ∀ a b c g, ∑ e, (f a b e * f e c g + f b c e * f e a g +
    f c a e * f e b g) = 0

/-- Current-algebra generator bracket coefficient: the `J^g_{m+n}`
coefficient of `[J^a_m, J^b_n]` is `f a b g`, and the central
coefficient is `k · m · δ^{ab} · δ_{m+n,0}`. -/
def currentCentral (k : ℂ) (a b : Fin d) (m n : ℤ) : ℂ :=
  if a = b ∧ m + n = 0 then k * (m : ℂ) else 0

/-- Central term vanishes off the diagonal mode pair. -/
theorem currentCentral_of_ne {k : ℂ} {a b : Fin d} {m n : ℤ}
    (h : ¬(a = b ∧ m + n = 0)) : currentCentral k a b m n = 0 := by
  simp [currentCentral, h]

/-- Central term on the diagonal: `[J^a_m, J^a_{-m}]` central part
is `k m`. -/
theorem currentCentral_diag (k : ℂ) (a : Fin d) (m : ℤ) :
    currentCentral k a a m (-m) = k * (m : ℂ) := by
  simp [currentCentral]

/-- Central term is antisymmetric under exchange, using
`m + n = 0 → n = -m`: the level term is a 2-cocycle sign. -/
theorem currentCentral_antisymm (k : ℂ) (a b : Fin d) (m n : ℤ) :
    currentCentral k a b m n = -currentCentral k b a n m := by
  unfold currentCentral
  by_cases h : a = b ∧ m + n = 0
  · have h2 : b = a ∧ n + m = 0 := ⟨h.1.symm, by omega⟩
    rw [if_pos h, if_pos h2]
    have : (n : ℂ) = -(m : ℂ) := by
      have : n = -m := by omega
      rw [this]; push_cast; ring
    rw [this]; ring
  · have h2 : ¬(b = a ∧ n + m = 0) := by
      intro hh; apply h; exact ⟨hh.1.symm, by omega⟩
    rw [if_neg h, if_neg h2]; simp

/-- Sugawara coefficient `1 / (2 (k + h∨))`. -/
def sugawaraCoeff (k hdual : ℂ) : ℂ := 1 / (2 * (k + hdual))

/-- Sugawara central charge `c = k · dim 𝔤 / (k + h∨)`. -/
def sugawaraCentral (k hdual : ℂ) (d : ℕ) : ℂ :=
  k * (d : ℂ) / (k + hdual)

/-- Critical level `k = -h∨` is exactly where the Sugawara
coefficient denominator vanishes. -/
theorem sugawaraCoeff_denom_ne_zero {k hdual : ℂ}
    (h : k + hdual ≠ 0) : 2 * (k + hdual) ≠ 0 :=
  mul_ne_zero two_ne_zero h

/-- Central charge decomposition: `c = dim 𝔤 - h∨ · dim 𝔤 / (k + h∨)`
away from critical level. The deficit from `dim 𝔤` is the exact
finite-layer shadow of the Sugawara shift. -/
theorem sugawaraCentral_eq_dim_sub {k hdual : ℂ} (d : ℕ)
    (h : k + hdual ≠ 0) :
    sugawaraCentral k hdual d =
      (d : ℂ) - hdual * (d : ℂ) / (k + hdual) := by
  unfold sugawaraCentral
  field_simp
  ring

/-- Abelian / zero dual Coxeter case: `c = dim 𝔤` for `k ≠ 0`. -/
theorem sugawaraCentral_hdual_zero {k : ℂ} (hk : k ≠ 0) (d : ℕ) :
    sugawaraCentral k 0 d = (d : ℂ) := by
  unfold sugawaraCentral
  simp [hk]

/-- Level zero: `c = 0` away from critical level. -/
theorem sugawaraCentral_level_zero {hdual : ℂ} (h : hdual ≠ 0)
    (d : ℕ) : sugawaraCentral 0 hdual d = 0 := by
  unfold sugawaraCentral
  simp

/-- Coefficient times denominator is `1/2`: the normalization that
makes `T` a stress tensor rather than a rescaled one. -/
theorem sugawaraCoeff_mul {k hdual : ℂ} (h : k + hdual ≠ 0) :
    sugawaraCoeff k hdual * (k + hdual) = 1 / 2 := by
  unfold sugawaraCoeff
  field_simp

/-- Finite-window Sugawara mode partial sum: modes `m` in a finite
window `W`, basis pairs contracted with inverse form `κinv`. The
full Sugawara mode is the completion limit of these partial sums;
the completion is the open datum named in the module docstring. -/
def sugawaraModePartial (κinv : Fin d → Fin d → ℂ)
    (J : Fin d → ℤ → ℂ) (W : Finset ℤ) (n : ℤ) : ℂ :=
  ∑ a, ∑ b, κinv a b * ∑ m ∈ W, J a m * J b (n - m)

/-- Empty window partial sum vanishes. -/
theorem sugawaraModePartial_empty (κinv : Fin d → Fin d → ℂ)
    (J : Fin d → ℤ → ℂ) (n : ℤ) :
    sugawaraModePartial κinv J ∅ n = 0 := by
  simp [sugawaraModePartial]

/-- Partial sums are additive over disjoint windows: the finite
layer of the completion limit. -/
theorem sugawaraModePartial_union (κinv : Fin d → Fin d → ℂ)
    (J : Fin d → ℤ → ℂ) {W₁ W₂ : Finset ℤ}
    (hdisj : Disjoint W₁ W₂) (n : ℤ) :
    sugawaraModePartial κinv J (W₁ ∪ W₂) n =
      sugawaraModePartial κinv J W₁ n +
        sugawaraModePartial κinv J W₂ n := by
  unfold sugawaraModePartial
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_union hdisj, mul_add]

end GppSugawaraFinite

end

#print axioms GppSugawaraFinite.sugawaraCentral_eq_dim_sub
#print axioms GppSugawaraFinite.currentCentral_antisymm
#print axioms GppSugawaraFinite.sugawaraModePartial_union
