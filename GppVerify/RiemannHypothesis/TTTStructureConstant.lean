/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SugawaraFinite
import Mathlib.Tactic

/-!
# `⟨TTT⟩` structure constant, finite layer

B3 of the Why String Theory Works v5 queue. For a stress tensor of
central charge `c` in standard normalization,
`⟨T(z) T(0)⟩ = (c/2) / z⁴` and
`⟨T(z₁) T(z₂) T(z₃)⟩ = c / (z₁₂² z₂₃² z₃₁²)`,
so the three-point structure constant is exactly twice the
two-point coefficient. For the Sugawara stress tensor
`c = k · dim 𝔤 / (k + h∨)` (`SugawaraFinite`), giving the exact
finite-layer value of the `⟨TTT⟩` coefficient.

The Wick side is recorded at the same finite layer: the
`f`-contraction (Casimir form) and the totally symmetric `d`-symbol
as named data with their symmetry properties. The KLT / double-copy
reading of this coefficient and the celestial stress tensor as the
shadow of the `Δ = 0` soft graviton are named conjectures in the
paper queue; no statement here asserts them.
-/

noncomputable section

namespace GppTTTStructureConstant

open GppSugawaraFinite

variable {d : ℕ}

/-- Two-point coefficient of `T`: `c / 2`. -/
def ttCoeff (c : ℂ) : ℂ := c / 2

/-- Three-point structure constant of `T`: `c`. -/
def tttCoeff (c : ℂ) : ℂ := c

/-- **Exact ratio**: the `⟨TTT⟩` structure constant is twice the
`⟨TT⟩` coefficient, at every central charge. -/
theorem tttCoeff_eq_two_mul_ttCoeff (c : ℂ) :
    tttCoeff c = 2 * ttCoeff c := by
  unfold tttCoeff ttCoeff
  ring

/-- Sugawara `⟨TTT⟩` coefficient: `k · dim 𝔤 / (k + h∨)`. -/
theorem tttCoeff_sugawara (k hdual : ℂ) (d : ℕ) :
    tttCoeff (sugawaraCentral k hdual d) =
      k * (d : ℂ) / (k + hdual) := rfl

/-- Sugawara `⟨TT⟩` coefficient: half the central charge. -/
theorem ttCoeff_sugawara (k hdual : ℂ) (d : ℕ) :
    ttCoeff (sugawaraCentral k hdual d) =
      (k * (d : ℂ) / (k + hdual)) / 2 := rfl

/-- Abelian case: `⟨TTT⟩` coefficient equals `dim 𝔤` for `k ≠ 0`,
`h∨ = 0` — each free current contributes one unit. -/
theorem tttCoeff_sugawara_abelian {k : ℂ} (hk : k ≠ 0) (d : ℕ) :
    tttCoeff (sugawaraCentral k 0 d) = (d : ℂ) := by
  rw [tttCoeff, sugawaraCentral_hdual_zero hk]

/-- `f`-contraction (Casimir form) from structure constants:
`Σ_{c,e} f a c e · f b c e`. -/
def casimirContraction (f : StructureConstants d) (a b : Fin d) : ℂ :=
  ∑ c, ∑ e, f a c e * f b c e

/-- The Casimir contraction is symmetric in its free indices. -/
theorem casimirContraction_symm (f : StructureConstants d)
    (a b : Fin d) :
    casimirContraction f a b = casimirContraction f b a := by
  unfold casimirContraction
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Totally symmetric `d`-symbol data: `d a b c` invariant under
the generating transpositions. Named data at the finite layer; the
Wick computation producing it from a representation is separate. -/
structure DSymbol (d : ℕ) where
  /-- The symmetric three-index tensor. -/
  symm3 : Fin d → Fin d → Fin d → ℂ
  /-- Symmetry in the first two indices. -/
  swap₁₂ : ∀ a b c, symm3 a b c = symm3 b a c
  /-- Symmetry in the last two indices. -/
  swap₂₃ : ∀ a b c, symm3 a b c = symm3 a c b

/-- Full cyclic symmetry of the `d`-symbol from the generating
transpositions. -/
theorem DSymbol.cyclic (D : DSymbol d) (a b c : Fin d) :
    D.symm3 a b c = D.symm3 b c a := by
  rw [D.swap₁₂ a b c, D.swap₂₃ b a c, D.swap₁₂ a c b]

/-- Wick three-current contraction at the finite layer:
`Σ_{a,b,c} d a b c · J a · J b · J c` for current values `J`. -/
def wickThreeCurrent (D : DSymbol d) (J : Fin d → ℂ) : ℂ :=
  ∑ a, ∑ b, ∑ c, D.symm3 a b c * J a * J b * J c

/-- The Wick three-current contraction vanishes for zero currents. -/
theorem wickThreeCurrent_zero (D : DSymbol d) :
    wickThreeCurrent D (fun _ => 0) = 0 := by
  simp [wickThreeCurrent]

end GppTTTStructureConstant

end

#print axioms GppTTTStructureConstant.tttCoeff_eq_two_mul_ttCoeff
#print axioms GppTTTStructureConstant.casimirContraction_symm
#print axioms GppTTTStructureConstant.DSymbol.cyclic
