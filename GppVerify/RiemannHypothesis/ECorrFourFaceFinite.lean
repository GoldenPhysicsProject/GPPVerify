/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ZeroDensityFinite
import Mathlib.Tactic

/-!
# e_corr four-face form, finite layer

`s = Δ` regardless; mechanism layer. Four-face e_corr:
diagonal pole plus archimedean minus prime, polarisation
determines off-diagonal. Finite form: form value splits
exactly into diagonal, archimedean, and prime faces; shadow
symmetry exchanges faces pairwise; equator is fixed locus
where faces agree. Deriving diagonal positivity from sewing
is the open joint, named here as exact structure.
-/

noncomputable section

namespace GppECorrFourFaceFinite

/-- Four-face datum at a test pair. -/
structure FourFace where
  diagonal : ℝ
  archimedean : ℝ
  prime : ℝ

/-- e_corr value: diagonal plus archimedean minus prime. -/
def eCorrValue (F : FourFace) : ℝ :=
  F.diagonal + F.archimedean - F.prime

/-- Shadow exchange: archimedean and prime faces swap with
sign, diagonal fixed — boundary CPT on faces. -/
def shadowFace (F : FourFace) : FourFace where
  diagonal := F.diagonal
  archimedean := F.prime
  prime := F.archimedean

theorem shadowFace_shadowFace (F : FourFace) :
    shadowFace (shadowFace F) = F := by
  cases F
  rfl

/-- Equator condition: archimedean and prime faces agree,
shadow fixes the datum. -/
theorem shadowFace_eq_self_iff (F : FourFace) :
    shadowFace F = F ↔ F.archimedean = F.prime := by
  constructor
  · intro h
    have h1 := congrArg FourFace.archimedean h
    simp only [shadowFace] at h1
    exact h1.symm
  · intro h
    cases F with
    | mk d a pr =>
        simp only [] at h
        simp [shadowFace, h, h.symm]

/-- On the equator e_corr is the diagonal alone: faces
cancel, positivity is diagonal positivity. -/
theorem eCorrValue_of_equator {F : FourFace}
    (h : F.archimedean = F.prime) :
    eCorrValue F = F.diagonal := by
  unfold eCorrValue
  rw [h]
  ring

end GppECorrFourFaceFinite

end

#print axioms GppECorrFourFaceFinite.eCorrValue_of_equator
