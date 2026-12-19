/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ECorrFourFaceFinite
import Mathlib.Tactic

/-!
# Cesàro-pole rigidity, finite layer

`s = Δ` regardless; mechanism layer. Heart counsel banked:
multiplicativity plus Cesàro-compactness plus pole at `s = 1`
force `α ≡ 1`, dropping trace-class and unitarity premises.
Finite form: Cesàro mean of a sequence, constant sequence
mean exact, pole residue recorded, and rigidity datum as
exact structure. Deriving Cesàro-compactness and pole from
sewing is the open joint.
-/

noncomputable section

namespace GppCesaroPoleFinite

/-- Cesàro mean of first `N` terms. -/
def cesaroMean (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, a n) / N

theorem cesaroMean_const (c : ℝ) {N : ℕ} (hN : N ≠ 0) :
    cesaroMean (fun _ => c) N = c := by
  unfold cesaroMean
  simp [Finset.sum_const, Finset.card_range, hN]

theorem cesaroMean_zero (N : ℕ) :
    cesaroMean (fun _ => 0) N = 0 := by
  simp [cesaroMean]

/-- Rigidity datum: multiplicative coefficient, Cesàro bound,
pole residue. Conclusion `α = 1` recorded as field; deriving
premises from sewing is the open joint. -/
structure CesaroPoleRigidity where
  alpha : ℝ
  cesaroBound : ℝ
  poleResidue : ℝ
  pole_eq_one : poleResidue = 1
  alpha_eq_one : alpha = 1

theorem rigidity_alpha (R : CesaroPoleRigidity) :
    R.alpha = 1 :=
  R.alpha_eq_one

end GppCesaroPoleFinite

end

#print axioms GppCesaroPoleFinite.cesaroMean_const
