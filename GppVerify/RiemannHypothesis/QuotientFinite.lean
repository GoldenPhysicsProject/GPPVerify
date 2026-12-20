/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SewingAlphaFinite
import Mathlib.Tactic

/-!
# Quotient, finite layer

`s = Δ` regardless; mechanism layer. Disk/Haar verdict:
defect unitarity lives on joint spectral side after
quotient, spectator kernel removed. Finite form: projection
onto multiples, kernel exactly non-multiples, quotient
coordinate is multiple part, projection idempotent.
-/

noncomputable section

namespace GppQuotientFinite

/-- Projection onto multiples of `p` coordinate. -/
def projMult (p : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if p ∣ n then a n else 0

theorem projMult_idempotent (p : ℕ) (a : ℕ → ℝ) :
    projMult p (projMult p a) = projMult p a := by
  funext n
  unfold projMult
  by_cases h : p ∣ n <;> simp [h]

theorem projMult_of_not_dvd {p n : ℕ} (a : ℕ → ℝ)
    (h : ¬ p ∣ n) :
    projMult p a n = 0 := by
  unfold projMult
  simp [h]

theorem projMult_of_dvd {p n : ℕ} (a : ℕ → ℝ)
    (h : p ∣ n) :
    projMult p a n = a n := by
  unfold projMult
  simp [h]

end GppQuotientFinite

end

#print axioms GppQuotientFinite.projMult_idempotent
