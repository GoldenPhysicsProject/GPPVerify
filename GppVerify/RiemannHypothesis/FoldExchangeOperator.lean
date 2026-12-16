/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ECorrSewingSelector
import Mathlib.Tactic

/-!
# Fold exchange operator

Folded at the boundary, the antisymmetric halves overlap and
coincide; the zitter flip-flop exchanges the real halves, and `i`
is quarter-turn bookkeeping, square `-1`. Exchange is sewing data
beyond finite packets. Falsifier: it does not select against even
annihilators. `rhoBar` and `cos` are both exchange-fixed, so
`rhoBar + cos` is fixed exactly as `rhoBar` is; exchange kills the
odd perturbation and nothing even.
-/

namespace GppFoldExchange

open GppECorrSewingSelector GppPacketPairing

/-- Exchange of the two real halves. -/
def exchangePair (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1)

/-- Quarter-turn bookkeeping: `i` as a real operator. -/
def quarterTurnPair (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, p.1)

theorem exchangePair_involutive (p : ℝ × ℝ) :
    exchangePair (exchangePair p) = p := rfl

/-- Quarter-turn square is `-1`, exact. -/
theorem quarterTurnPair_sq (p : ℝ × ℝ) :
    quarterTurnPair (quarterTurnPair p) = -p := by
  ext <;> simp [quarterTurnPair]

theorem exchange_quarterTurn_anticommute (p : ℝ × ℝ) :
    exchangePair (quarterTurnPair (exchangePair p)) =
      -quarterTurnPair p := by
  ext <;> simp [exchangePair, quarterTurnPair]

/-- Fixed locus: folded halves coincide on the diagonal. -/
theorem exchangePair_fixed_iff (p : ℝ × ℝ) :
    exchangePair p = p ↔ p.1 = p.2 := by
  constructor
  · intro h
    have := congrArg Prod.fst h
    simpa [exchangePair] using this.symm
  · intro h
    ext <;> simp [exchangePair, h]

/-- Parity residue: zero exactly on the fixed locus. -/
noncomputable def parityResidue (p : ℝ × ℝ) : ℝ := (p.1 - p.2) / 2

theorem parityResidue_eq_zero_iff (p : ℝ × ℝ) :
    parityResidue p = 0 ↔ p.1 = p.2 := by
  simp [parityResidue, sub_eq_zero]

/-- Function exchange: reflection. -/
def exch (f : ℝ → ℝ) (r : ℝ) : ℝ := f (-r)

theorem exch_cos : exch Real.cos = Real.cos := by
  funext r
  simp [exch, Real.cos_neg]

theorem exch_rhoBar : exch rhoBar = rhoBar := by
  funext r
  simp [exch, rhoBar_even]

/-- **Falsifier:** exchange does not separate the cos annihilator. -/
theorem exch_rhoBar_add_cos :
    exch (fun r => rhoBar r + Real.cos r) =
      (fun r => rhoBar r + Real.cos r) ∧
    (fun r => rhoBar r + Real.cos r) ≠ rhoBar := by
  constructor
  · funext r
    simp [exch, rhoBar_even, Real.cos_neg]
  · intro h
    have := congrFun h 0
    simp at this

end GppFoldExchange

#print axioms GppFoldExchange.quarterTurnPair_sq
#print axioms GppFoldExchange.exchange_quarterTurn_anticommute
#print axioms GppFoldExchange.exchangePair_fixed_iff
#print axioms GppFoldExchange.parityResidue_eq_zero_iff
#print axioms GppFoldExchange.exch_rhoBar_add_cos
