/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import Mathlib.Tactic

/-!
# Which Way Is Forward: determinant-cover lift

Appendix inventory (WWIF v32): the determinant-cover square-root lift
and its no-periodic-square-root theorem. The cover `s ↦ s^2` is exactly
two-to-one away from the branch point, deck transformation `s ↦ -s`,
and admits no deck-invariant section: a square root chosen invariantly
under the deck would force `s = -s`.
-/

namespace GppWWIFDeterminantCover

/-- Deck transformation of the square-root cover. -/
def deck (s : ℂ) : ℂ := -s

theorem deck_involution (s : ℂ) : deck (deck s) = s := by
  simp [deck]

theorem cover_deck_invariant (s : ℂ) : (deck s) ^ 2 = s ^ 2 := by
  simp [deck]

/-- Fibers are exactly deck pairs: same square means equal or deck. -/
theorem fiber_is_deck_pair (s t : ℂ) (h : s ^ 2 = t ^ 2) :
    s = t ∨ s = deck t := by
  have h2 : (s - t) * (s + t) = 0 := by
    have := h
    linear_combination this
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    exact sub_eq_zero.mp h3
  · right
    simp [deck]
    linear_combination h3

/-- No deck-invariant square root away from the branch point: a section
invariant under deck forces s = 0. -/
theorem no_invariant_section (s : ℂ) (h : deck s = s) : s = 0 := by
  simp [deck] at h
  linear_combination -h / 2

end GppWWIFDeterminantCover

#print axioms GppWWIFDeterminantCover.deck_involution
#print axioms GppWWIFDeterminantCover.cover_deck_invariant
#print axioms GppWWIFDeterminantCover.fiber_is_deck_pair
#print axioms GppWWIFDeterminantCover.no_invariant_section
