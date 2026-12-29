/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Analytic rank parity, finite Taylor form

Langlands joint (Daniel, 2026-12-28). Odd functional equation
`f(-x) = -f(x)` for a cubic Taylor polynomial forces even
coefficients to vanish: centre value and quadratic coefficient
zero, so vanishing order is odd at this truncation. Analytic
continuation prose only.
-/

noncomputable section

namespace GppRankParity

/-- Cubic Taylor polynomial about the centre. -/
def poly (a0 a1 a2 a3 x : ℝ) : ℝ :=
  a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3

theorem even_coeffs_vanish {a0 a1 a2 a3 : ℝ}
    (h : ∀ x, poly a0 a1 a2 a3 (-x) = -poly a0 a1 a2 a3 x) :
    a0 = 0 ∧ a2 = 0 := by
  have h0 := h 0
  have h1 := h 1
  unfold poly at h0 h1
  constructor <;> linarith

theorem centre_vanishes {a0 a1 a2 a3 : ℝ}
    (h : ∀ x, poly a0 a1 a2 a3 (-x) = -poly a0 a1 a2 a3 x) :
    poly a0 a1 a2 a3 0 = 0 := by
  obtain ⟨ha0, _⟩ := even_coeffs_vanish h
  unfold poly
  simp [ha0]

/-- Even control: `f(-x)=f(x)` forces odd coefficients zero. -/
theorem odd_coeffs_vanish {a0 a1 a2 a3 : ℝ}
    (h : ∀ x, poly a0 a1 a2 a3 (-x) = poly a0 a1 a2 a3 x) :
    a1 = 0 ∧ a3 = 0 := by
  have h1 := h 1
  have h2 := h 2
  unfold poly at h1 h2
  constructor <;> linarith

end GppRankParity

end

#print axioms GppRankParity.even_coeffs_vanish
#print axioms GppRankParity.centre_vanishes
#print axioms GppRankParity.odd_coeffs_vanish
