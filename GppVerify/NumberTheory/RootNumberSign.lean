/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Root-number sign from the functional equation, finite form

Langlands joint (Daniel, 2026-12-28). Abstract completed `L` with
`Λ(s) = ε Λ(1 - s)` hypothesis: `ε² = 1` given a nonzero value,
centre vanishing when `ε = -1`, inconsistent control otherwise.
Existence and analytic continuation prose only.
-/

noncomputable section

namespace GppRootNumber

theorem epsilon_sq {Λ : ℂ → ℂ} {ε : ℂ}
    (hfe : ∀ s, Λ s = ε * Λ (1 - s))
    {s₀ : ℂ} (hne : Λ s₀ ≠ 0) : ε ^ 2 = 1 := by
  have h1 := hfe s₀
  have h2 := hfe (1 - s₀)
  rw [show (1 : ℂ) - (1 - s₀) = s₀ by ring] at h2
  rw [h2] at h1
  have : Λ s₀ = ε ^ 2 * Λ s₀ := by
    rw [h1]
    ring
  have h3 : (ε ^ 2 - 1) * Λ s₀ = 0 := by
    linear_combination -this
  rcases mul_eq_zero.mp h3 with h | h
  · exact eq_of_sub_eq_zero h
  · exact absurd h hne

theorem centre_vanishing {Λ : ℂ → ℂ}
    (hfe : ∀ s, Λ s = -1 * Λ (1 - s)) : Λ (1/2) = 0 := by
  have h := hfe (1/2)
  rw [show (1 : ℂ) - 1/2 = 1/2 by norm_num] at h
  linear_combination h / 2

/-- **Control:** `ε ≠ ±1` in square sense forces `Λ` identically zero
at any point where the equation is applied twice. -/
theorem control {Λ : ℂ → ℂ} {ε : ℂ}
    (hfe : ∀ s, Λ s = ε * Λ (1 - s)) (hε : ε ^ 2 ≠ 1)
    (s₀ : ℂ) : Λ s₀ = 0 := by
  by_contra hne
  exact hε (epsilon_sq hfe hne)

end GppRootNumber

end

#print axioms GppRootNumber.epsilon_sq
#print axioms GppRootNumber.centre_vanishing
#print axioms GppRootNumber.control
