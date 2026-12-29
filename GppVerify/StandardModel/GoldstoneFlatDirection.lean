/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Goldstone flat direction, finite exact form

Dynamics joint (Daniel, 2026-12-28). Potential depends only on
`|φ|²`: exact angular flatness under unit phases, explicit-breaking
defect lifting the degeneracy. Gauged eating prose only.
-/

noncomputable section

namespace GppGoldstone

/-- Mexican-hat potential in `r = |φ|²`. -/
def potential (mu2 lam : ℝ) (φ : ℂ) : ℝ :=
  -mu2 * Complex.normSq φ + lam * (Complex.normSq φ) ^ 2

theorem angular_flat {mu2 lam : ℝ} {φ u : ℂ} (hu : ‖u‖ = 1) :
    potential mu2 lam (u * φ) = potential mu2 lam φ := by
  unfold potential
  rw [Complex.normSq_mul]
  have h : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, hu]
    norm_num
  rw [h]
  ring

/-- **Control:** explicit breaking `ε Re φ` differs by `2εv`. -/
theorem breaking_defect (ε v : ℝ) :
    ε * ((v : ℂ).re) - ε * ((-v : ℝ) : ℂ).re = 2 * ε * v := by
  simp
  ring

/-- Same-norm points have equal potential. -/
theorem same_norm {mu2 lam : ℝ} {φ ψ : ℂ}
    (h : Complex.normSq φ = Complex.normSq ψ) :
    potential mu2 lam φ = potential mu2 lam ψ := by
  unfold potential
  rw [h]

end GppGoldstone

end

#print axioms GppGoldstone.angular_flat
#print axioms GppGoldstone.breaking_defect
#print axioms GppGoldstone.same_norm
