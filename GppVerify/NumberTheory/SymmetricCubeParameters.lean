/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Symmetric-cube Satake parameters

Langlands joint (Daniel, 2026-12-28). Parameter algebra only: `GL₂`
parameters `(α, β)` lift to `GL₄` parameters `α³, α²β, αβ², β³`.
Trace `a³ - 2ad` with `a = α + β`, `d = αβ`; determinant `(αβ)⁶`;
temperedness forward; shifted exponent triples. Lift prose only.
-/

noncomputable section

namespace GppSymCube

theorem trace_identity (α β : ℂ) :
    α ^ 3 + α ^ 2 * β + α * β ^ 2 + β ^ 3 =
      (α + β) ^ 3 - 2 * (α + β) * (α * β) := by ring

theorem determinant_identity (α β : ℂ) :
    α ^ 3 * (α ^ 2 * β) * (α * β ^ 2) * β ^ 3 = (α * β) ^ 6 := by ring

theorem tempered_preserved {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    ‖α ^ 3‖ = 1 ∧ ‖α ^ 2 * β‖ = 1 ∧ ‖α * β ^ 2‖ = 1 ∧ ‖β ^ 3‖ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [norm_mul, norm_pow, hα, hβ]

/-- **Shifted control:** norms `p^{3θ}` and `p^{θ}`, exponent triples. -/
theorem shifted_control {p θ : ℝ} (hp : 1 < p) (hθ : 0 < θ) :
    ‖(((p ^ θ : ℝ) : ℂ)) ^ 3‖ = p ^ (3 * θ) ∧
      ‖(((p ^ θ : ℝ) : ℂ)) ^ 2 * ((p ^ (-θ) : ℝ) : ℂ)‖ = p ^ θ ∧
      p ^ (3 * θ) ≠ 1 := by
  have hp0 : (0:ℝ) < p := by linarith
  constructor
  · rw [norm_pow]
    simp [Complex.norm_real, abs_of_pos (Real.rpow_pos_of_pos hp0 θ),
      ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    ring_nf
  constructor
  · rw [norm_mul, norm_pow]
    simp [Complex.norm_real, abs_of_pos (Real.rpow_pos_of_pos hp0 θ),
      abs_of_pos (Real.rpow_pos_of_pos hp0 (-θ)),
      ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
      ← Real.rpow_add hp0]
    ring_nf
  · exact ne_of_gt (Real.one_lt_rpow hp (by linarith))

end GppSymCube

end

#print axioms GppSymCube.trace_identity
#print axioms GppSymCube.determinant_identity
#print axioms GppSymCube.tempered_preserved
#print axioms GppSymCube.shifted_control
