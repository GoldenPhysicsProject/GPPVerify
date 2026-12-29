/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.NumberTheory.GL2SatakeFinite
import Mathlib.Tactic

/-!
# Whittaker model, Casselman–Shalika finite core

Attaches to `GL2SatakeFinite` (Touchstone): Satake parameters
`α, β`, Hecke coefficient sequence `coeff α β k` with closed form
`∑_{j=0}^k α^{k-j} β^j`. The spherical Whittaker function at
`diag(p^k, 1)` is, by Casselman–Shalika, the Schur polynomial in
the Satake parameters with the modular normalization:
`W_k = p^{-k/2} · coeff α β k`. The Hecke coefficient IS the
Whittaker value; this module proves the finite joints of that
dictionary:

* normalization `W_0 = 1`;
* three-term recurrence inherited from the landed Hecke recurrence;
* tempered bound `|W_k| ≤ (k+1) p^{-k/2}` when `|α| = |β| = 1`,
  triangle inequality on `k+1` unit terms;
* shifted control: `α = r`, `β = r⁻¹`, real `r > 1`, gives
  `coeff ≥ r^k`, so Whittaker values grow exponentially in `k`
  before the `p^{-k/2}` normalization — growth detects
  non-temperedness.

Uniqueness of the Whittaker model (`dim Hom_N(π, ψ) ≤ 1`) is the
named hypothesis layer above this finite core; the values here are
the spherical vector's, whose existence the dictionary asserts.
Falsifier: spherical Whittaker values other than the Schur/Hecke
coefficient break the Satake–Whittaker dictionary. The Whittaker
coefficient is the Fourier coefficient of the automorphic form,
the prime-side expansion of its `L`-function.
-/

noncomputable section

namespace GppWhittakerFinite

/-- Spherical Whittaker value at `diag(p^k, 1)`, Casselman–Shalika
normalization: `p^{-k/2}` times the landed Hecke coefficient. -/
def W (p : ℕ) (α β : ℂ) (k : ℕ) : ℂ :=
  (Real.sqrt p)⁻¹ ^ k * GppGL2Satake.coeff α β k

theorem W_zero (p : ℕ) (α β : ℂ) : W p α β 0 = 1 := by
  simp [W, GppGL2Satake.coeff_zero]

/-- Recurrence inherited from the landed Hecke recurrence. -/
theorem W_recurrence (p : ℕ) (α β : ℂ) (k : ℕ) :
    W p α β (k + 2)
      = (α + β) * (Real.sqrt p)⁻¹ * W p α β (k + 1)
        - α * β * ((Real.sqrt p)⁻¹) ^ 2 * W p α β k := by
  simp only [W, GppGL2Satake.coeff_recurrence]
  ring

/-- Tempered bound: `|α| = |β| = 1` gives
`|coeff α β k| ≤ k + 1`, the triangle inequality on the landed
closed form. -/
theorem coeff_tempered_bound {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (k : ℕ) : ‖GppGL2Satake.coeff α β k‖ ≤ k + 1 := by
  rw [GppGL2Satake.coeff_eq_sum]
  calc ‖∑ j ∈ Finset.range (k + 1), α ^ (k - j) * β ^ j‖
      ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ (k - j) * β ^ j‖ :=
        norm_sum_le _ _
    _ = k + 1 := by
        simp [norm_mul, norm_pow, hα, hβ]

/-- Shifted control: `α = r`, `β = r⁻¹`, real `r > 1`, coefficient
at least `r^k` — exponential growth detecting non-temperedness. -/
theorem coeff_shifted_growth {r : ℝ} (hr : 1 < r) (k : ℕ) :
    r ^ k ≤ ‖GppGL2Satake.coeff (r : ℂ) (r : ℂ)⁻¹ k‖ := by
  rw [GppGL2Satake.coeff_eq_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (0:ℝ) ≤ ((r : ℂ) ^ (k - j) * ((r : ℂ)⁻¹) ^ j).re := by
    intro j _
    have hr0 : (0:ℝ) < r := lt_trans zero_lt_one hr
    have : (r : ℂ) ^ (k - j) * ((r : ℂ)⁻¹) ^ j
        = ((r ^ (k - j) * (r⁻¹) ^ j : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
    exact mul_nonneg (pow_nonneg hr0.le _)
      (pow_nonneg (inv_nonneg.mpr hr0.le) _)
  have hre : (∑ j ∈ Finset.range (k + 1),
        (r : ℂ) ^ (k - j) * ((r : ℂ)⁻¹) ^ j).re
      = ∑ j ∈ Finset.range (k + 1),
        ((r : ℂ) ^ (k - j) * ((r : ℂ)⁻¹) ^ j).re := by
    simpa only [Complex.coe_reAddGroupHom] using
      map_sum Complex.reAddGroupHom _ (Finset.range (k + 1))
  have hfirst : r ^ k
      = ((r : ℂ) ^ (k - 0) * ((r : ℂ)⁻¹) ^ 0).re := by
    simp only [Nat.sub_zero, pow_zero, mul_one, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  calc r ^ k = ((r : ℂ) ^ (k - 0) * ((r : ℂ)⁻¹) ^ 0).re := hfirst
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          ((r : ℂ) ^ (k - j) * ((r : ℂ)⁻¹) ^ j).re :=
        Finset.single_le_sum hterm (Finset.mem_range.mpr (Nat.succ_pos k))
    _ = (∑ j ∈ Finset.range (k + 1),
          (r : ℂ) ^ (k - j) * ((r : ℂ)⁻¹) ^ j).re := hre.symm
    _ ≤ ‖∑ j ∈ Finset.range (k + 1),
          (r : ℂ) ^ (k - j) * ((r : ℂ)⁻¹) ^ j‖ :=
        Complex.re_le_norm _

end GppWhittakerFinite

end

#print axioms GppWhittakerFinite.W_zero
#print axioms GppWhittakerFinite.W_recurrence
#print axioms GppWhittakerFinite.coeff_tempered_bound
#print axioms GppWhittakerFinite.coeff_shifted_growth
