/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

/-!
# Veneziano pole–residue algebra (Why String Theory Works v5, T3)

Normalization as routed: `A(s,t) = Γ(-α's) Γ(-α't) / Γ(-α's-α't)`,
here at `α' = 1` (general `α'` is the rescaling `s ↦ α's`).
Residue factor at the s-pole `s = n` is the explicit polynomial
`(-1)^n ∏_{j=1}^n (t + j)` in `t`, from `Γ(z+1) = z Γ(z)`.
Beta-integral representation on `Re s < 0`, `Re t < 0`.
-/

namespace GppVeneziano

open Complex Finset

/-- Veneziano amplitude at `α' = 1`. -/
noncomputable def veneziano (s t : ℂ) : ℂ :=
  Gamma (-s) * Gamma (-t) / Gamma (-s - t)

/-- Residue polynomial factor at pole `s = n`. -/
noncomputable def residueFactor (n : ℕ) (t : ℂ) : ℂ :=
  (-1) ^ n * ∏ j ∈ Finset.Icc 1 n, (t + j)

/-- Gamma ratio is the residue polynomial: `Γ(-t) / Γ(-n-t)`
equals `(-1)^n ∏_{j=1}^n (t+j)`, wherever the recurrence steps
avoid the Gamma poles. -/
theorem gamma_ratio_eq_residueFactor (n : ℕ) (t : ℂ)
    (h : ∀ k : ℕ, k < n → (-(n : ℂ) - t + k) ≠ 0)
    (hΓ : Gamma (-(n : ℂ) - t) ≠ 0) :
    Gamma (-t) / Gamma (-(n : ℂ) - t) = residueFactor n t := by
  induction n with
  | zero => simp [residueFactor]
  | succ n ih =>
    have h' : ∀ k : ℕ, k < n → (-(n : ℂ) - t + k) ≠ 0 := by
      intro k hk
      have := h (k + 1) (by omega)
      push_cast at this ⊢
      convert this using 1
      push_cast
      ring
    have hstep : Gamma (-(n : ℂ) - t) =
        (-(n : ℂ) - 1 - t) * Gamma (-(n : ℂ) - 1 - t) := by
      have hz : (-(n : ℂ) - 1 - t) ≠ 0 := by
        have := h 0 (Nat.succ_pos n)
        push_cast at this ⊢
        convert this using 1
        push_cast
        ring
      have := Gamma_add_one (-(n : ℂ) - 1 - t) hz
      convert this using 2 <;> ring
    have hΓ' : Gamma (-(n : ℂ) - t) ≠ 0 := hΓ
    rw [show (-((n + 1 : ℕ) : ℂ) - t) = -(n : ℂ) - 1 - t by push_cast; ring]
    rw [← hstep]
    rw [ih h' hΓ']
    rw [residueFactor, residueFactor]
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 n)]
    push_cast
    ring

/-- Residue factor values: degree-`n` polynomial data at `n = 0,1,2`
as falsifier checks. -/
theorem residueFactor_zero (t : ℂ) : residueFactor 0 t = 1 := by
  simp [residueFactor]

theorem residueFactor_one (t : ℂ) : residueFactor 1 t = -(t + 1) := by
  simp [residueFactor]
  ring

theorem residueFactor_two (t : ℂ) :
    residueFactor 2 t = (t + 1) * (t + 2) := by
  norm_num [residueFactor, Finset.prod_Icc_succ_top]
  ring

/-- Beta-integral representation where it converges:
`Re s < 0` and `Re t < 0`. -/
theorem veneziano_eq_betaIntegral (s t : ℂ)
    (hs : s.re < 0) (ht : t.re < 0) :
    veneziano s t = betaIntegral (-s) (-t) := by
  rw [veneziano, betaIntegral_eq_Gamma_mul_div]
  · congr 2
    ring
  · simp [hs]
  · simp [ht]

/-- Symmetry in the two channels, exact. -/
theorem veneziano_symm (s t : ℂ) :
    veneziano s t = veneziano t s := by
  simp [veneziano, mul_comm, add_comm]

end GppVeneziano

#print axioms GppVeneziano.gamma_ratio_eq_residueFactor
#print axioms GppVeneziano.residueFactor_one
#print axioms GppVeneziano.residueFactor_two
#print axioms GppVeneziano.veneziano_eq_betaIntegral
#print axioms GppVeneziano.veneziano_symm
