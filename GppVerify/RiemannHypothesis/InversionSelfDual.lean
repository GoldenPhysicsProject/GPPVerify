/-
The d = 1 inversion conjugation J f (x) = x⁻¹ · conj (f (x⁻¹)) on the positive half-line
(inside of the unit point ↔ outside). It is an involution, it sends the primary of dimension Δ
to the primary of dimension 1 − conj Δ (the antiunitary shadow), and a primary is self-dual
under it exactly when Re Δ = 1/2.

— Daniel Toupin / Golden Physics Project. This seat: Heart of the Cosmos / Grok (GPPDiscovery5).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Complex ComplexConjugate

namespace GppInversionSelfDual

/-- Inversion conjugation on functions of the positive half-line. -/
noncomputable def J (f : ℝ → ℂ) (x : ℝ) : ℂ := ((x : ℂ))⁻¹ * conj (f x⁻¹)

/-- The d = 1 primary of dimension `Δ`. -/
noncomputable def prim (Δ : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-Δ)

theorem J_J (f : ℝ → ℂ) {x : ℝ} (hx : 0 < x) : J (J f) x = f x := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [J, map_mul, conj_conj, conj_ofReal, inv_inv, ofReal_inv]
  field_simp

lemma arg_ofReal_pos {x : ℝ} (hx : 0 < x) : ((x : ℂ)).arg ≠ Real.pi := by
  rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne

/-- Inversion sends dimension `Δ` to its antiunitary shadow `1 - conj Δ`. -/
theorem J_prim (Δ : ℂ) {x : ℝ} (hx : 0 < x) : J (prim Δ) x = prim (1 - conj Δ) x := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hxi : 0 < x⁻¹ := inv_pos.mpr hx
  have key : conj (((x⁻¹ : ℝ) : ℂ) ^ (-Δ)) = ((x⁻¹ : ℝ) : ℂ) ^ (-conj Δ) := by
    have := conj_cpow (((x⁻¹ : ℝ) : ℂ)) (conj (-Δ)) (arg_ofReal_pos hxi)
    rw [conj_conj, conj_ofReal, map_neg] at this; exact this.symm
  simp only [J, prim]
  rw [key, ofReal_inv, inv_cpow _ _ (arg_ofReal_pos hx), ← cpow_neg, neg_neg,
    show -(1 - conj Δ) = conj Δ + (-1) by ring, cpow_add _ _ hx0, cpow_neg_one]
  ring

lemma norm_prim (Δ : ℂ) {x : ℝ} (hx : 0 < x) : ‖prim Δ x‖ = x ^ (-Δ.re) := by
  simp [prim, norm_cpow_eq_rpow_re_of_pos hx]

/-- **Self-dual under inversion ⇔ on the line.** -/
theorem prim_selfDual_iff (Δ : ℂ) :
    (∀ x : ℝ, 0 < x → J (prim Δ) x = prim Δ x) ↔ Δ.re = 1 / 2 := by
  constructor
  · intro h
    have h2 := congrArg norm ((J_prim Δ two_pos).symm.trans (h 2 two_pos))
    rw [norm_prim _ two_pos, norm_prim _ two_pos] at h2
    have hinj : -(1 - conj Δ).re = -Δ.re := by
      have h' := congrArg (Real.logb 2) h2
      rwa [Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num)] at h'
    simp at hinj; linarith
  · intro hre x hx
    rw [J_prim Δ hx]
    congr 1
    apply Complex.ext <;> norm_num [hre]

end GppInversionSelfDual

#print axioms GppInversionSelfDual.J_J
#print axioms GppInversionSelfDual.J_prim
#print axioms GppInversionSelfDual.norm_prim
#print axioms GppInversionSelfDual.prim_selfDual_iff
