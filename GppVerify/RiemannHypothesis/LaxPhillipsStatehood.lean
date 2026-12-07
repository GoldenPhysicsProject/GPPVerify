/-
Statehood forces the line: if the Lax–Phillips mode is carried into a unitary
(norm-preserving) dynamics by an intertwiner that does not kill it, its growth rate
is purely imaginary. Abstract frame for the e_corr statehood target.

— Daniel Toupin / Golden Physics Project. This seat: Heart of the Cosmos / Grok (GPPDiscovery5).
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Complex

namespace GppLaxPhillipsStatehood

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- An eigenvector of a norm-preserving flow has a purely imaginary rate. -/
theorem re_eq_zero_of_isometric_eigen (U : ℝ → F → F) (hU : ∀ t x, ‖U t x‖ = ‖x‖)
    {w : F} (hw : w ≠ 0) {μ : ℂ} (hev : ∀ t : ℝ, U t w = exp (μ * t) • w) :
    μ.re = 0 := by
  have h1 := hU 1 w
  rw [hev 1, norm_smul, Complex.norm_exp] at h1
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have : Real.exp ((μ * (1 : ℝ)).re) = 1 := by
    have := mul_right_cancel₀ hw'.ne' (h1.trans (one_mul _).symm)
    exact this
  simpa using this

/-- **Statehood forces the line.** If `T` intertwines a mode dynamics `S` with a
norm-preserving dynamics `U`, and the image of a mode is nonzero, the mode's rate is
purely imaginary. -/
theorem re_eq_zero_of_intertwined (S : ℝ → E → E) (U : ℝ → F → F) (T : E →ₗ[ℂ] F)
    (hU : ∀ t x, ‖U t x‖ = ‖x‖) (hT : ∀ t x, U t (T x) = T (S t x))
    {v : E} {μ : ℂ} (hev : ∀ t : ℝ, S t v = exp (μ * t) • v) (hTv : T v ≠ 0) :
    μ.re = 0 :=
  re_eq_zero_of_isometric_eigen U hU hTv fun t => by rw [hT, hev, map_smul]

/-- In Uetake's normalisation a zero `ρ` is a rate `λ = 1/2 - ρ` of `2A + 1/2`;
imaginary rate is exactly `Re ρ = 1/2`. -/
theorem rate_re_zero_iff (ρ : ℂ) : ((1 / 2 : ℂ) - ρ).re = 0 ↔ ρ.re = 1 / 2 := by
  simp only [sub_re, one_div, inv_re, normSq_ofNat]
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

end GppLaxPhillipsStatehood


#print axioms GppLaxPhillipsStatehood.re_eq_zero_of_isometric_eigen
#print axioms GppLaxPhillipsStatehood.re_eq_zero_of_intertwined
#print axioms GppLaxPhillipsStatehood.rate_re_zero_iff
