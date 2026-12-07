/-
Lattice shadow reflection is unitary on the edge line.

phi(Δ) = Λ(2 - Δ) / Λ(Δ), Λ = completedRiemannZeta. On Re Δ = 1 we have
2 - Δ = conj Δ and Λ(conj s) = conj Λ(s), so ‖phi Δ‖ = 1.

— Daniel Toupin / Golden Physics Project. This seat: Heart of the Cosmos / Grok (GPPDiscovery5).
-/
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing

open Complex ComplexConjugate Real

namespace GppLatticeShadowUnitary

/-- Lattice shadow reflection coefficient. -/
noncomputable def phi (Δ : ℂ) : ℂ := completedRiemannZeta (2 - Δ) / completedRiemannZeta Δ

lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have hπ : ((π : ℝ) : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne
  have hc : conj ((π : ℝ) : ℂ) = (π : ℂ) := conj_ofReal _
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj]
  congr 1
  · have : -conj s / 2 = conj (-s / 2) := by simp [map_div₀, map_ofNat]
    rw [this, cpow_conj _ _ hπ, hc]
  · congr 1; simp [map_div₀, map_ofNat]

lemma completed_eq_mul {s : ℂ} (hs : 0 < re s) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs)]

/-- Conjugation symmetry of the completed zeta on the right half-plane. -/
theorem completedRiemannZeta_conj {s : ℂ} (hs : 0 < re s) :
    completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  have hs' : 0 < re (conj s) := by simpa using hs
  rw [completed_eq_mul hs', completed_eq_mul hs, map_mul, Gammaℝ_conj, riemannZeta_conj]

lemma completed_ne_zero {s : ℂ} (hs : 1 ≤ re s) : completedRiemannZeta s ≠ 0 := by
  rw [completed_eq_mul (by linarith)]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by linarith)) (riemannZeta_ne_zero_of_one_le_re hs)

/-- On the edge line the shadow partner is the conjugate. -/
lemma two_sub_eq_conj {Δ : ℂ} (h : re Δ = 1) : 2 - Δ = conj Δ := by
  apply Complex.ext <;> norm_num [h]

/-- **Unitarity of the lattice shadow reflection** on `Re Δ = 1`. -/
theorem norm_phi_eq_one {Δ : ℂ} (h : re Δ = 1) : ‖phi Δ‖ = 1 := by
  have hne := completed_ne_zero (s := Δ) h.ge
  rw [phi, two_sub_eq_conj h, completedRiemannZeta_conj (by linarith), norm_div,
    Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne)]

end GppLatticeShadowUnitary


#print axioms GppLatticeShadowUnitary.completedRiemannZeta_conj
#print axioms GppLatticeShadowUnitary.norm_phi_eq_one
