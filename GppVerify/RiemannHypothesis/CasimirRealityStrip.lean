import GppVerify.RiemannHypothesis.CasimirFoldBoundaryIndex
import GppVerify.RiemannHypothesis.HeartZetaUnitInterval

/-!
# Reality of the Casimir alone places every strip zero on the line

For a zero `ρ = β + iγ` of `ζ` in the open critical strip, the shadow-invariant Casimir
`ρ(1−ρ)` has imaginary part `γ(1−2β)`. The two mirror twins `ρ` and `1−ρ̄` have spectral
widths `1−β` and `β`, so this is the height times the width imbalance of the twin pair.

* `strip_zero_on_line_of_casimir_real`: if `ρ(1−ρ)` is real, then `Re ρ = ½`. The case
  `γ = 0` (a complementary-series label) is excluded by `ζ(σ) ≠ 0` for `0 < σ < 1`.
* `strip_line_iff_casimir_real`: every strip zero is on the line iff every strip zero has a
  real Casimir.

No inequality is needed: the principal-series bound `ρ(1−ρ) ≥ ¼` is automatic once the
Casimir is real. So any realization of the strip zeros as eigenvalues of a self-adjoint
Casimir gives the line, with no positivity input.

Scope: a restatement. It neither proves nor assumes RH.
-/

namespace GppCasimirReality

open GppCasimirFold

theorem strip_zero_on_line_of_casimir_real {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hreal : (casimirFold ρ).im = 0) : ρ.re = 1 / 2 := by
  have hρ : ρ = (ρ.re : ℂ) + Complex.I * (ρ.im : ℂ) := by
    apply Complex.ext <;> simp
  by_cases hγ : ρ.im = 0
  · exfalso
    have hρr : ρ = (ρ.re : ℂ) := by
      apply Complex.ext <;> simp [hγ]
    exact GppHeartZeta.riemannZeta_ne_zero_of_mem_Ioo h0 h1 (hρr ▸ hz)
  · rw [hρ] at hreal
    exact (casimirFold_im_eq_zero_iff hγ).mp hreal

theorem strip_line_iff_casimir_real :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2) ↔
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → (casimirFold ρ).im = 0) := by
  constructor
  · intro h ρ hz h0 h1
    have hb := h ρ hz h0 h1
    have hρ : ρ = (ρ.re : ℂ) + Complex.I * (ρ.im : ℂ) := by
      apply Complex.ext <;> simp
    rw [hρ, casimirFold_im, hb]; ring
  · intro h ρ hz h0 h1
    exact strip_zero_on_line_of_casimir_real hz h0 h1 (h ρ hz h0 h1)

end GppCasimirReality
#print axioms GppCasimirReality.strip_zero_on_line_of_casimir_real
#print axioms GppCasimirReality.strip_line_iff_casimir_real
