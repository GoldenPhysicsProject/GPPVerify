/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statement from the GPT/D2 note §1–§2)
-/
import GppVerify.Upstream.DigammaVerticalBounds
import GppVerify.RiemannHypothesis.DigammaQuarterValue

/-!
# The kinetic symbol `a(λ) = Re ψ(1/4 + iλ/2) − ψ(1/4)` is `log |λ| + O(1)`

The kinetic form of the note's `B_{L,N}` is `E(f) = (1/2π) ∫ a(λ) |f̂(λ)|² dλ` with
`a(λ) = Re ψ(1/4 + iλ/2) − ψ(1/4)`. This file defines `a` (`kineticSymbol`) from Mathlib's
`Complex.digamma`, proves `a(0) = 0`, `a ≥ 0` and monotonicity on `[0, ∞)`, and the lower bound the
logarithmic Weyl law needs:

  `log R − A ≤ a(R)` for every `R > 0`, with `A = 40/9 − 2 log 2 − γ − π/2`,

from the in-tree Gauss-series enclosure `re_digamma_ge_asymp` at `a = 1/4`, `b = R/2`, and the closed
value `ψ(1/4) = −γ − π/2 − 3 log 2`. No zero of `ζ` is used.
-/

open Complex

noncomputable section

namespace GppKinetic

/-- The kinetic symbol `a(λ) = Re ψ(1/4 + iλ/2) − ψ(1/4)`. -/
def kineticSymbol (lam : ℝ) : ℝ :=
  (Complex.digamma ⟨1 / 4, lam / 2⟩).re - (Complex.digamma (((1 / 4 : ℝ)) : ℂ)).re

theorem digamma_quarter_re :
    (Complex.digamma (((1 / 4 : ℝ)) : ℂ)).re = -Real.eulerMascheroniConstant - Real.pi / 2 -
      3 * Real.log 2 := by
  rw [GppDigammaQuarter.digamma_quarter_real, Complex.ofReal_re]

theorem kineticSymbol_zero : kineticSymbol 0 = 0 := by
  unfold kineticSymbol
  have : (⟨1 / 4, 0 / 2⟩ : ℂ) = (((1 / 4 : ℝ)) : ℂ) := by
    apply Complex.ext <;> simp
  rw [this]; ring

/-- `a` is monotone on `[0, ∞)` (the note: "increasing in `|λ|`"). -/
theorem kineticSymbol_monotoneOn : MonotoneOn kineticSymbol (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold kineticSymbol
  have h := Complex.monotoneOn_re_digamma (a := 1 / 4) (by norm_num)
    (show x / 2 ∈ Set.Ici (0 : ℝ) from Set.mem_Ici.2 (by linarith [Set.mem_Ici.1 hx]))
    (show y / 2 ∈ Set.Ici (0 : ℝ) from Set.mem_Ici.2 (by linarith [Set.mem_Ici.1 hy]))
    (show x / 2 ≤ y / 2 by linarith)
  simp only at h
  linarith

theorem kineticSymbol_nonneg {lam : ℝ} (h : 0 ≤ lam) : 0 ≤ kineticSymbol lam := by
  have := kineticSymbol_monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
  rwa [kineticSymbol_zero] at this

/-- **`a(R) ≥ log R − A`.** -/
theorem kineticSymbol_lower {R : ℝ} (hR : 0 < R) :
    Real.log R - (40 / 9 - 2 * Real.log 2 - Real.eulerMascheroniConstant - Real.pi / 2) ≤
      kineticSymbol R := by
  unfold kineticSymbol
  have h := Complex.re_digamma_ge_asymp (a := 1 / 4) (by norm_num) (R / 2)
  rw [digamma_quarter_re]
  unfold Complex.DigammaGauss.logPot Complex.DigammaGauss.invQuad at h
  have hb : 0 < R / 2 := by positivity
  have h1 : Real.log R - Real.log 2 ≤
      Real.log ((1 / 4 + 1 / 2 : ℝ) ^ 2 + (R / 2) ^ 2) / 2 := by
    have hle : (R / 2) ^ 2 ≤ (1 / 4 + 1 / 2 : ℝ) ^ 2 + (R / 2) ^ 2 := by nlinarith
    have := Real.log_le_log (by positivity) hle
    have e : Real.log ((R / 2) ^ 2) = 2 * (Real.log R - Real.log 2) := by
      rw [Real.log_pow, Real.log_div hR.ne' (by norm_num)]; norm_num
    linarith
  have h2 : (1 / 4 : ℝ) / ((1 / 4) ^ 2 + (R / 2) ^ 2) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3 : 1 / ((1 / 4 + 1 / 2 : ℝ) ^ 2 + (R / 2) ^ 2) / 4 ≤ 4 / 9 := by
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (R / 2)]
  linarith

end GppKinetic

#print axioms GppKinetic.kineticSymbol_monotoneOn
#print axioms GppKinetic.kineticSymbol_nonneg
#print axioms GppKinetic.kineticSymbol_lower
