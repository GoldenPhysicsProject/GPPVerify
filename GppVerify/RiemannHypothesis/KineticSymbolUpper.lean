import GppVerify.RiemannHypothesis.KineticSymbolLogBound

/-!
# The kinetic symbol is `≤ log(1 + |λ|) + A₀`

Companion to `KineticSymbolLogBound` (`log R − A ≤ a(R)`). For `a(λ) = Re ψ(1/4 + iλ/2) − ψ(1/4)`,

  `a(λ) ≤ log(1 + |λ|) + 8 + γ + π/2 + 3 log 2`   for every real `λ`.

From the in-tree upper enclosure `re_digamma_le_asymp` at `a = 1/4`, `b = λ/2`:
`Re ψ ≤ ½ log((3/4)² + (λ/2)²) − (1/4)/((1/4)² + (λ/2)²) + 8`, dropping the nonpositive middle term and
bounding `(3/4)² + (λ/2)² ≤ (1 + |λ|)²`; and `ψ(1/4) = −γ − π/2 − 3 log 2`. No zero of `ζ` is used.
-/

open Complex

noncomputable section

namespace GppKinetic

theorem kineticSymbol_upper (lam : ℝ) :
    kineticSymbol lam ≤ Real.log (1 + |lam|) +
      (8 + Real.eulerMascheroniConstant + Real.pi / 2 + 3 * Real.log 2) := by
  unfold kineticSymbol
  have h := Complex.re_digamma_le_asymp (a := 1 / 4) (by norm_num) (lam / 2)
  rw [digamma_quarter_re]
  have hlog : Complex.DigammaGauss.logPot (lam / 2) (1 / 4 + 1 / 2) ≤ Real.log (1 + |lam|) := by
    unfold Complex.DigammaGauss.logPot
    have hpos : 0 < (1 / 4 + 1 / 2 : ℝ) ^ 2 + (lam / 2) ^ 2 := by positivity
    have hle : (1 / 4 + 1 / 2 : ℝ) ^ 2 + (lam / 2) ^ 2 ≤ (1 + |lam|) ^ 2 := by
      nlinarith [sq_abs lam, abs_nonneg lam]
    have h1 : Real.log ((1 / 4 + 1 / 2 : ℝ) ^ 2 + (lam / 2) ^ 2) ≤ Real.log ((1 + |lam|) ^ 2) :=
      Real.log_le_log hpos hle
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hmid : 0 ≤ (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + (lam / 2) ^ 2) := by positivity
  have h8 : (1 : ℝ) / (2 * (1 / 4 : ℝ) ^ 2) = 8 := by norm_num
  rw [h8] at h
  linarith

end GppKinetic

#print axioms GppKinetic.kineticSymbol_upper
