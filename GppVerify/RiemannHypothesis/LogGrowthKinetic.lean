import GppVerify.RiemannHypothesis.LogWeylGrowth
import GppVerify.RiemannHypothesis.KineticSymbolLogBound

/-!
# The kinetic symbol discharges the `ha` hypothesis of the log-growth deduction

`GppLogWeyl.logGrowth_of_estimates` takes, among its three inputs, a symbol `a` with
`log R − A ≤ a R` for `R ≥ 1` (hypothesis `ha`). `GppKinetic.kineticSymbol_lower` proves exactly that
for the concrete kinetic symbol `a(λ) = Re ψ(1/4 + iλ/2) − ψ(1/4)`, with the explicit constant
`A = 40/9 − 2 log 2 − γ − π/2`.

This file only wires the two: with `a := kineticSymbol`, the `ha` hypothesis is no longer an input.
What remains as hypotheses is `hlow` (the time-band Hilbert–Schmidt lower estimate with the Fourier
tail, i.e. the not-yet-assembled operator estimate) and `hup` (the sine-subspace min–max upper bound,
blocked on the min–max eigenvalue statement). **No contractivity is proved here and no zero of `ζ` is
used**; this removes one of the three analytic inputs of the log-growth law, nothing more.
-/

namespace GppLogGrowthKinetic

open GppLogWeyl GppKinetic

/-- **Log growth with the kinetic symbol's lower bound discharged.** If a sequence `μ` satisfies the
time-band lower estimate with `a = kineticSymbol` and the upper bound `μ_n ≤ log n + E`, then
`μ_n = log n + O(log log n)` and `μ_n / log n → 1`. Compared with `logGrowth_of_estimates`, the
hypothesis `ha` is gone: it is `kineticSymbol_lower`. -/
theorem logGrowth_of_kinetic {L : ℝ} (hL : 0 < L) {D E : ℝ} {μ : ℕ → ℝ}
    (hlow : ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 < R →
      kineticSymbol R * (1 - L * R / (Real.pi * n)) - D ≤ μ n)
    (hup : ∀ n : ℕ, 2 ≤ n → μ n ≤ Real.log n + E) : LogGrowth μ :=
  logGrowth_of_estimates hL hlow
    (fun R hR => kineticSymbol_lower (by linarith)) hup

end GppLogGrowthKinetic

#print axioms GppLogGrowthKinetic.logGrowth_of_kinetic
