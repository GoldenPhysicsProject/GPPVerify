import GppVerify.RiemannHypothesis.HlowMinMax
import GppVerify.RiemannHypothesis.HupMinMax
import GppVerify.RiemannHypothesis.LogGrowthKinetic

/-!
# The logarithmic growth law for the min–max values of `B_{L,N}`

Let `μ_n := (mu(BNform N, ‖·‖², n)).toReal` be the R1 min–max values of the form `B_N` on the width-`L` test
domain. Then `μ_n = log n + O(log log n)` and `μ_n / log n → 1` (`GppLogWeyl.LogGrowth μ`).

This assembles, with no hypothesis, the three estimates of the note's §2:
the kinetic symbol lower bound (`kineticSymbol_lower`, through `logGrowth_of_kinetic`), the lower estimate
`hlow` (time-band Hilbert–Schmidt bound, `HlowMinMax`) and the upper estimate `hup` (disjoint bumps,
`HupMinMax`). `μ_n` is the min–max value of the form on the test-function domain (route R1); identifying
it with the eigenvalues of the closed operator is the separate R2 construction.
-/

open MeasureTheory GppMinMax GppHlow GppHup GppBump GppArithmeticReflection GppLogWeyl
open scoped ENNReal

noncomputable section

namespace GppGrowthLaw

variable {L : ℝ}

/-- The min–max values as reals. -/
def muReal (L : ℝ) (N n : ℕ) : ℝ :=
  (mu ℝ (fun g : testDomain L => GppShiftPresentation.BNform N g.1)
    (fun g : testDomain L => autocorr g.1 0) n).toReal

theorem Econst_nonneg (hL : 0 < L) (N : ℕ) : 0 ≤ Econst L N := by
  unfold Econst GppKineticUpper.A0 GppArchimedeanFloor.archimedeanFloor
  have h1 : 0 ≤ ∑ p ∈ GppShiftPresentation.primesUpTo N, Real.log p :=
    Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have h2 : 0 ≤ 2 * Real.sinh (L / 2) + L := by
    have : 0 ≤ Real.sinh (L / 2) := Real.sinh_nonneg_iff.2 (by linarith)
    linarith
  have h3 : 0 ≤ Real.log (1 + Cbump / L) :=
    Real.log_nonneg (by have h := Cbump_pos; have : 0 < Cbump / L := by positivity
                        linarith)
  have h4 : Real.log Real.pi < 8 := by
    have : Real.pi < Real.exp 8 := by
      have := Real.add_one_le_exp (8 : ℝ)
      linarith [Real.pi_lt_four]
    calc Real.log Real.pi < Real.log (Real.exp 8) := Real.log_lt_log Real.pi_pos this
      _ = 8 := Real.log_exp 8
  have h5 := Real.one_half_lt_eulerMascheroniConstant
  have h6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h7 : 0 ≤ Real.log (1 + Cbump / L) := h3
  nlinarith [Real.pi_pos]


theorem mu_ne_top (hL : 0 < L) (N n : ℕ) (hn : 1 ≤ n) :
    mu ℝ (fun g : testDomain L => GppShiftPresentation.BNform N g.1)
        (fun g : testDomain L => autocorr g.1 0) n ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hup_log L n hL hn N)

/-- **The logarithmic growth law for the R1 min–max values of `B_{L,N}`.** On the width-`L` test domain,
for every cutoff `N`, the min–max values `μ_n` satisfy `μ_n = log n + O(log log n)` and
`μ_n / log n → 1`. -/
theorem bn_logGrowth (hL : 0 < L) (N : ℕ) : LogGrowth (muReal L N) := by
  refine GppLogGrowthKinetic.logGrowth_of_kinetic (L := L) hL
    (D := -((∑ p ∈ GppShiftPresentation.primesUpTo N, Real.log p) +
      GppShiftPresentation.kappa L)) (E := Econst L N) ?_ ?_
  · intro n hn R hR
    have h := hlow hL.le N hR.le hn
    have hne := mu_ne_top hL N n hn
    have := (ENNReal.ofReal_le_iff_le_toReal hne).1 h
    unfold muReal
    linarith
  · intro n hn
    have hn1 : 1 ≤ n := by omega
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    exact ENNReal.toReal_le_of_le_ofReal (by linarith [Econst_nonneg hL N]) (hup_log L n hL hn1 N)

end GppGrowthLaw

#print axioms GppGrowthLaw.bn_logGrowth
