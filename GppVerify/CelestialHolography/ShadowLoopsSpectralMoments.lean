import GppVerify.QuantumGravity.GammaModulusIdentity
import GppVerify.QuantumGravity.StefanBoltzmannFamily
import GppVerify.CelestialHolography.A2ChamberNormalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# Shadow loops, Section 9: Plancherel loop measure, OPE product, spectral moments

Formalization of Section 9 of Daniel Toupin's shadow-loops paper
(`shadow_loops_dtoupin`): the Plancherel weight `P(λ) = πλ / sinh(πλ)`, the
one-loop measure `M₁ = 1/8`, the two-loop measure `M₂ = 1/90`, the OPE
coefficient product `C_prod(λ) = π²λ² cosh(πλ) / sinh²(πλ)` at external
dimensions `Δⱼ = 1`, and the spectral moments

  `∫₀^∞ λⁿ cosh(πλ) / sinh²(πλ) dλ = 2 · n! · (1 - 2⁻ⁿ) · ζ(n) / πⁿ⁺¹`

for integers `n ≥ 2`, with `ζ(n)` in Dirichlet-series form `∑' k, 1 / kⁿ`.

Two corrections to the paper as printed, both verified numerically before
formalizing: equation (96) prints `Γ(2 + 2iλ)` where the OPE coefficient
definition gives `Γ(1 + 2iλ)`, and (97) prints `Γ(2)` where it gives `Γ(1)`
(the product (95) is nevertheless correct, since `Γ(1) = Γ(2) = 1`), and
the particular values after Theorem 9.4 drop a factor (`n = 3` gives
`21ζ(3) / (2π⁴)`, not `7ζ(3) / (2π⁴)`; the general formula (98) is correct).

Exact scope: `M₁`, the OPE/Gamma product, the series expansion of the moment
weight, and every spectral moment `n ≥ 2` are proved outright. For `M₂` this
module proves the exact reduction to the positive-chamber integral
`∫∫_{a,b>0} P(a)P(b)P(|a-b|) da db = 2π²/45`; that chamber identity (equivalently
one third of the full-plane triple integral `2π²/15`, via the sech² Fourier
transform or the Euler sum `∑ Hₙ/n³ = 5ζ(4)/4`) is the remaining analytic
obligation, named here as a hypothesis rather than asserted. From it,
`M₂ = 1/90` follows by the normalization algebra already in
`A2ChamberNormalization`.
-/

namespace GppShadowLoopsSpectral

open MeasureTheory Real Set

/-- The Plancherel weight `P(λ) = πλ / sinh(πλ)` of equation (90), reusing the
definition already in the tree. -/
noncomputable def plancherelWeight (lam : ℝ) : ℝ := GppStefanBoltzmann.P lam

/-- The OPE coefficient product `C_prod(λ)` of equation (95). -/
noncomputable def opeProduct (lam : ℝ) : ℝ :=
  π ^ 2 * lam ^ 2 * Real.cosh (π * lam) / Real.sinh (π * lam) ^ 2

/-- The MHV OPE coefficient `C_{Δ₁Δ₂Δ₃} = Γ(Δ₁)Γ(Δ₂)Γ(Δ₃) / Γ(Δ₁+Δ₂+Δ₃-2)`. -/
noncomputable def opeCoeff (a b c : ℂ) : ℂ :=
  Complex.Gamma a * Complex.Gamma b * Complex.Gamma c /
    Complex.Gamma (a + b + c - 2)

/-- The `n`-th spectral moment of the OPE weight, Theorem 9.4. -/
noncomputable def spectralMoment (n : ℕ) : ℝ :=
  ∫ lam in Ioi (0 : ℝ), lam ^ n * (Real.cosh (π * lam) / Real.sinh (π * lam) ^ 2)

/-- The one-loop Plancherel measure `M₁` of equation (91) at `L = 1`. -/
noncomputable def loopMeasureOne : ℝ :=
  ∫ lam in Ioi (0 : ℝ), plancherelWeight lam / (2 * π)

/-- The two-loop Plancherel measure `M₂` of equation (94). -/
noncomputable def loopMeasureTwo : ℝ :=
  (∫ a in Ioi (0 : ℝ), ∫ b in Ioi (0 : ℝ),
    plancherelWeight a * plancherelWeight b * plancherelWeight |a - b|) / (2 * π) ^ 2

/-- `ζ(n)` in Dirichlet-series form, matching `SinhZetaBridge`. -/
noncomputable def zetaNat (n : ℕ) : ℝ := ∑' k : ℕ, 1 / (k : ℝ) ^ (n : ℝ)

/-- The Plancherel weight is positive on the principal-series half-line. -/
theorem plancherelWeight_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < plancherelWeight lam := by
  unfold plancherelWeight GppStefanBoltzmann.P
  apply div_pos (mul_pos Real.pi_pos hlam)
  exact Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hlam)

/-- **Gamma realization of the Plancherel weight** (equation (97)):
`Γ(1+iλ)Γ(1-iλ) = P(λ)` for `λ ≠ 0`. -/
theorem gamma_product_eq_plancherelWeight {lam : ℝ} (hlam : lam ≠ 0) :
    Complex.Gamma (1 + (lam : ℂ) * Complex.I) *
        Complex.Gamma (1 - (lam : ℂ) * Complex.I) =
      ((plancherelWeight lam : ℝ) : ℂ) :=
  GppGammaModulus.gamma_one_add_mul_gamma_one_sub lam hlam

/-- **OPE coefficient reduction** (Theorem 9.3): at external dimensions
`Δⱼ = 1` and internal dimension `Δ = 1 + iλ`, the product of the four
three-point OPE coefficients is `C_prod(λ) = π²λ² cosh(πλ) / sinh²(πλ)`.
The proof is the Gamma-modulus identity at `λ` and at `2λ`:
the product collapses to `P(λ)³ / P(2λ)`. -/
theorem opeCoeff_product_eq_opeProduct {lam : ℝ} (hlam : lam ≠ 0) :
    opeCoeff 1 1 (1 + (lam : ℂ) * Complex.I) *
        opeCoeff (1 + (lam : ℂ) * Complex.I) 1 (1 + (lam : ℂ) * Complex.I) *
        opeCoeff (1 + (lam : ℂ) * Complex.I) 1 (1 - (lam : ℂ) * Complex.I) *
        opeCoeff (1 - (lam : ℂ) * Complex.I) 1 (1 - (lam : ℂ) * Complex.I) =
      ((opeProduct lam : ℝ) : ℂ) := by
  have hP : plancherelWeight lam ≠ 0 := by
    unfold plancherelWeight GppStefanBoltzmann.P
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hlam)
      (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hlam))
  have hP2 : plancherelWeight (2 * lam) ≠ 0 := by
    unfold plancherelWeight GppStefanBoltzmann.P
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero hlam))
      (Real.sinh_ne_zero.mpr
        (mul_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero hlam)))
  have hgamma := gamma_product_eq_plancherelWeight hlam
  have hgamma2 := gamma_product_eq_plancherelWeight (mul_ne_zero two_ne_zero hlam)
  -- Γ(1+iλ) ≠ 0, since its product with Γ(1-iλ) is the nonzero P(λ).
  have hG : Complex.Gamma (1 + (lam : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hgamma
    exact hP (by exact_mod_cast hgamma.symm)
  have hG2 : Complex.Gamma (1 + (2 * lam : ℝ) * Complex.I) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hgamma2
    exact hP2 (by exact_mod_cast hgamma2.symm)
  have hG2' : Complex.Gamma (1 - (2 * lam : ℝ) * Complex.I) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hgamma2
    exact hP2 (by exact_mod_cast hgamma2.symm)
  -- Each coefficient in Gamma form.
  have hc1 : opeCoeff 1 1 (1 + (lam : ℂ) * Complex.I) = 1 := by
    unfold opeCoeff
    rw [Complex.Gamma_one]
    have harg : (1 : ℂ) + 1 + (1 + (lam : ℂ) * Complex.I) - 2 =
        1 + (lam : ℂ) * Complex.I := by ring
    rw [harg]
    field_simp
  have hc2 : opeCoeff (1 + (lam : ℂ) * Complex.I) 1 (1 + (lam : ℂ) * Complex.I) =
      Complex.Gamma (1 + (lam : ℂ) * Complex.I) ^ 2 /
        Complex.Gamma (1 + ((2 * lam : ℝ) : ℂ) * Complex.I) := by
    unfold opeCoeff
    rw [Complex.Gamma_one]
    congr 1
    · rw [pow_two]; ring
    · congr 1
      push_cast
      ring
  have hc3 : opeCoeff (1 + (lam : ℂ) * Complex.I) 1 (1 - (lam : ℂ) * Complex.I) =
      ((plancherelWeight lam : ℝ) : ℂ) := by
    unfold opeCoeff
    rw [Complex.Gamma_one]
    have harg : (1 + (lam : ℂ) * Complex.I) + 1 + (1 - (lam : ℂ) * Complex.I) - 2 =
        (1 : ℂ) := by ring
    rw [harg, Complex.Gamma_one]
    simp only [mul_one, div_one]
    exact hgamma
  have hc4 : opeCoeff (1 - (lam : ℂ) * Complex.I) 1 (1 - (lam : ℂ) * Complex.I) =
      Complex.Gamma (1 - (lam : ℂ) * Complex.I) ^ 2 /
        Complex.Gamma (1 - ((2 * lam : ℝ) : ℂ) * Complex.I) := by
    unfold opeCoeff
    rw [Complex.Gamma_one]
    congr 1
    · rw [pow_two]; ring
    · congr 1
      push_cast
      ring
  rw [hc1, hc2, hc3, hc4, one_mul]
  -- The product is P(λ)³ / P(2λ) as a complex number.
  have hprod : (Complex.Gamma (1 + (lam : ℂ) * Complex.I) ^ 2 /
        Complex.Gamma (1 + ((2 * lam : ℝ) : ℂ) * Complex.I)) *
      ((plancherelWeight lam : ℝ) : ℂ) *
      (Complex.Gamma (1 - (lam : ℂ) * Complex.I) ^ 2 /
        Complex.Gamma (1 - ((2 * lam : ℝ) : ℂ) * Complex.I)) =
      ((plancherelWeight lam ^ 3 / plancherelWeight (2 * lam) : ℝ) : ℂ) := by
    have hnum : Complex.Gamma (1 + (lam : ℂ) * Complex.I) ^ 2 *
        Complex.Gamma (1 - (lam : ℂ) * Complex.I) ^ 2 =
        ((plancherelWeight lam ^ 2 : ℝ) : ℂ) := by
      have h := congrArg (fun z : ℂ => z ^ 2) hgamma
      rw [mul_pow] at h
      push_cast at h ⊢
      exact h
    have hden : Complex.Gamma (1 + ((2 * lam : ℝ) : ℂ) * Complex.I) *
        Complex.Gamma (1 - ((2 * lam : ℝ) : ℂ) * Complex.I) =
        ((plancherelWeight (2 * lam) : ℝ) : ℂ) := hgamma2
    rw [div_mul_eq_mul_div, div_mul_div_comm]
    rw [show (Complex.Gamma (1 + (lam : ℂ) * Complex.I) ^ 2 *
          ((plancherelWeight lam : ℝ) : ℂ) *
          Complex.Gamma (1 - (lam : ℂ) * Complex.I) ^ 2) =
        ((plancherelWeight lam ^ 2 : ℝ) : ℂ) * ((plancherelWeight lam : ℝ) : ℂ) by
      rw [← hnum]; ring]
    rw [hden]
    push_cast
    field_simp
  rw [hprod]
  congr 1
  -- Real algebra: P(λ)³ / P(2λ) = π²λ² cosh(πλ) / sinh²(πλ).
  unfold plancherelWeight GppStefanBoltzmann.P opeProduct
  have hsinh : Real.sinh (π * lam) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hlam)
  have hsinh2 : Real.sinh (π * (2 * lam)) ≠ 0 :=
    Real.sinh_ne_zero.mpr
      (mul_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero hlam))
  have htwo : Real.sinh (π * (2 * lam)) =
      2 * Real.sinh (π * lam) * Real.cosh (π * lam) := by
    rw [show π * (2 * lam) = 2 * (π * lam) by ring, Real.sinh_two_mul]
  rw [htwo]
  field_simp

/-- **Series expansion of the moment weight** (the expansion used in the proof
of Theorem 9.4): for `λ > 0`,
`cosh(πλ) / sinh²(πλ) = 2 ∑' k, (2k+1) e^{-(2k+1)πλ}`. -/
theorem cosh_div_sinh_sq_eq_tsum {lam : ℝ} (hlam : 0 < lam) :
    Real.cosh (π * lam) / Real.sinh (π * lam) ^ 2 =
      2 * ∑' k : ℕ, (2 * (k : ℝ) + 1) * Real.exp (-(2 * (k : ℝ) + 1) * (π * lam)) := by
  set y : ℝ := π * lam with hy
  have hypos : 0 < y := mul_pos Real.pi_pos hlam
  set q : ℝ := Real.exp (-(2 * y)) with hq
  have hqpos : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ k : ℕ, (2 * (k : ℝ) + 1) * Real.exp (-(2 * (k : ℝ) + 1) * y) =
      Real.exp (-y) * ((2 * (k : ℝ) + 1) * q ^ k) := by
    intro k
    have hqk : q ^ k = Real.exp (-(2 * (k : ℝ)) * y) := by
      rw [hq, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hexp : Real.exp (-(2 * (k : ℝ) + 1) * y) =
        Real.exp (-y) * q ^ k := by
      rw [hqk, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [tsum_congr hterm, tsum_mul_left]
  have hsum : ∑' k : ℕ, (2 * (k : ℝ) + 1) * q ^ k = (1 + q) / (1 - q) ^ 2 := by
    have hnorm : ‖q‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hqpos]; exact hq1
    have h1 := tsum_coe_mul_geometric_of_norm_lt_one hnorm
    have h2 : Summable (fun k : ℕ => (k : ℝ) * q ^ k) :=
      by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have h3 : Summable (fun k : ℕ => q ^ k) :=
      summable_geometric_of_lt_one hqpos.le hq1
    have hsplit : (∑' k : ℕ, (2 * (k : ℝ) + 1) * q ^ k) =
        2 * (∑' k : ℕ, (k : ℝ) * q ^ k) + ∑' k : ℕ, q ^ k := by
      rw [← tsum_mul_left, ← Summable.tsum_add (h2.mul_left 2) h3]
      refine tsum_congr fun k => by ring
    rw [hsplit, h1, tsum_geometric_of_lt_one hqpos.le hq1]
    have hqne : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq1)
    field_simp
    ring
  rw [hsum]
  -- cosh y / sinh² y = 2 e^{-y} (1 + e^{-2y}) / (1 - e^{-2y})².
  have hexp : Real.exp y ≠ 0 := Real.exp_ne_zero y
  have hgt : (1 : ℝ) < Real.exp y := Real.one_lt_exp_iff.mpr hypos
  have hXX : Real.exp y * Real.exp y - 1 ≠ 0 := by nlinarith
  have hXX' : 1 - Real.exp y * Real.exp y ≠ 0 := by nlinarith
  rw [Real.cosh_eq, Real.sinh_eq, hq,
    show -(2 * y) = -y + -y by ring, Real.exp_add, Real.exp_neg]
  field_simp

/-- Term integral for the spectral moment series:
`∫₀^∞ λⁿ e^{-(2k+1)πλ} dλ = n! / ((2k+1)π)ⁿ⁺¹`. -/
theorem integral_pow_mul_exp_neg_odd_pi (n k : ℕ) :
    ∫ lam in Ioi (0 : ℝ), lam ^ n * Real.exp (-(2 * (k : ℝ) + 1) * (π * lam)) =
      (Nat.factorial n : ℝ) / ((2 * (k : ℝ) + 1) * π) ^ (n + 1) := by
  have hb : (0 : ℝ) < (2 * (k : ℝ) + 1) * π := by positivity
  have key := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (n : ℝ))
    (b := (2 * (k : ℝ) + 1) * π) one_pos (by have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) hb
  rw [show (-((n : ℝ) + 1) / 1 : ℝ) = -((n : ℝ) + 1) by ring,
    show (((n : ℝ) + 1) / 1 : ℝ) = (n : ℝ) + 1 by ring,
    Real.rpow_neg hb.le] at key
  simp_rw [Real.rpow_one] at key
  have hcongr : ∫ lam in Ioi (0 : ℝ),
        lam ^ n * Real.exp (-(2 * (k : ℝ) + 1) * (π * lam)) =
      ∫ lam in Ioi (0 : ℝ),
        lam ^ (n : ℝ) * Real.exp (-((2 * (k : ℝ) + 1) * π) * lam) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam => ?_
    rw [Real.rpow_natCast]
    congr 1
    congr 1
    ring
  rw [hcongr, key]
  have hgamma : Real.Gamma ((n : ℝ) + 1) = (Nat.factorial n : ℝ) := by
    rw [show ((n : ℝ) + 1) = ((n : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  rw [hgamma]
  have hpow : ((2 * (k : ℝ) + 1) * π) ^ ((n : ℝ) + 1) =
      ((2 * (k : ℝ) + 1) * π) ^ (n + 1) := by
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hpow]
  ring

/-- Each term of the spectral moment series is integrable on `(0, ∞)`,
dominated by a constant multiple of the Euler Gamma integrand. -/
theorem integrableOn_moment_term (n k : ℕ) :
    IntegrableOn
      (fun lam : ℝ => 2 * ((2 * (k : ℝ) + 1) *
        (lam ^ n * Real.exp (-(2 * (k : ℝ) + 1) * (π * lam)))))
      (Ioi (0 : ℝ)) := by
  have hg : IntegrableOn
      (fun lam : ℝ => (2 * (2 * (k : ℝ) + 1)) * (Real.exp (-lam) * lam ^ (n : ℝ)))
      (Ioi (0 : ℝ)) := by
    have h := (Real.GammaIntegral_convergent
      (s := (n : ℝ) + 1) (by positivity)).const_mul (2 * (2 * (k : ℝ) + 1))
    refine IntegrableOn.congr_fun h (fun lam _ => ?_) measurableSet_Ioi
    simp
  refine hg.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    fun_prop
  · rw [ae_restrict_iff' measurableSet_Ioi]
    apply Filter.Eventually.of_forall
    intro lam hlam
    have hlam' : (0 : ℝ) < lam := hlam
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hcoeff : (0 : ℝ) ≤ 2 * (2 * (k : ℝ) + 1) := by positivity
    have hexp : Real.exp (-(2 * (k : ℝ) + 1) * (π * lam)) ≤ Real.exp (-lam) := by
      apply Real.exp_le_exp.mpr
      have hpi : (1 : ℝ) ≤ π := by
        have hsin := Real.sin_le (show (0 : ℝ) ≤ π / 2 by positivity)
        rw [Real.sin_pi_div_two] at hsin
        linarith [Real.pi_pos]
      nlinarith [mul_nonneg hk hlam'.le, hlam'.le]
    have hnonneg : (0 : ℝ) ≤ 2 * ((2 * (k : ℝ) + 1) *
        (lam ^ n * Real.exp (-(2 * (k : ℝ) + 1) * (π * lam)))) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hpow : lam ^ n = lam ^ (n : ℝ) := by rw [Real.rpow_natCast]
    calc 2 * ((2 * (k : ℝ) + 1) *
          (lam ^ n * Real.exp (-(2 * (k : ℝ) + 1) * (π * lam))))
        = (2 * (2 * (k : ℝ) + 1)) *
            (Real.exp (-(2 * (k : ℝ) + 1) * (π * lam)) * lam ^ (n : ℝ)) := by
          rw [hpow]; ring
      _ ≤ (2 * (2 * (k : ℝ) + 1)) * (Real.exp (-lam) * lam ^ (n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hlam'.le _)) hcoeff

/-- **Spectral moments are zeta values** (Theorem 9.4, equation (98)):
for integers `n ≥ 2`,
`∫₀^∞ λⁿ cosh(πλ)/sinh²(πλ) dλ = 2 · n! · (1 - 2⁻ⁿ) · ζ(n) / πⁿ⁺¹`. -/
theorem spectralMoment_eq {n : ℕ} (hn : 2 ≤ n) :
    spectralMoment n =
      2 * (Nat.factorial n : ℝ) * (1 - 2 ^ (-(n : ℝ))) * zetaNat n / π ^ (n + 1) := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  -- Termwise integration of the series expansion.
  have hterm_int : ∀ k : ℕ,
      ∫ lam in Ioi (0 : ℝ), 2 * ((2 * (k : ℝ) + 1) *
          (lam ^ n * Real.exp (-(2 * (k : ℝ) + 1) * (π * lam)))) =
        2 * (Nat.factorial n : ℝ) / π ^ (n + 1) * (1 / (2 * (k : ℝ) + 1) ^ (n : ℝ)) := by
    intro k
    have hk : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    rw [show (∫ lam in Ioi (0 : ℝ), 2 * ((2 * (k : ℝ) + 1) *
          (lam ^ n * Real.exp (-(2 * (k : ℝ) + 1) * (π * lam))))) =
        ∫ lam in Ioi (0 : ℝ), (2 * (2 * (k : ℝ) + 1)) *
          (lam ^ n * Real.exp (-(2 * (k : ℝ) + 1) * (π * lam))) from
      setIntegral_congr_fun measurableSet_Ioi fun lam _ => by ring,
      integral_const_mul]
    rw [integral_pow_mul_exp_neg_odd_pi n k]
    have hpow : ((2 * (k : ℝ) + 1) * π) ^ (n + 1) =
        (2 * (k : ℝ) + 1) ^ (n + 1) * π ^ (n + 1) := mul_pow _ _ _
    rw [hpow]
    have hodd : (2 * (k : ℝ) + 1) ^ (n + 1) =
        (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ (n : ℝ) := by
      rw [show ((n : ℝ)) = ((n : ℕ) : ℝ) by norm_cast, Real.rpow_natCast,
        pow_succ]
      ring
    rw [hodd]
    field_simp
  have hnorm : ∀ k : ℕ,
      (∫ lam in Ioi (0 : ℝ), ‖2 * ((2 * (k : ℝ) + 1) *
          (lam ^ n * Real.exp (-(2 * (k : ℝ) + 1) * (π * lam))))‖) =
        2 * (Nat.factorial n : ℝ) / π ^ (n + 1) * (1 / (2 * (k : ℝ) + 1) ^ (n : ℝ)) := by
    intro k
    rw [← hterm_int k]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam => ?_
    have hnonneg : (0 : ℝ) ≤ 2 * ((2 * (k : ℝ) + 1) *
        (lam ^ n * Real.exp (-(2 * (k : ℝ) + 1) * (π * lam)))) := by
      have : (0 : ℝ) ≤ lam := le_of_lt hlam
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hsum_norm : Summable fun k : ℕ =>
      ∫ lam in Ioi (0 : ℝ), ‖2 * ((2 * (k : ℝ) + 1) *
        (lam ^ n * Real.exp (-(2 * (k : ℝ) + 1) * (π * lam))))‖ := by
    simp_rw [hnorm]
    apply Summable.mul_left
    have hζ : Summable (fun m : ℕ => 1 / (m : ℝ) ^ (n : ℝ)) :=
      summable_one_div_nat_rpow.mpr hnR
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) :=
      (add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ))
    have ho := hζ.comp_injective hinj
    refine ho.congr fun k => ?_
    show 1 / ((2 * k + 1 : ℕ) : ℝ) ^ (n : ℝ) = 1 / (2 * (k : ℝ) + 1) ^ (n : ℝ)
    congr 2
    push_cast
    ring
  have hswap := integral_tsum_of_summable_integral_norm
    (fun k => integrableOn_moment_term n k) hsum_norm
  unfold spectralMoment
  have hpt : ∀ lam : ℝ, lam ∈ Ioi (0 : ℝ) →
      lam ^ n * (Real.cosh (π * lam) / Real.sinh (π * lam) ^ 2) =
        ∑' k : ℕ, 2 * ((2 * (k : ℝ) + 1) *
          (lam ^ n * Real.exp (-(2 * (k : ℝ) + 1) * (π * lam)))) := by
    intro lam hlam
    rw [cosh_div_sinh_sq_eq_tsum hlam, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun k => by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, ← hswap]
  simp_rw [hterm_int]
  rw [tsum_mul_left, GppZetaBridge.tsum_odd_inv_rpow hnR]
  unfold zetaNat
  field_simp

/-- The `n = 3` spectral moment: `21ζ(3) / (2π⁴)`. (The paper's printed
particular value `7ζ(3) / (2π⁴)` drops a factor of `3`; the general formula
(98) gives this value, confirmed numerically.) -/
theorem spectralMoment_three :
    spectralMoment 3 = 21 * zetaNat 3 / (2 * π ^ 4) := by
  rw [spectralMoment_eq (by norm_num)]
  norm_num [Nat.factorial]
  ring

/-- **One-loop measure** (Theorem 9.1, `L = 1`): `M₁ = 1/8`. -/
theorem loopMeasureOne_eq : loopMeasureOne = 1 / 8 := by
  have h := GppStefanBoltzmann.m_one_eq
  have h2 : loopMeasureOne =
      (1 / (2 * π)) * ∫ lam in Ioi (0 : ℝ),
        lam ^ ((1 : ℝ) - 1) * plancherelWeight lam := by
    simp only [loopMeasureOne, sub_self, Real.rpow_zero, one_mul]
    rw [integral_div]
    ring
  rw [h2]
  exact h

/-- **Two-loop measure, exact reduction** (Theorem 9.1, `L = 2`): if the
positive-chamber triple integral is `2π²/45` — one third of the full-plane
value `2π²/15` — then `M₂ = 1/90`. The chamber identity is the remaining
analytic obligation (sech² Fourier transform, or the Euler sum
`∑ Hₙ/n³ = 5ζ(4)/4`); it is a named hypothesis here, not an assertion. -/
theorem loopMeasureTwo_eq_of_chamber
    (hchamber : (∫ a in Ioi (0 : ℝ), ∫ b in Ioi (0 : ℝ),
        plancherelWeight a * plancherelWeight b *
          plancherelWeight |a - b|) = 2 * π ^ 2 / 45) :
    loopMeasureTwo = 1 / 90 := by
  unfold loopMeasureTwo
  rw [hchamber]
  exact GppA2ChamberNormalization.normalized_two_loop_value

end GppShadowLoopsSpectral

#print axioms GppShadowLoopsSpectral.plancherelWeight_pos
#print axioms GppShadowLoopsSpectral.gamma_product_eq_plancherelWeight
#print axioms GppShadowLoopsSpectral.opeCoeff_product_eq_opeProduct
#print axioms GppShadowLoopsSpectral.cosh_div_sinh_sq_eq_tsum
#print axioms GppShadowLoopsSpectral.integral_pow_mul_exp_neg_odd_pi
#print axioms GppShadowLoopsSpectral.integrableOn_moment_term
#print axioms GppShadowLoopsSpectral.spectralMoment_eq
#print axioms GppShadowLoopsSpectral.spectralMoment_three
#print axioms GppShadowLoopsSpectral.loopMeasureOne_eq
#print axioms GppShadowLoopsSpectral.loopMeasureTwo_eq_of_chamber
