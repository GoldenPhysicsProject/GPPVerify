import GppVerify.RiemannHypothesis.FinitePlacePhaseTransport
import GppVerify.RiemannHypothesis.LocalTateEvaluations

/-!
# Local scalar compression: three normalizations, kept apart

For an integer `p ≥ 2` this file defines three local scalars and proves the
exact ratios between them. The three normalizations are distinct objects and
the statements below carry the converting factors explicitly:

* `sphericalScalar p T = ζ_p(2iT) / ζ_p(1 + 2iT)`, the Gindikin–Karpelevich
  scalar `c_p(T)` of the spherical compression, where
  `ζ_p(s) = (1 - p^{-s})⁻¹` is `localFactor p s`. On `Re s > 0`,
  `localFactor p s` equals the tree's `LocalTate.Finite.localZetaPrime p s`
  (`localFactor_eq_localZetaPrime`); the closed form is the value used at the
  boundary arguments `2iT` and `-iτ` below.
* `tateGamma p s = ζ_p(1 - s) / ζ_p(s)`, the Tate gamma factor in the tree's
  local functional-equation convention.
* `GppFinitePlacePhase.placeFactor p τ =
  (1 - p^{-(1 + iτ)}) / (1 - p^{-(1 - iτ)})`, the edge-normalized phase of
  `FinitePlacePhaseTransport`, with `‖placeFactor p τ‖ = 1` under `2 ≤ p`
  (`norm_placeFactor`). This is a third normalization: the half-density phase
  at `Re s = 1/2` in `PrimeScatteringPhase` is
  `(1 - p^{-(1/2 - iT)}) / (1 - p^{-(1/2 + iT)})`, a different ratio.

Results proved here, under the hypotheses named in each statement:

* `placeFactor_div_sphericalScalar`: for `2 ≤ p` and `1 - p^{-2iT} ≠ 0`,
  `placeFactor p (2T) / sphericalScalar p T =
  (1 - p^{-2iT}) / (1 - p^{-1 + 2iT})`.
* `placeFactor_div_tateGamma`: for `2 ≤ p` and `1 - p^{iτ} ≠ 0`,
  `placeFactor p τ / tateGamma p (1 + iτ) =
  (1 - p^{iτ}) / (1 - p^{-1 + iτ})`.
* `sphericalScalar_two_witness`: at `p = 2` and `T = π / (2 log 2)`,
  `sphericalScalar 2 T = 3 / 4`, so `‖sphericalScalar 2 T‖ = 3 / 4 ≠ 1`
  (`norm_sphericalScalar_two_witness`): the spherical scalar at that point
  has norm `3 / 4`, while the edge phase has norm `1` at every height.
-/

open Complex

namespace GppLocalScalarCompression

/-- The closed-form local factor `ζ_p(s) = (1 - p^{-s})⁻¹`. On `Re s > 0` it
equals `LocalTate.Finite.localZetaPrime p s` for prime `p`
(`localFactor_eq_localZetaPrime`). -/
noncomputable def localFactor (p : ℕ) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-s))⁻¹

/-- The spherical (Gindikin–Karpelevich) scalar
`c_p(T) = ζ_p(2iT) / ζ_p(1 + 2iT)`. -/
noncomputable def sphericalScalar (p : ℕ) (T : ℝ) : ℂ :=
  localFactor p (2 * Complex.I * (T : ℂ)) /
    localFactor p (1 + 2 * Complex.I * (T : ℂ))

/-- The Tate gamma factor `γ_p(s) = ζ_p(1 - s) / ζ_p(s)` in the tree's local
functional-equation convention. -/
noncomputable def tateGamma (p : ℕ) (s : ℂ) : ℂ :=
  localFactor p (1 - s) / localFactor p s

/-- On `Re s > 0`, the closed form is the tree's local zeta series. -/
theorem localFactor_eq_localZetaPrime (p : ℕ) [Fact p.Prime] {s : ℂ}
    (hs : 0 < s.re) :
    localFactor p s = LocalTate.Finite.localZetaPrime p s := by
  rw [localFactor, LocalTate.Finite.finite_evaluation p hs]

/-- `(p : ℂ) ^ w = exp (w * log p)` for `0 < p`. -/
theorem natCast_cpow_eq_exp {p : ℕ} (hp : 0 < p) (w : ℂ) :
    (p : ℂ) ^ w = Complex.exp (w * ((Real.log (p : ℝ) : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne' : (p : ℂ) ≠ 0)]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by exact_mod_cast hp.le : (0 : ℝ) ≤ p)]
  ring

/-- The edge phase of `FinitePlacePhaseTransport` in `localFactor` form:
`placeFactor p τ = ζ_p(1 - iτ) / ζ_p(1 + iτ)`. -/
theorem placeFactor_eq_localFactor_div {p : ℕ} (hp : 0 < p) (τ : ℝ) :
    GppFinitePlacePhase.placeFactor p τ =
      localFactor p (1 - Complex.I * (τ : ℂ)) /
        localFactor p (1 + Complex.I * (τ : ℂ)) := by
  rw [GppFinitePlacePhase.placeFactor, localFactor, localFactor, inv_div_inv,
    natCast_cpow_eq_exp hp, natCast_cpow_eq_exp hp]

/-- The edge phase has norm `1` at every height, under `2 ≤ p`: the singleton
case of `GppFinitePlacePhase.norm_uS`. -/
theorem norm_placeFactor {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    ‖GppFinitePlacePhase.placeFactor p τ‖ = 1 := by
  have h := GppFinitePlacePhase.norm_uS (S := {p})
    (fun q hq => by rw [Finset.mem_singleton] at hq; subst hq; exact hp) τ
  simpa [GppFinitePlacePhase.uS] using h

/-- `1 - p^{-s} ≠ 0` when `Re s = 1` and `2 ≤ p`: the subtracted term has
norm `p⁻¹ < 1`. -/
theorem one_sub_cpow_ne_zero_of_re_eq_one {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (hs : s.re = 1) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ)⁻¹ := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < p)]
    simp [hs, Real.rpow_neg_one]
  rw [h1, norm_one] at hnorm
  have : (p : ℝ)⁻¹ < 1 := by
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast (by omega : 1 < p)
  linarith

/-- The spherical scalar in closed form:
`c_p(T) = (1 - p^{-(1 + 2iT)}) / (1 - p^{-2iT})`. -/
theorem sphericalScalar_eq {p : ℕ} (_hp : 2 ≤ p) (T : ℝ) :
    sphericalScalar p T =
      (1 - (p : ℂ) ^ (-(1 + 2 * Complex.I * (T : ℂ)))) /
        (1 - (p : ℂ) ^ (-(2 * Complex.I * (T : ℂ)))) := by
  rw [sphericalScalar, localFactor, localFactor, inv_div_inv]

/-- The Tate gamma factor at `1 + iτ` in closed form:
`γ_p(1 + iτ) = (1 - p^{-(1 + iτ)}) / (1 - p^{iτ})`. -/
theorem tateGamma_one_add_eq {p : ℕ} (_hp : 2 ≤ p) (τ : ℝ) :
    tateGamma p (1 + Complex.I * (τ : ℂ)) =
      (1 - (p : ℂ) ^ (-(1 + Complex.I * (τ : ℂ)))) /
        (1 - (p : ℂ) ^ (Complex.I * (τ : ℂ))) := by
  have h1 : (1 : ℂ) - (1 + Complex.I * (τ : ℂ)) = -(Complex.I * (τ : ℂ)) := by ring
  rw [tateGamma, h1, localFactor, localFactor, inv_div_inv]
  congr 2
  congr 2
  ring

/-- The edge phase in closed form:
`placeFactor p τ = (1 - p^{-(1 + iτ)}) / (1 - p^{-(1 - iτ)})`. -/
theorem placeFactor_eq {p : ℕ} (_hp : 2 ≤ p) (τ : ℝ) :
    GppFinitePlacePhase.placeFactor p τ =
      (1 - (p : ℂ) ^ (-(1 + Complex.I * (τ : ℂ)))) /
        (1 - (p : ℂ) ^ (-(1 - Complex.I * (τ : ℂ)))) := by
  rw [placeFactor_eq_localFactor_div (by omega) τ, localFactor, localFactor, inv_div_inv]

/-- **Edge phase over spherical scalar.** For `2 ≤ p` and `1 - p^{-2iT} ≠ 0`,
`placeFactor p (2T) / c_p(T) = (1 - p^{-2iT}) / (1 - p^{-1 + 2iT})`: the
converting factor between the edge normalization and the spherical
normalization, carried explicitly. -/
theorem placeFactor_div_sphericalScalar {p : ℕ} (hp : 2 ≤ p) (T : ℝ)
    (hT : 1 - (p : ℂ) ^ (-(2 * Complex.I * (T : ℂ))) ≠ 0) :
    GppFinitePlacePhase.placeFactor p (2 * T) / sphericalScalar p T =
      (1 - (p : ℂ) ^ (-(2 * Complex.I * (T : ℂ)))) /
        (1 - (p : ℂ) ^ (-1 + 2 * Complex.I * (T : ℂ))) := by
  have hA : (1 : ℂ) - (p : ℂ) ^ (-(1 + 2 * Complex.I * (T : ℂ))) ≠ 0 :=
    one_sub_cpow_ne_zero_of_re_eq_one hp (by simp)
  have hC : (1 : ℂ) - (p : ℂ) ^ (-(1 - 2 * Complex.I * (T : ℂ))) ≠ 0 :=
    one_sub_cpow_ne_zero_of_re_eq_one hp (by simp)
  have hplace : GppFinitePlacePhase.placeFactor p (2 * T) =
      (1 - (p : ℂ) ^ (-(1 + 2 * Complex.I * (T : ℂ)))) /
        (1 - (p : ℂ) ^ (-(1 - 2 * Complex.I * (T : ℂ)))) := by
    have h := placeFactor_eq hp (2 * T)
    convert h using 3 <;> push_cast <;> ring
  rw [hplace, sphericalScalar_eq hp T]
  have hexp : (-1 : ℂ) + 2 * Complex.I * (T : ℂ) =
      -(1 - 2 * Complex.I * (T : ℂ)) := by ring
  rw [hexp]
  field_simp

/-- **Edge phase over Tate gamma.** For `2 ≤ p` and `1 - p^{iτ} ≠ 0`,
`placeFactor p τ / γ_p(1 + iτ) = (1 - p^{iτ}) / (1 - p^{-1 + iτ})`: the
converting factor between the edge normalization and the Tate gamma
normalization, carried explicitly. -/
theorem placeFactor_div_tateGamma {p : ℕ} (hp : 2 ≤ p) (τ : ℝ)
    (hτ : 1 - (p : ℂ) ^ (Complex.I * (τ : ℂ)) ≠ 0) :
    GppFinitePlacePhase.placeFactor p τ /
        tateGamma p (1 + Complex.I * (τ : ℂ)) =
      (1 - (p : ℂ) ^ (Complex.I * (τ : ℂ))) /
        (1 - (p : ℂ) ^ (-1 + Complex.I * (τ : ℂ))) := by
  have hA : (1 : ℂ) - (p : ℂ) ^ (-(1 + Complex.I * (τ : ℂ))) ≠ 0 :=
    one_sub_cpow_ne_zero_of_re_eq_one hp (by simp)
  have hC : (1 : ℂ) - (p : ℂ) ^ (-(1 - Complex.I * (τ : ℂ))) ≠ 0 :=
    one_sub_cpow_ne_zero_of_re_eq_one hp (by simp)
  rw [placeFactor_eq hp τ, tateGamma_one_add_eq hp τ]
  have hexp : (-1 : ℂ) + Complex.I * (τ : ℂ) =
      -(1 - Complex.I * (τ : ℂ)) := by ring
  rw [hexp]
  field_simp

/-- **Non-unimodularity witness for the spherical scalar.** At `p = 2` and
`T = π / (2 log 2)`, `c_2(T) = 3 / 4` exactly. -/
theorem sphericalScalar_two_witness :
    sphericalScalar 2 (Real.pi / (2 * Real.log 2)) = 3 / 4 := by
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hT : ((2 : ℕ) : ℂ) ^ (-(2 * Complex.I * ((Real.pi / (2 * Real.log 2) : ℝ) : ℂ))) = -1 := by
    rw [natCast_cpow_eq_exp (by norm_num : 0 < 2)]
    have hexp : -(2 * Complex.I * ((Real.pi / (2 * Real.log 2) : ℝ) : ℂ)) *
        ((Real.log ((2 : ℕ) : ℝ) : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp
      rw [div_self (by exact_mod_cast hlog.ne' : ((Real.log 2 : ℝ) : ℂ) ≠ 0)]
    rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hA : ((2 : ℕ) : ℂ) ^ (-(1 + 2 * Complex.I * ((Real.pi / (2 * Real.log 2) : ℝ) : ℂ))) =
      -1 / 2 := by
    have hsplit : -(1 + 2 * Complex.I * ((Real.pi / (2 * Real.log 2) : ℝ) : ℂ)) =
        (-1 : ℂ) + (-(2 * Complex.I * ((Real.pi / (2 * Real.log 2) : ℝ) : ℂ))) := by
      ring
    rw [hsplit, Complex.cpow_add _ _ (by norm_num : ((2 : ℕ) : ℂ) ≠ 0), hT]
    norm_num [Complex.cpow_neg_one]
  rw [sphericalScalar_eq (by norm_num) _, hA, hT]
  norm_num

/-- At the witness point the spherical scalar has norm `3 / 4`, hence norm
different from `1`, while `norm_placeFactor` gives the edge phase norm `1`
at every height. -/
theorem norm_sphericalScalar_two_witness :
    ‖sphericalScalar 2 (Real.pi / (2 * Real.log 2))‖ = 3 / 4 ∧
      ‖sphericalScalar 2 (Real.pi / (2 * Real.log 2))‖ ≠ 1 := by
  rw [sphericalScalar_two_witness]
  norm_num

end GppLocalScalarCompression

#print axioms GppLocalScalarCompression.localFactor_eq_localZetaPrime
#print axioms GppLocalScalarCompression.placeFactor_div_sphericalScalar
#print axioms GppLocalScalarCompression.placeFactor_div_tateGamma
#print axioms GppLocalScalarCompression.norm_sphericalScalar_two_witness
