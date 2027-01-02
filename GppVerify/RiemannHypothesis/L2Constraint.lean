import GppVerify.RiemannHypothesis.IdeleQ
import GppVerify.RiemannHypothesis.HaarMeasure
import GppVerify.RiemannHypothesis.FunctionalEquation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# L² constraint over K¹: unimodular inversion eigenvalue (thm:l2-constraint)

## Golden Physics Project — Shadow Framework Formalization
## Lean 4 / Mathlib v4.33.1

What is proved here, at exact scope: a nonzero `f ∈ L²(K¹, haarK1)`
which is an eigenfunction of inversion `T : a ↦ a⁻¹` almost everywhere
has unimodular eigenvalue (`l2_eigenvalue_norm_one`); with the shadow
relation `conj s = 1 - s` as a named hypothesis, `Re s = 1/2`
(`l2_constraint`).

Exact break in the `χ_s` link (`norm_power_trivial_on_K1`): the idèle
norm is `1` on `K¹`, so `a ↦ |a|^s` is trivial there for every `s`.
The exponent lives on the `ℝ₊` factor of `𝔸ˣ/ℚˣ`, invisible on the
norm-one quotient; no `K¹` statement alone reads off `s`.
-/

namespace GppL2

open scoped ENNReal

open Complex

-- ============================================================
-- §1  Algebraic lemmas (proved clean)
-- ============================================================

/-- The shadow map s ↦ 1-s is an involution on ℂ. -/
lemma shadow_involution_complex (s : ℂ) : 1 - (1 - s) = s := by ring

/-- If conj(s) = 1-s then Re(s) = 1/2.
    This is the exact condition L² self-adjointness imposes on the character exponent. -/
lemma conj_eq_shadow_iff_critical (s : ℂ) :
    starRingEnd ℂ s = 1 - s → s.re = 1 / 2 := by
  intro h
  have hre := congr_arg Complex.re h
  simp [Complex.conj_re, Complex.sub_re, Complex.one_re] at hre
  linarith

/-- On the principal series s = 1/2 + iγ, the character weight e^{iγ log|a|}
    is unitary. -/
lemma principal_series_char_unitary (γ : ℝ) (a : ℝ) (_ : a > 0) :
    ‖Complex.exp (↑(Real.log a) * (↑γ * Complex.I))‖ = 1 := by
  rw [Complex.norm_exp]
  have : (↑(Real.log a) * (↑γ * Complex.I)).re = 0 := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
  rw [this, Real.exp_zero]

/-- If z · conj(z) = 1 then ‖z‖ = 1.
    Proof: ‖z‖² = ‖z‖ · ‖conj z‖ = ‖z · conj z‖ = ‖1‖ = 1.
    Closes with Complex.norm_conj from Mathlib. -/
lemma norm_one_of_mul_conj_eq_one (z : ℂ) (h : z * starRingEnd ℂ z = 1) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ^ 2 = 1 := by
    have hmc : ‖z * starRingEnd ℂ z‖ = ‖z‖ ^ 2 := by
      rw [norm_mul, sq]
      congr 1
      simp 
    rw [h, norm_one] at hmc
    linarith [hmc.symm]
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]

-- ============================================================
-- §2  L² infrastructure (proved in IdeleQ.lean)
-- ============================================================

-- K¹ = A¹/Q× is compact with finite Haar measure: retired 2026-11-07. Compactness is
-- `GppIdeleQ.compactSpace_A1_quotient` and finiteness of every measure that is finite on compacts
-- is `GppIdeleQ.isFiniteMeasure_quotient` (RiemannHypothesis/IdeleQ.lean, Fujisaki's lemma for `ℚ`).

-- The shadow involution T : a ↦ a⁻¹ preserves L²(K¹): retired 2026-11-07. Proved for `ℚ` as
-- `GppIdeleQ.T_preserves_L2` (isometrically), from inversion invariance of the Haar measure
-- `GppIdeleQ.haarK1` on the compact abelian group `K¹ = 𝔸¹/ℚˣ` (RiemannHypothesis/IdeleQ.lean).

-- `open_l2_shadow_eigenvalue_forces_critical_re_statement` retired 2026-11-29: a
-- deliberate re-statement of the claim registered below as `open_l2_constraint` and
-- a retired duplicate registration. One registration is enough.

-- ============================================================
-- §3  Typed L² constraint and the χ_s break (thm:l2-constraint)
-- ============================================================

/-- **L² constraint, typed over `K¹`** (thm:l2-constraint): a nonzero
    `f ∈ L²(K¹, haarK1)` which is an eigenfunction of inversion
    `T : x ↦ x⁻¹` almost everywhere has unimodular eigenvalue. Proof:
    `GppIdeleQ.T_preserves_L2` is the isometry, `eLpNorm_const_smul`
    scales the norm by `‖λ‖ₑ`, and the finite nonzero norm cancels. -/
theorem l2_eigenvalue_norm_one
    {f : GppIdeleQ.A1 ⧸ GppIdeleQ.Qdiag → ℂ} {lam : ℂ}
    (hf : MeasureTheory.MemLp f 2 GppIdeleQ.haarK1)
    (h0 : MeasureTheory.eLpNorm f 2 GppIdeleQ.haarK1 ≠ 0)
    (heig : (fun x => f x⁻¹) =ᵐ[GppIdeleQ.haarK1] lam • f) :
    ‖lam‖ = 1 := by
  have hnorm := (GppIdeleQ.T_preserves_L2 hf).2
  rw [MeasureTheory.eLpNorm_congr_ae heig,
    MeasureTheory.eLpNorm_const_smul] at hnorm
  have hfin : MeasureTheory.eLpNorm f 2 GppIdeleQ.haarK1 ≠ ⊤ :=
    hf.eLpNorm_lt_top.ne
  have h1 : ‖lam‖ₑ = 1 := by
    have hcomm : MeasureTheory.eLpNorm f 2 GppIdeleQ.haarK1 * ‖lam‖ₑ =
        MeasureTheory.eLpNorm f 2 GppIdeleQ.haarK1 := by
      rw [mul_comm]; exact hnorm
    exact (ENNReal.mul_eq_left h0 hfin).mp hcomm
  have h2 := congrArg ENNReal.toReal h1
  simpa [enorm_eq_nnnorm] using h2

/-- **L² constraint with the shadow relation**: an inversion
    eigenfunction as above whose exponent satisfies `conj s = 1 - s`
    has `Re s = 1/2`, and its eigenvalue is unimodular. The relation
    between the character exponent and `s` is the named hypothesis. -/
theorem l2_constraint
    {f : GppIdeleQ.A1 ⧸ GppIdeleQ.Qdiag → ℂ} {lam s : ℂ}
    (hf : MeasureTheory.MemLp f 2 GppIdeleQ.haarK1)
    (h0 : MeasureTheory.eLpNorm f 2 GppIdeleQ.haarK1 ≠ 0)
    (heig : (fun x => f x⁻¹) =ᵐ[GppIdeleQ.haarK1] lam • f)
    (hs : starRingEnd ℂ s = 1 - s) :
    ‖lam‖ = 1 ∧ s.re = 1 / 2 :=
  ⟨l2_eigenvalue_norm_one hf h0 heig, conj_eq_shadow_iff_critical s hs⟩

/-- **Exact break in the `χ_s` link**: on `K¹` the idèle norm is `1`,
    so the norm-power character `a ↦ |a|^s` is trivial there for every
    `s`. The exponent `s` is invisible on `K¹`; it lives on the
    `ℝ₊` factor of `𝔸ˣ/ℚˣ`, not on the norm-one quotient. -/
theorem norm_power_trivial_on_K1 (s : ℂ) (x : GppIdeleQ.A1) :
    ((GppIdeleQ.ideleNorm x : ℝ) : ℂ) ^ s = 1 := by
  have hx : GppIdeleQ.ideleNorm x = 1 :=
    GppIdeleQ.mem_A1.mp x.property
  rw [hx]
  simp

end GppL2

-- Summary checks
#check @GppL2.shadow_involution_complex
#check @GppL2.conj_eq_shadow_iff_critical
#check @GppL2.principal_series_char_unitary
#check @GppL2.norm_one_of_mul_conj_eq_one
#check @GppL2.l2_eigenvalue_norm_one
#check @GppL2.l2_constraint
#print axioms GppL2.l2_eigenvalue_norm_one
#print axioms GppL2.l2_constraint
#print axioms GppL2.norm_power_trivial_on_K1
