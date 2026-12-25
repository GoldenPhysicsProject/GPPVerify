import GppVerify.RiemannHypothesis.ZeroEigenvectorCorrespondence
import GppVerify.RiemannHypothesis.HolographicReflectionPositivity
import GppVerify.RiemannHypothesis.CayleyLiHiggs

/-!
# Google Tier-1 targets: exact finite cores and the named missing joints

Three suggested routes were audited firsthand against this tree (2026-12-25).
Each is, as stated, RH-strength; none is an unconditional shortcut. This module
proves the smallest exact statements that are true now and names the missing
joint of each route. Nothing here asserts RH, density, Weil positivity, or
Li positivity for the actual zeros.

## 1. Nyman–Beurling density (`open_xi_zero_is_normalizable_1d_state`)

In-tree: `GppNymanBeurling.NymanBeurlingDense`,
`riemannHypothesis_of_nymanBeurling : NymanBeurlingDense → RiemannHypothesis`,
and `GppZeroEigenvector.zeta_eq_zero_iff_orthogonal`. Density of the Beurling
span in `L²(0,1)` is classically equivalent to RH (Nyman–Beurling), so it
cannot be proved from hole orthogonality alone: `l2_hole_of_offline_zero`
below packages the obstruction — a single zero with `1/2 < re ρ < 1` *is* a
nonzero square-integrable hole orthogonal to every `ρ_θ`. The proposed
Phragmén–Lindelöf/Carlson step ("Mellin transform vanishes at the zeros,
hence vanishes") is exactly where zero location would have to enter:
vanishing at the zeros inside `re s > 1/2` does not force a Mellin transform
to vanish, and if such a zero exists the hole above is a counterexample to
density. Missing joint, named not asserted:
`ConjectureRHImpliesNymanBeurlingDense` (Beurling's direction).

## 2. Krein–Langer collapse (`open_sarith_inner`)

In-tree: `GppArithmeticSMatrix.SArithInner` with
`rh_of_SArith_inner`, `GppHolographicRP.mirror_pair_indefinite` /
`reflectionForm_nonneg_iff`, `GppPhiG1SieveLimit.tendsto_Ksieve_vac`, and the
named premise `GppArithmeticReflection.ArithmeticReflectionPositivity`
(Weil form `W(f ⋆ f̃) ≥ 0`, not asserted). A pre-Hilbert (positive
semidefinite) arithmetic form for all test functions is Weil positivity,
hence RH-strength; symmetry/translation invariance does not collapse the
indefinite form, because positivity on the invariant sector holds
unconditionally while the antisymmetric sector of a single mirror pair is
negative (`invariant_psd_but_full_iff_no_pairs` below). The sieve limit
`tendsto_Ksieve_vac` is an operator-norm limit for the `Φ_{g₁}` theta-kernel
sieve on `L²(0,∞)`; no in-tree theorem identifies its limit form with the
Weil form on autocorrelations, so its asymptotic positivity does not
transfer. Missing joint: that identification, which is the positivity
statement itself.

## 3. Li criterion via Laguerre/shadow moments (`open_cor_li_criterion`)

In-tree: `GppRH.li_lambda_one` / `li_lambda_one_pos` (λ₁ exact and positive),
`GppCayleyLiHiggs` finite on-line Li positivity. There is no general `λ_n`
definition and no theorem evaluating the Weil form on Laguerre windows
`e^{-u/2} L_n(u)` in this tree. The exact single-zero core is proved below:
`‖1 - 1/ρ‖ ≤ 1 ↔ 1/2 ≤ re ρ` (`norm_one_sub_inv_le_one_iff`), so a Li term
`1 - (1 - 1/ρ)^n` has nonnegative real part for every `n` exactly in the
closed half-plane `re ρ ≥ 1/2` at the level of the Cayley ratio, and real
ratios outside the unit disc already fail at `n = 1` or `n = 2`
(`exists_li_term_neg_of_real_abs_gt_one`). Missing joints: the Laguerre-window
evaluation of the Weil form as `λ_n`, summability over zeros, and positivity
of the total — the last being RH-strength (Li's criterion).
-/

open Complex Set MeasureTheory Finset

namespace GppGoogleTier1

open GppNymanBeurling GppZeroEigenvector GppHolographicRP

/-! ## 1. Nyman–Beurling: the hole is exactly an off-line zero -/

/-- The endpoint test function carries no information: `ρ₁ = 0`. Density, if
it holds, must come from `θ < 1`. -/
theorem beurling_one_eq_zero : beurling 1 = 0 := by
  funext x
  simp [beurling]

/-- **A single off-line zero is a nonzero `L²` hole.** If `ζ ρ = 0` with
`1/2 < re ρ < 1`, then `x^{ρ-1}` is orthogonal (bilinear pairing) to every
Beurling function, is square-integrable on `(0,1]`, and pairs with the
constant `1` to `1/ρ ≠ 0`. Hence no argument from orthogonality formalism
alone can prove density: excluding this hole is excluding the zero. -/
theorem l2_hole_of_offline_zero {ρ : ℂ} (h1 : 1 / 2 < ρ.re) (h2 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) :
    (∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (ρ - 1) * beurling θ x = 0) ∧
    IntegrableOn (fun x : ℝ => ‖(x : ℂ) ^ (ρ - 1)‖ ^ 2) (Ioc 0 1) ∧
    ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (ρ - 1) = 1 / ρ ∧ (1 : ℂ) / ρ ≠ 0 := by
  have h0 : 0 < ρ.re := by linarith
  have hρ : ρ ≠ 0 := fun h => by simp [h] at h0
  exact ⟨(zeta_eq_zero_iff_orthogonal h0 h2).mp hz,
    integrableOn_norm_cpow_sq h1,
    integral_Ioc_cpow_sub_one h0,
    one_div_ne_zero hρ⟩

/-- **Named conjecture, not asserted:** Beurling's direction, RH gives
Nyman–Beurling density. The converse is in-tree
(`riemannHypothesis_of_nymanBeurling`). -/
def ConjectureRHImpliesNymanBeurlingDense : Prop :=
  RiemannHypothesis → NymanBeurlingDense

/-! ## 2. Krein–Langer: invariant-sector positivity does not collapse the form -/

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

omit [DecidableEq Z] in
/-- Positivity on the `τ`-invariant sector is unconditional: if `v ∘ τ = v`
and `m ≥ 0`, then `Q(v) = Σ m_z |v_z|² ≥ 0`, mirror pairs or not. -/
theorem reflectionForm_nonneg_of_invariant (τ : Z → Z) (m : Z → ℝ)
    (hm0 : ∀ z, 0 ≤ m z) (v : Z → ℂ) (hv : ∀ z, v (τ z) = v z) :
    0 ≤ (reflectionForm τ m v).re := by
  unfold reflectionForm
  rw [Complex.re_sum]
  refine sum_nonneg (fun z _ => ?_)
  rw [hv z, Complex.mul_conj, ← Complex.ofReal_mul]
  simp only [Complex.ofReal_re]
  exact mul_nonneg (hm0 z) (Complex.normSq_nonneg _)

/-- **Symmetry does not collapse indefinite to Hilbert.** For an involution
`τ` and strictly positive multiplicities, the reflection form is always
nonnegative on `τ`-invariant vectors, yet nonnegative on all vectors iff
`τ` fixes every point. The negative direction lives in the antisymmetric
sector of a mirror pair, which invariance hypotheses never see. -/
theorem invariant_psd_but_full_iff_no_pairs (τ : Z → Z)
    (hτ : ∀ z, τ (τ z) = z) (m : Z → ℝ) (hm0 : ∀ z, 0 < m z) :
    (∀ v : Z → ℂ, (∀ z, v (τ z) = v z) → 0 ≤ (reflectionForm τ m v).re) ∧
      ((∀ v : Z → ℂ, 0 ≤ (reflectionForm τ m v).re) ↔ ∀ z, τ z = z) :=
  ⟨fun v hv => reflectionForm_nonneg_of_invariant τ m (fun z => (hm0 z).le) v hv,
    reflectionForm_nonneg_iff τ hτ m hm0⟩

/-! ## 3. Li/Cayley: the single-term core -/

/-- The Cayley ratio of a spectral point lies in the closed unit disc iff
the point lies in the closed half-plane `re ρ ≥ 1/2`. This is the exact
algebraic content of one Li term's positivity range. -/
theorem norm_one_sub_inv_le_one_iff {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖1 - 1 / ρ‖ ≤ 1 ↔ 1 / 2 ≤ ρ.re := by
  have e : (1 : ℂ) - 1 / ρ = (ρ - 1) / ρ := by
    rw [sub_div, div_self hρ]
  have hsq1 : ‖ρ - 1‖ ^ 2 = (ρ.re - 1) ^ 2 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      sub_zero]
    ring
  have hsq2 : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [e, norm_div, div_le_one (norm_pos_iff.mpr hρ)]
  constructor
  · intro h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [hsq1, hsq2] at h2
    nlinarith
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have h2 := pow_lt_pow_left₀ hlt (norm_nonneg _) (two_ne_zero)
    rw [hsq1, hsq2] at h2
    nlinarith

/-- One Li term at a spectral point `ρ`. -/
noncomputable def liTerm (ρ : ℂ) (n : ℕ) : ℂ := 1 - (1 - 1 / ρ) ^ n

/-- If `re ρ ≥ 1/2` (and `ρ ≠ 0`), every Li term at `ρ` has nonnegative
real part. Finite, single-zero scope: no sum over zeros is claimed. -/
theorem liTerm_re_nonneg_of_re_ge_half {ρ : ℂ} (hρ : ρ ≠ 0)
    (hre : 1 / 2 ≤ ρ.re) (n : ℕ) : 0 ≤ (liTerm ρ n).re := by
  have hw : ‖(1 : ℂ) - 1 / ρ‖ ≤ 1 := (norm_one_sub_inv_le_one_iff hρ).mpr hre
  have h1 : ((1 - 1 / ρ) ^ n).re ≤ ‖(1 - 1 / ρ) ^ n‖ := Complex.re_le_norm _
  rw [norm_pow] at h1
  have h2 : ‖(1 : ℂ) - 1 / ρ‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  unfold liTerm
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- Sharpness on the real axis: a real Cayley ratio outside the unit disc
already gives a negative Li term at `n = 1` (ratio `> 1`) or `n = 2`
(ratio `< -1`). The general complex converse (rotation/Kronecker) is not
claimed here. -/
theorem exists_li_term_neg_of_real_abs_gt_one {w : ℝ} (hw : 1 < |w|) :
    ∃ n : ℕ, 1 ≤ n ∧ 1 - (((w : ℂ)) ^ n).re < 0 := by
  rcases lt_abs.mp hw with h | h
  · refine ⟨1, le_refl 1, ?_⟩
    simp
    linarith
  · refine ⟨2, by norm_num, ?_⟩
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    nlinarith

end GppGoogleTier1

#print axioms GppGoogleTier1.beurling_one_eq_zero
#print axioms GppGoogleTier1.l2_hole_of_offline_zero
#print axioms GppGoogleTier1.reflectionForm_nonneg_of_invariant
#print axioms GppGoogleTier1.invariant_psd_but_full_iff_no_pairs
#print axioms GppGoogleTier1.norm_one_sub_inv_le_one_iff
#print axioms GppGoogleTier1.liTerm_re_nonneg_of_re_ge_half
#print axioms GppGoogleTier1.exists_li_term_neg_of_real_abs_gt_one
