import GppVerify.RiemannHypothesis.AdditiveCouplingRigidity
import GppVerify.RiemannHypothesis.HaarSewingIdentification

/-!
# Klein-four reality classification for the multiplicative gauge datum

The gauge datum `α : ℕ → ℂ` (diagonal of `U_α e_n = α n • e_n`) carries three
symmetries, the Klein four of the `s`-plane datum read at coefficient level:

* `CInv α`: invariance under conjugation `C` (`s ↦ s̄`), stated as
  `conj (α n) = α n` at every index;
* `ThetaInv α`: invariance under the linear shadow `Θ` (`s ↦ 1 - s`,
  `Δ ↦ 1 - Δ` at `d = 1`), stated as `(α n)⁻¹ = α n`, since the shadow sends
  the gauge eigenvalue at `q` to the eigenvalue at `1 / q`, which complete
  multiplicativity reads as `(α q)⁻¹`;
* `KInv α`: invariance under the composite `K = CΘ` (boundary CPT,
  `s ↦ 1 - s̄`), stated as `(conj (α n))⁻¹ = α n`.

## Results

* `cInv_iff_im_eq_zero`: `C`-invariance is exactly reality of every value.
* `thetaInv_iff_sq_eq_one`: at nonzero values, `Θ`-invariance is exactly
  `(α n) ^ 2 = 1`.
* `kInv_iff_norm_eq_one`: at nonzero values, `K`-invariance is exactly
  `‖α n‖ = 1`. The composite therefore sees only the modulus: under
  `Unimodular α` it is automatic (`kInv_of_unimodular`), for every centre
  `τ` of the dilation line (`kInv_mTau`), while `C` and `Θ` separately send
  `GppAdditiveCoupling.mTau τ` to `GppAdditiveCoupling.mTau (-τ)` (`conj_mTau`, `inv_mTau`). Reality
  fails at `n = 3` for `τ = 1` (`im_mTau_three_ne_zero`), and for every `τ ≠ 0` at
  `n = 3` or `n = 5` (`tau_eq_zero_of_im_three_five`, `globalCompat_mTau`); at
  `τ = π / log 3` the value at `3` is real (`im_mTau_pi_div_log_three`).
* `tau_eq_zero_of_im_three_five`: under `GlobalCompat α τ`, reality at `3`
  and `5` pins `τ = 0`. This is `GppHaarSewing.tau_eq_zero_of_real_at_three_five`
  restated in this module's vocabulary; the corollaries
  `tau_eq_zero_of_cInv_globalCompat` and `tau_eq_zero_of_thetaInv_globalCompat`
  are the two separate-invariance anchors in packaged form.
* `im_mTau_pi_div_log_three`: reality at one prime does not pin the centre:
  at `τ = π / log 3` the value at `3` is real and the value at `5` is not.
* Controls. The flip character satisfies all three invariances and admits no
  `τ` (`flip_klein_invariant`, with
  `GppSewingAdjunctionIndependence.flip_not_globalCompat`): separate reality
  without global compatibility leaves the flip. The real shift
  `n ↦ (n ^ θ : ℝ)` satisfies `C`-invariance and, for `θ ≠ 0`, neither
  unimodularity nor `Θ`-invariance (`alphaTheta_cInv`,
  `alphaTheta_not_unimodular`, `alphaTheta_not_thetaInv`): `C`-invariance
  without unitarity leaves the real shift.
* Pairing dichotomy at finite level. The plain bilinear pairing
  `∑ n ∈ s, a n * b n` is preserved by the gauge exactly when
  `(α n) ^ 2 = 1` on `s` (`plainPairing_gauge_iff`), while the reflection
  (BPZ-type) pairing, in which the reflected side carries the inverse
  eigenvalue, is preserved by every gauge with nonzero values
  (`reflectionPairing_gauge`).
* `not_P_mTau_of_forces`: the pricing corollary. Any property `P` of the
  datum which, together with complete multiplicativity, unimodularity and
  global compatibility, forces `α ≡ 1` on positive indices, fails on
  `GppAdditiveCoupling.mTau τ` for every `τ ≠ 0`. A construction closing the centre must
  therefore exhibit an input false on the dilation line; covariance under
  `C` and `Θ` and invariance under the composite `K` are true on it.

Exact scope. Everything is pointwise algebra on coefficient sequences. No
antilinear operator on `ℓ²` is constructed, no hemisphere or googly geometry
is asserted, and separate `C`- or `Θ`-invariance is not derived from sewing
data: the classification states exactly what such a derivation would have to
supply, and the controls state which gates (global compatibility, unitarity)
must accompany it. `s = Δ` regardless; this is the mechanism layer.

Unconditional. No `sorry`, no axioms beyond the standard three, no named
premises.
-/

namespace GppECorrKleinReality

open GppAdditiveCoupling GppSewingFormSpec GppSewingAdjunctionIndependence

/-- `C`-invariance of the gauge datum: every value is fixed by conjugation. -/
def CInv (α : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, starRingEnd ℂ (α n) = α n

/-- `Θ`-invariance (self-shadow datum): every value equals its inverse. -/
def ThetaInv (α : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, (α n)⁻¹ = α n

/-- `K`-invariance (boundary CPT, the composite): every value equals the
inverse of its conjugate. -/
def KInv (α : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, (starRingEnd ℂ (α n))⁻¹ = α n

/-! ### The classification -/

/-- **`C`-invariance is reality.** -/
theorem cInv_iff_im_eq_zero {α : ℕ → ℂ} :
    CInv α ↔ ∀ n : ℕ, (α n).im = 0 := by
  constructor
  · intro h n
    have := congrArg Complex.im (h n)
    simp only [Complex.conj_im] at this
    linarith
  · intro h n
    apply Complex.ext <;> simp [h n]

/-- **`Θ`-invariance is `α ^ 2 = 1`** at nonzero values. -/
theorem thetaInv_iff_sq_eq_one {α : ℕ → ℂ} (hα : ∀ n : ℕ, α n ≠ 0) :
    ThetaInv α ↔ ∀ n : ℕ, (α n) ^ 2 = 1 := by
  constructor
  · intro h n
    have h1 := congrArg (· * α n) (h n)
    rw [inv_mul_cancel₀ (hα n)] at h1
    rw [pow_two]
    exact h1.symm
  · intro h n
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_two]
    exact h n

/-- **`K`-invariance is `‖α‖ = 1`** at nonzero values: the composite sees
only the modulus. -/
theorem kInv_iff_norm_eq_one {α : ℕ → ℂ} (hα : ∀ n : ℕ, α n ≠ 0) :
    KInv α ↔ ∀ n : ℕ, ‖α n‖ = 1 := by
  constructor
  · intro h n
    have hconj : starRingEnd ℂ (α n) ≠ 0 := by simp [hα n]
    have h1 := congrArg (starRingEnd ℂ (α n) * ·) (h n)
    rw [mul_inv_cancel₀ hconj] at h1
    have hnorm := Complex.conj_mul' (α n)
    rw [h1.symm] at hnorm
    have hsq : ‖α n‖ ^ 2 = 1 := by exact_mod_cast hnorm.symm
    rcases sq_eq_one_iff.mp hsq with h2 | h2
    · exact h2
    · have := norm_nonneg (α n); linarith
  · intro h n
    apply inv_eq_of_mul_eq_one_left
    have hnorm := Complex.conj_mul' (α n)
    rw [h n] at hnorm
    rw [mul_comm]
    simpa using hnorm

/-- Under unimodularity the composite invariance is automatic on positive
indices: boundary CPT invariance of the datum is unitarity itself. -/
theorem kInv_of_unimodular {α : ℕ → ℂ} (hU : Unimodular α) :
    ∀ n : ℕ, 1 ≤ n → (starRingEnd ℂ (α n))⁻¹ = α n := by
  intro n hn
  have hne : α n ≠ 0 := by
    intro h0
    have h1 := hU n hn
    rw [h0] at h1
    simp at h1
  apply inv_eq_of_mul_eq_one_left
  have hnorm := Complex.conj_mul' (α n)
  rw [hU n hn] at hnorm
  rw [mul_comm]
  simpa using hnorm

/-- `Θ`-invariance plus unimodularity gives reality: `α ^ 2 = 1` and
`‖α‖ = 1` force `(α n).im = 0` on positive indices. -/
theorem im_eq_zero_of_thetaInv_unimodular {α : ℕ → ℂ} (hΘ : ThetaInv α)
    (hU : Unimodular α) : ∀ n : ℕ, 1 ≤ n → (α n).im = 0 := by
  intro n hn
  have hsq : (α n) ^ 2 = 1 := by
    have hne : α n ≠ 0 := by
      intro h0
      have := hU n hn
      rw [h0] at this
      simp at this
    have h1 := congrArg (· * α n) (hΘ n)
    rw [inv_mul_cancel₀ hne] at h1
    rw [pow_two]
    exact h1.symm
  have hre : (α n).re ^ 2 - (α n).im ^ 2 = 1 := by
    have := congrArg Complex.re hsq
    simp [pow_two, Complex.mul_re] at this
    linarith
  have hnorm : (α n).re ^ 2 + (α n).im ^ 2 = 1 := by
    have h := Complex.sq_norm (α n)
    rw [hU n hn, Complex.normSq_apply] at h
    nlinarith [h]
  have : (α n).im ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp this

/-! ### Covariance on the dilation line: the orbit, not the fixed point -/

/-- Conjugation sends the dilation line at `τ` to the dilation line at
`-τ`: `C` acts by covariance on the centre. -/
theorem re_mTau (τ : ℝ) (n : ℕ) :
    (GppAdditiveCoupling.mTau τ n).re = Real.cos (τ * Real.log n) := by
  simp only [GppAdditiveCoupling.mTau]
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

theorem conj_mTau (τ : ℝ) (n : ℕ) :
    starRingEnd ℂ (GppAdditiveCoupling.mTau τ n) = GppAdditiveCoupling.mTau (-τ) n := by
  apply Complex.ext
  · simp only [Complex.conj_re, re_mTau]
    rw [neg_mul, Real.cos_neg]
  · simp only [Complex.conj_im]
    rw [show (GppAdditiveCoupling.mTau τ n).im = Real.sin (τ * Real.log n) from by
      simp only [GppAdditiveCoupling.mTau]
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]]
    rw [show (GppAdditiveCoupling.mTau (-τ) n).im = Real.sin (-τ * Real.log n) from by
      simp only [GppAdditiveCoupling.mTau]
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]]
    rw [neg_mul, Real.sin_neg]

/-- Inversion sends the dilation line at `τ` to the dilation line at `-τ`:
`Θ` acts by covariance on the centre. -/
theorem inv_mTau (τ : ℝ) (n : ℕ) :
    (GppAdditiveCoupling.mTau τ n)⁻¹ = GppAdditiveCoupling.mTau (-τ) n := by
  simp only [GppAdditiveCoupling.mTau, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- The composite fixes every point of the dilation line. -/
theorem kInv_mTau (τ : ℝ) : KInv (GppAdditiveCoupling.mTau τ) := by
  intro n
  rw [conj_mTau, inv_mTau, neg_neg]

/-- The imaginary part on the dilation line. -/
theorem im_mTau (τ : ℝ) (n : ℕ) :
    (GppAdditiveCoupling.mTau τ n).im = Real.sin (τ * Real.log n) := by
  simp only [GppAdditiveCoupling.mTau]
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]

/-- At `τ = 1` the value at `3` is not real: separate `C`- and
`Θ`-invariance fail on the dilation line, composite invariance holds. -/
theorem im_mTau_three_ne_zero : (GppAdditiveCoupling.mTau 1 3).im ≠ 0 := by
  rw [im_mTau, one_mul]
  have hlog : (0 : ℝ) < Real.log ((3 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have hlt : Real.log ((3 : ℕ) : ℝ) < Real.pi := by
    have h1 : Real.log ((3 : ℕ) : ℝ) < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h2 := Real.exp_one_gt_d9
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      rw [h3]
      calc ((3 : ℕ) : ℝ) < 2.7182818283 * 2.7182818283 := by norm_num
        _ < Real.exp 1 * Real.exp 1 :=
            mul_lt_mul'' h2 h2 (by norm_num) (by norm_num)
    linarith [Real.pi_gt_three]
  exact (Real.sin_pos_of_pos_of_lt_pi hlog hlt).ne'

/-- The dilation line has global compatibility at its own parameter. -/
theorem globalCompat_mTau (τ : ℝ) : GlobalCompat (GppAdditiveCoupling.mTau τ) τ :=
  fun _ _ => rfl

/-! ### Reality at two primes pins the centre -/

/-- **Reality at `3` and `5` pins `τ = 0` under global compatibility.**
This is `GppHaarSewing.tau_eq_zero_of_real_at_three_five`, restated here so
the Klein classification and its anchor corollary sit in one module. -/
theorem tau_eq_zero_of_im_three_five {α : ℕ → ℂ} {τ : ℝ}
    (h : GlobalCompat α τ) (h3 : (α 3).im = 0) (h5 : (α 5).im = 0) :
    τ = 0 :=
  GppHaarSewing.tau_eq_zero_of_real_at_three_five h h3 h5

/-- **`C`-invariance anchor, packaged.** Separate hemisphere reality
(`C`-invariance of the datum) plus global compatibility pins the centre. -/
theorem tau_eq_zero_of_cInv_globalCompat {α : ℕ → ℂ} {τ : ℝ}
    (h : GlobalCompat α τ) (hC : CInv α) : τ = 0 := by
  have him := cInv_iff_im_eq_zero.mp hC
  exact tau_eq_zero_of_im_three_five h (him 3) (him 5)

/-- **Self-shadow anchor, packaged.** `Θ`-invariance of the datum plus
global compatibility pins the centre. -/
theorem tau_eq_zero_of_thetaInv_globalCompat {α : ℕ → ℂ} {τ : ℝ}
    (h : GlobalCompat α τ) (hΘ : ThetaInv α) : τ = 0 := by
  have him : ∀ p : ℕ, p.Prime → (α p).im = 0 := by
    intro p hp
    have hnorm : ‖α p‖ = 1 := globalCompat_localUnitary h p hp
    have hne : α p ≠ 0 := by
      intro h0
      rw [h0] at hnorm
      simp at hnorm
    have hsq : (α p) ^ 2 = 1 := by
      have h1 := congrArg (· * α p) (hΘ p)
      rw [inv_mul_cancel₀ hne] at h1
      rw [pow_two]
      exact h1.symm
    have hre : (α p).re ^ 2 - (α p).im ^ 2 = 1 := by
      have hcc := congrArg Complex.re hsq
      simp [pow_two, Complex.mul_re] at hcc
      linarith
    have hnorm' : (α p).re ^ 2 + (α p).im ^ 2 = 1 := by
      have hcc := Complex.sq_norm (α p)
      rw [hnorm, Complex.normSq_apply] at hcc
      nlinarith [hcc]
    have : (α p).im ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp this
  exact tau_eq_zero_of_im_three_five h (him 3 Nat.prime_three) (him 5 Nat.prime_five)

/-- Reality at one prime does not pin the centre: at `τ = π / log 3` the
value at `3` is real and the value at `5` is not. -/
theorem im_mTau_pi_div_log_three :
    (GppAdditiveCoupling.mTau (Real.pi / Real.log 3) 3).im = 0 ∧
      (GppAdditiveCoupling.mTau (Real.pi / Real.log 3) 5).im ≠ 0 := by
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have h3 : (GppAdditiveCoupling.mTau (Real.pi / Real.log 3) 3).im = 0 := by
    rw [im_mTau]
    simp only [Nat.cast_ofNat]
    rw [div_mul_cancel₀ _ hlog3.ne', Real.sin_pi]
  refine ⟨h3, fun h5 => ?_⟩
  have hτ := tau_eq_zero_of_im_three_five
    (globalCompat_mTau (Real.pi / Real.log 3)) h3 h5
  exact div_ne_zero Real.pi_ne_zero hlog3.ne' hτ

/-! ### Controls -/

/-- The flip character satisfies all three Klein invariances. With
`flip_not_globalCompat`, separate reality without global compatibility
leaves the flip: the continuity gate is independent of the reality gate. -/
theorem flip_klein_invariant :
    CInv flipChar ∧ ThetaInv flipChar ∧ KInv flipChar := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩ <;>
    simp only [flipChar] <;> split_ifs <;> simp

/-- The real shift `F_θ` at coefficient level. -/
noncomputable def alphaTheta (θ : ℝ) (n : ℕ) : ℂ :=
  (((n : ℝ) ^ θ : ℝ) : ℂ)

/-- The real shift is `C`-invariant for every `θ`. -/
theorem alphaTheta_cInv (θ : ℝ) : CInv (alphaTheta θ) := by
  intro n
  simp [alphaTheta]

/-- For `θ ≠ 0` the real shift is not unimodular: `C`-invariance without
unitarity leaves `F_θ`. -/
theorem alphaTheta_not_unimodular {θ : ℝ} (hθ : θ ≠ 0) :
    ¬ Unimodular (alphaTheta θ) := by
  intro hU
  have h2 := hU 2 (by norm_num)
  simp only [alphaTheta, Complex.norm_real, Real.norm_eq_abs] at h2
  rw [abs_of_pos (Real.rpow_pos_of_pos (by norm_num) θ)] at h2
  simp only [Nat.cast_ofNat] at h2
  have h3 : (2 : ℝ) ^ θ = (2 : ℝ) ^ (0 : ℝ) := by rw [h2]; simp
  exact hθ ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp h3)

/-- For `θ ≠ 0` the real shift is not `Θ`-invariant. -/
theorem alphaTheta_not_thetaInv {θ : ℝ} (hθ : θ ≠ 0) :
    ¬ ThetaInv (alphaTheta θ) := by
  intro hΘ
  have h2 := hΘ 2
  simp only [alphaTheta, Nat.cast_ofNat] at h2
  have hpos : (0 : ℝ) < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) θ
  have hsq : ((2 : ℝ) ^ θ) ^ 2 = 1 := by
    have h : (((2 : ℝ) ^ θ : ℝ) : ℂ) ^ 2 = 1 := by
      rw [pow_two]
      nth_rewrite 1 [← h2]
      exact inv_mul_cancel₀ (by exact_mod_cast hpos.ne')
    exact_mod_cast h
  have hval : (2 : ℝ) ^ θ = 1 := by
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact h
    · linarith
  have h3 : (2 : ℝ) ^ θ = (2 : ℝ) ^ (0 : ℝ) := by rw [hval]; simp
  exact hθ ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp h3)

/-! ### Pairing dichotomy at finite level -/

/-- The plain (same-orientation) bilinear pairing is preserved by the gauge
exactly when `(α n) ^ 2 = 1` on the index set. -/
theorem plainPairing_gauge_iff {α : ℕ → ℂ} {s : Finset ℕ} :
    (∀ a b : ℕ → ℂ,
      ∑ n ∈ s, (α n * a n) * (α n * b n) = ∑ n ∈ s, a n * b n) ↔
    ∀ n ∈ s, (α n) ^ 2 = 1 := by
  constructor
  · intro h n hn
    -- isolate the `n` term by testing against the singleton indicator
    have h2 := h (fun m => if m = n then 1 else 0) (fun m => if m = n then 1 else 0)
    rw [Finset.sum_eq_single n (fun m _ hm => by simp [hm])
        (fun hns => absurd hn hns),
      Finset.sum_eq_single n (fun m _ hm => by simp [hm])
        (fun hns => absurd hn hns)] at h2
    simpa [pow_two] using h2
  · intro h a b
    apply Finset.sum_congr rfl
    intro n hn
    have : α n * α n = 1 := by rw [← pow_two]; exact h n hn
    calc (α n * a n) * (α n * b n) = (α n * α n) * (a n * b n) := by ring
      _ = a n * b n := by rw [this, one_mul]

/-- The reflection (BPZ-type) pairing, in which the reflected side carries
the inverse eigenvalue, is preserved by every gauge with nonzero values:
sewing opposite orientations is centre-blind. -/
theorem reflectionPairing_gauge {α : ℕ → ℂ} (hα : ∀ n : ℕ, α n ≠ 0)
    (s : Finset ℕ) (a b : ℕ → ℂ) :
    ∑ n ∈ s, (α n * a n) * ((α n)⁻¹ * b n) = ∑ n ∈ s, a n * b n := by
  apply Finset.sum_congr rfl
  intro n _
  calc (α n * a n) * ((α n)⁻¹ * b n) = (α n * (α n)⁻¹) * (a n * b n) := by ring
    _ = a n * b n := by rw [mul_inv_cancel₀ (hα n), one_mul]

/-! ### Pricing corollary -/

/-- **Pricing.** Any property of the datum which forces `α ≡ 1` on positive
indices under complete multiplicativity, unimodularity and global
compatibility fails on the dilation line at every `τ ≠ 0`. Covariance under
`C` and `Θ` and invariance under `K` hold on the dilation line, so they
cannot be such a property; separate invariance can, and is the anchor. -/
theorem not_P_mTau_of_forces {P : (ℕ → ℂ) → Prop}
    (hforce : ∀ α : ℕ → ℂ, CompMult α → Unimodular α →
      (∃ τ : ℝ, GlobalCompat α τ) → P α →
      ∀ n : ℕ, 1 ≤ n → α n = 1)
    {τ : ℝ} (hτ : τ ≠ 0) : ¬ P (GppAdditiveCoupling.mTau τ) := by
  intro hP
  obtain ⟨hM, hU, m, hm, hne⟩ := mTau_compMult_unimodular_not_one hτ
  exact hne (hforce (GppAdditiveCoupling.mTau τ) hM hU ⟨τ, globalCompat_mTau τ⟩ hP m hm)

end GppECorrKleinReality

#print axioms GppECorrKleinReality.cInv_iff_im_eq_zero
#print axioms GppECorrKleinReality.thetaInv_iff_sq_eq_one
#print axioms GppECorrKleinReality.kInv_iff_norm_eq_one
#print axioms GppECorrKleinReality.kInv_mTau
#print axioms GppECorrKleinReality.tau_eq_zero_of_im_three_five
#print axioms GppECorrKleinReality.tau_eq_zero_of_cInv_globalCompat
#print axioms GppECorrKleinReality.tau_eq_zero_of_thetaInv_globalCompat
#print axioms GppECorrKleinReality.im_mTau_pi_div_log_three
#print axioms GppECorrKleinReality.flip_klein_invariant
#print axioms GppECorrKleinReality.alphaTheta_not_unimodular
#print axioms GppECorrKleinReality.plainPairing_gauge_iff
#print axioms GppECorrKleinReality.reflectionPairing_gauge
#print axioms GppECorrKleinReality.not_P_mTau_of_forces
