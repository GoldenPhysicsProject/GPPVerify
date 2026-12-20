import GppVerify.RiemannHypothesis.ECorrRealFormLine

/-!
# Determinant section: paired determinant, Pfaffian square, cutoffs

`ECorrRealFormLine` classified section membership: the determinant
section `(α p) ^ 2` lies in the canonical positive ray of the squared
orientation line exactly when `α p` is real (`DetRay`), and a common
real form, angle unknown, pins the centre under global compatibility.
This module prices the determinant routes that might supply that
membership from a sewing determinant: a completed-`ξ` determinant, a
Fredholm/operator determinant, a determinant line with canonical
section, prime-factor determinant positivity, and a common angle from
connectedness plus continuity of the channel in the prime.

The distinction every route turns on is paired versus unpaired.

* The determinant of an operator on the googly pair is the paired
  determinant `z * conj z = ‖z‖ ^ 2` (`pairedDet`), a nonnegative real
  for every `z`, and `1` on the unimodular datum for every centre
  (`pairedDet_mTau`). The rotation block of the pair has determinant
  `1` at every angle (`det_rotation`). The paired Euler/Fredholm
  factor `(1 - lam z) (1 - lam conj z)` is likewise a positive real
  (`eulerPaired_pos`). Operator determinants, Fredholm determinants of
  a real-form-preserving operator, and the reality of `ξ` on the
  critical line are modelled here as of this paired kind (the
  module proves the paired values, not that those objects are
  paired): the paired value sees `|α| = 1`, unitarity, the `K`-form,
  and is blind to the centre.
* The determinant section of `DetRay` is the unpaired Pfaffian square
  `z ^ 2`. Its ray membership is reality at the primes, false on
  `M_1` at `n = 4`. Getting `z ^ 2` rather than `z * conj z` from a
  determinant means taking the determinant of one hemisphere alone,
  which is the separate-hemisphere reality clause itself.
* A single global determinant value does not factor: phases cancel
  (`product_ray_not_factor_ray`: `z * conj z` is in the ray while
  neither `z ^ 2` nor `(conj z) ^ 2` is, at `z = α 2` for `τ = 1`).
  Reality/positivity of one completed determinant is therefore not
  prime-factor ray membership. What does factor is ray membership at
  every finite cutoff: successive ratios recover each factor, so
  all-cutoffs determinant ray membership is exactly factorwise ray
  membership, given nonvanishing factors (`cutoffDetRay_iff`, with
  hypothesis `∀ k, z k ≠ 0`) — the anchor restated at cutoff
  strength, not a derivation of it.
* Connectedness plus continuity gives a continuous angle lift, not a
  common angle. The channel path `t ↦ exp (i τ t)` is continuous and
  passes through every prime channel at `t = log p`
  (`channelPath_apply_log`), with continuous angle `τ t`; at `τ = 1`
  no common real form contains the prime values. A common angle is
  constancy of the lift, whose derivative is the centre itself.
* Determinant positivity is weaker than form positivity:
  `diag (-1, -1)` has determinant `1` and a negative quadratic-form
  value (`det_pos_not_form_pos`). So a sewing determinant being
  nonnegative cannot substitute for form positivity; the hybrid
  lane's reading is that form positivity additionally needs a
  spectral upper bound, a statement of that lane.

Controls: the flip and the real shift satisfy `DetRay`
(`detRay_flipChar`, `detRay_alphaTheta`); their gates remain global
compatibility/continuity and unitarity respectively. In the
framework's reading, Davenport–Heilbronn has no multiplicative
datum and so no prime determinant section; that reading is not
formalised in this module, and multiplicativity remains its gate.

Exact scope. Finite-dimensional and coefficient-level algebra: paired
and unpaired determinant values, finite cutoff products, a continuous
channel path. No sewing operator, Fredholm determinant, determinant
line bundle, or completed `ξ` function is constructed; those objects
are priced by the finite models of the values they would produce.
Section membership is classified, not derived. `s = Δ` regardless;
this is the mechanism layer.

Unconditional. No `sorry`, no axioms beyond the standard three, no
named premises.
-/

namespace GppECorrDeterminantSection

open GppAdditiveCoupling GppSewingFormSpec GppSewingAdjunctionIndependence
  GppECorrKleinReality GppECorrDiameterPosition GppECorrOrientedChannels
  GppECorrRealFormLine

/-! ### Paired determinant: the operator determinant on the googly pair -/

/-- The paired determinant of a channel value: the determinant of the
operator on the conjugate (googly) pair, `z * conj z`. Contrast the
unpaired Pfaffian square `z ^ 2` of `DetRay`. -/
def pairedDet (z : ℂ) : ℂ := z * starRingEnd ℂ z

/-- **The paired determinant is a nonnegative real, for every `z`.**
It is `‖z‖ ^ 2`: the modulus, with the phase cancelled against its
conjugate. An operator determinant over a conjugate pair therefore
carries no information about the channel angle. -/
theorem pairedDet_eq (z : ℂ) : pairedDet z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [pairedDet, Complex.mul_conj]
  exact_mod_cast Complex.normSq_eq_norm_sq z

/-- The paired determinant lies in the positive ray, always. -/
theorem pairedDet_mem_ray (z : ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ pairedDet z = (r : ℂ) :=
  ⟨‖z‖ ^ 2, sq_nonneg ‖z‖, pairedDet_eq z⟩

/-- **The paired determinant of the dilation datum is `1` at every
centre.** Unitarity is all it sees; `τ` cancels against its conjugate.
This is the finite model of `ξ`-reality and Fredholm-determinant
reality for a real-form-preserving sewing operator: true on `M_τ` for
every `τ`, hence not a derivation of `DetRay`, which fails at
`τ = 1`, `n = 4`. -/
theorem pairedDet_mTau (τ : ℝ) (p : ℕ) :
    pairedDet (GppAdditiveCoupling.mTau τ p) = 1 := by
  rw [pairedDet_eq]
  have hnorm : ‖GppAdditiveCoupling.mTau τ p‖ = 1 := by
    rw [GppAdditiveCoupling.mTau, mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hnorm]
  norm_num

/-- The rotation block of the googly pair at angle `θ`: the prime
shift on the real 2-plane spanned by the conjugate eigenvectors. -/
noncomputable def rotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- **The pair operator has determinant `1` at every angle.** Its
eigenvalues are `exp (±iθ)`; the operator determinant multiplies them
to `1`. Determinant reality/positivity for the pair is therefore
compatible with every centre, and the angle lives in the trace
`2 cos θ` and the antisymmetric part `sin θ`, not the determinant. -/
theorem det_rotation (θ : ℝ) : (rotation θ).det = 1 := by
  rw [rotation, Matrix.det_fin_two_of]
  have h := Real.cos_sq_add_sin_sq θ
  nlinarith [h]

/-! ### Paired Euler / Fredholm factor -/

/-- The paired Euler factor at real weight `lam`: the Fredholm factor
`det (1 - lam V)` over the conjugate pair of eigenvalues `z, conj z`. -/
def eulerPaired (lam : ℝ) (z : ℂ) : ℂ :=
  (1 - (lam : ℂ) * z) * (1 - (lam : ℂ) * starRingEnd ℂ z)

/-- The paired Euler factor is the paired determinant of `1 - lam z`:
the second factor is the conjugate of the first, since `lam` is real. -/
theorem eulerPaired_eq_pairedDet (lam : ℝ) (z : ℂ) :
    eulerPaired lam z = pairedDet (1 - (lam : ℂ) * z) := by
  simp [eulerPaired, pairedDet, map_sub, map_mul]

/-- **The paired Euler factor is a positive real** for `0 ≤ lam < 1`
and unimodular `z`: it is `‖1 - lam z‖ ^ 2 > 0`. Prime-factor
determinant positivity of the paired kind holds on `M_τ` at every
prime and every centre; it is not `DetRay`. -/
theorem eulerPaired_pos {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ r : ℝ, 0 < r ∧ eulerPaired lam z = (r : ℂ) := by
  refine ⟨‖1 - (lam : ℂ) * z‖ ^ 2, ?_, ?_⟩
  · apply pow_pos
    rw [norm_pos_iff]
    intro h
    have h1 : ‖(lam : ℂ) * z‖ = 1 := by
      have : (lam : ℂ) * z = 1 := by
        have h' := congrArg (fun w => w + (lam : ℂ) * z) h
        simpa using h'.symm
      rw [this]
      simp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam0,
      hz, mul_one] at h1
    linarith
  · rw [eulerPaired_eq_pairedDet, pairedDet_eq]

/-! ### One global determinant does not factor -/

/-- **Phases cancel in a global determinant.** At `z = α 2` for
`τ = 1`, the product `z * conj z` lies in the positive ray (it is
`1`), while neither factor's Pfaffian square does: `z ^ 2` is off the
ray at `n = 4`, and so is `(conj z) ^ 2`. Reality or positivity of
one completed determinant value therefore does not imply prime-factor
ray membership; factorisation of the conclusion needs factorisation
of the hypothesis, at every cutoff (`cutoffDetRay_iff`). -/
theorem product_ray_not_factor_ray :
    ∃ z w : ℂ,
      (∃ r : ℝ, 0 ≤ r ∧ (z * w) ^ 2 = (r : ℂ)) ∧
      ¬ (∃ r : ℝ, 0 ≤ r ∧ z ^ 2 = (r : ℂ)) ∧
      ¬ (∃ r : ℝ, 0 ≤ r ∧ w ^ 2 = (r : ℂ)) := by
  refine ⟨GppAdditiveCoupling.mTau 1 2,
    starRingEnd ℂ (GppAdditiveCoupling.mTau 1 2), ?_, ?_, ?_⟩
  · refine ⟨1, zero_le_one, ?_⟩
    have h : GppAdditiveCoupling.mTau 1 2 *
        starRingEnd ℂ (GppAdditiveCoupling.mTau 1 2) = 1 :=
      pairedDet_mTau 1 2
    rw [h]
    norm_num
  · rw [sq_mem_nonneg_ray_iff_im_eq_zero]
    have hpos := channel_mTau_one_two_one_im_pos
    rw [channel] at hpos
    simp only [pow_one] at hpos
    exact ne_of_gt hpos
  · rw [sq_mem_nonneg_ray_iff_im_eq_zero]
    have hpos := channel_mTau_one_two_one_im_pos
    rw [channel] at hpos
    simp only [pow_one] at hpos
    simp only [Complex.conj_im]
    exact neg_ne_zero.mpr (ne_of_gt hpos)

/-! ### Every cutoff: the factorised hypothesis is the anchor -/

/-- Determinant ray membership at every finite cutoff: every partial
product's square lies in the canonical positive ray. This is the
factorised form of a global determinant hypothesis. -/
def CutoffDetRay (z : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, ∃ r : ℝ, 0 ≤ r ∧ (∏ k ∈ Finset.range n, z k) ^ 2 = (r : ℂ)

/-- **All-cutoffs ray membership is factorwise ray membership.**
Forward: successive cutoffs differ by one factor, and the ratio of
two nonnegative reals is a nonnegative real, so each factor's square
is in the ray. Reverse: a product of ray values is in the ray. A
determinant hypothesis strong enough to factor is therefore exactly
`DetRay` at factor strength — the anchor restated, not derived; one
global value (`product_ray_not_factor_ray`) is strictly weaker. -/
theorem cutoffDetRay_iff {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ≠ 0) :
    CutoffDetRay z ↔ ∀ k : ℕ, ∃ r : ℝ, 0 ≤ r ∧ (z k) ^ 2 = (r : ℂ) := by
  constructor
  · intro h k
    obtain ⟨r, hr, hPr⟩ := h k
    obtain ⟨s, hs, hPs⟩ := h (k + 1)
    rw [Finset.prod_range_succ, mul_pow, hPr] at hPs
    have hrpos : 0 < r := by
      rcases hr.eq_or_lt with h0 | hpos
      · exfalso
        have hP : (∏ j ∈ Finset.range k, z j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun j _ => hz j)
        have : (∏ j ∈ Finset.range k, z j) ^ 2 = 0 := by
          rw [hPr, ← h0]
          simp
        exact hP ((pow_eq_zero_iff (two_ne_zero)).mp this)
      · exact hpos
    refine ⟨s / r, div_nonneg hs hr, ?_⟩
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
    have hEq : (z k) ^ 2 = (s : ℂ) / (r : ℂ) := by
      rw [eq_div_iff hrC]
      rw [mul_comm]
      exact hPs
    rw [hEq]
    push_cast
    ring
  · intro h n
    induction n with
    | zero =>
      exact ⟨1, zero_le_one, by simp⟩
    | succ n ih =>
      obtain ⟨r, hr, hPr⟩ := ih
      obtain ⟨s, hs, hzs⟩ := h n
      refine ⟨r * s, mul_nonneg hr hs, ?_⟩
      rw [Finset.prod_range_succ, mul_pow, hPr, hzs]
      push_cast
      ring

/-! ### Continuity in the prime gives a lift, not a common angle -/

/-- The channel path at centre `τ`: `t ↦ exp (i τ t)`, where the
prime channel sits at `t = log p`. This is the continuous extension
of the channel in the prime variable that connectedness of the base
supplies. -/
noncomputable def channelPath (τ : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((τ * t : ℝ) : ℂ))

/-- The channel path is continuous, with continuous angle lift
`t ↦ τ t`, for every centre. -/
theorem continuous_channelPath (τ : ℝ) : Continuous (channelPath τ) := by
  unfold channelPath
  exact Complex.continuous_exp.comp
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))

/-- The channel path passes through the prime channel at `t = log p`. -/
theorem channelPath_apply_log (τ : ℝ) (p : ℕ) :
    channelPath τ (Real.log p) = GppAdditiveCoupling.mTau τ p := rfl

/-- **Continuity does not give a common angle.** At `τ = 1` the
channel path is continuous, its angle lift `t ↦ t` is continuous, it
passes through every prime channel — and no common real form contains
the prime values. Connectedness supplies the lift; a common angle is
constancy of the lift, whose slope is the centre `τ` itself. -/
theorem continuous_path_not_commonRealForm :
    Continuous (channelPath 1) ∧
    Continuous (fun t : ℝ => (1 : ℝ) * t) ∧
    (∀ p : ℕ, channelPath 1 (Real.log p) =
      GppAdditiveCoupling.mTau 1 p) ∧
    ¬ CommonRealForm (GppAdditiveCoupling.mTau 1) :=
  ⟨continuous_channelPath 1, continuous_const.mul continuous_id,
    fun p => channelPath_apply_log 1 p, not_commonRealForm_mTau_one⟩

/-! ### Determinant positivity is weaker than form positivity -/

/-- **Determinant positivity does not imply form positivity.**
`diag (-1, -1)` has determinant `1 > 0` and quadratic-form value
`-1` at the first basis vector: an even number of negative
directions is invisible to the determinant. A sewing determinant
being nonnegative therefore cannot substitute for hybrid form
positivity, let alone for the spectral upper bound that hybrid
positivity itself needs. -/
theorem det_pos_not_form_pos :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, 0 < M.det ∧
      ∃ v : Fin 2 → ℝ, dotProduct v (Matrix.mulVec M v) < 0 := by
  refine ⟨!![-1, 0; 0, -1], ?_, ![1, 0], ?_⟩
  · rw [Matrix.det_fin_two_of]
    norm_num
  · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Controls -/

/-- The flip satisfies `DetRay`: its prime values are real, squares
`1`. Its gate is global compatibility/continuity (and the global
orientation sign), not any determinant clause. -/
theorem detRay_flipChar : DetRay flipChar :=
  detRay_iff_prime_real.mpr (fun p _ => by
    simp only [flipChar]
    split_ifs <;> simp)

/-- The real shift satisfies `DetRay` for every `θ`: its prime values
are positive reals. Unitarity, not determinant positivity, is its
gate. -/
theorem detRay_alphaTheta (θ : ℝ) : DetRay (alphaTheta θ) :=
  detRay_iff_prime_real.mpr (fun p _ => by simp [alphaTheta])

/-! ### The countermodel package -/

/-- **Countermodel.** At `τ = 1`: `K`-invariance holds; the paired
determinant at every prime is `1`; the paired Euler factor at every
prime is a positive real; the channel path through the prime
channels is continuous with continuous angle lift — and `DetRay` and
the common real form both fail. Every paired/global/continuous
determinant datum is present on `M_1` with membership failing at
`n = 4`; the missing clause is the unpaired, factorwise one, at
exactly the strength `cutoffDetRay_iff` prices. -/
theorem mTau_one_determinant_countermodel :
    KInv (GppAdditiveCoupling.mTau 1) ∧
    (∀ p : ℕ, pairedDet (GppAdditiveCoupling.mTau 1 p) = 1) ∧
    (∀ p : ℕ, p.Prime →
      ∃ r : ℝ, 0 < r ∧
        eulerPaired (1 / Real.sqrt p) (GppAdditiveCoupling.mTau 1 p) =
          (r : ℂ)) ∧
    Continuous (channelPath 1) ∧
    ¬ DetRay (GppAdditiveCoupling.mTau 1) ∧
    ¬ CommonRealForm (GppAdditiveCoupling.mTau 1) := by
  refine ⟨kInv_mTau 1, fun p => pairedDet_mTau 1 p, ?_,
    continuous_channelPath 1, not_detRay_mTau_one,
    not_commonRealForm_mTau_one⟩
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hnorm : ‖GppAdditiveCoupling.mTau 1 p‖ = 1 := by
    rw [GppAdditiveCoupling.mTau, mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I _
  apply eulerPaired_pos _ _ hnorm
  · positivity
  · rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    calc (1 : ℝ) = Real.sqrt 1 := (Real.sqrt_one).symm
      _ < Real.sqrt p := Real.sqrt_lt_sqrt zero_le_one hp1

end GppECorrDeterminantSection

#print axioms GppECorrDeterminantSection.pairedDet_eq
#print axioms GppECorrDeterminantSection.pairedDet_mTau
#print axioms GppECorrDeterminantSection.det_rotation
#print axioms GppECorrDeterminantSection.eulerPaired_pos
#print axioms GppECorrDeterminantSection.product_ray_not_factor_ray
#print axioms GppECorrDeterminantSection.cutoffDetRay_iff
#print axioms GppECorrDeterminantSection.continuous_path_not_commonRealForm
#print axioms GppECorrDeterminantSection.det_pos_not_form_pos
#print axioms GppECorrDeterminantSection.detRay_flipChar
#print axioms GppECorrDeterminantSection.detRay_alphaTheta
#print axioms GppECorrDeterminantSection.mTau_one_determinant_countermodel
