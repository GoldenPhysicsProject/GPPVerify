import GppVerify.RiemannHypothesis.ECorrDeterminantSection

/-!
# Separate-hemisphere reality: conjugations, boundary phases, Majorana pair

The determinant lane separated the paired determinant `z * conj z`,
which sewing produces and which is centre-blind, from the unpaired
section `z ^ 2`, whose ray membership is reality at the primes. This
module attacks the remaining construction directly: can one hemisphere
alone carry a real structure — its own conjugation, a boundary
condition at the fixed circle, a Majorana condition on one sheet, a
Pfaffian sign from a spin structure, a boundary state with real
coefficients, an orientation sign saying which side is `+` — whose
descent forces the channel value `α p` real?

The finite models below classify each candidate exactly.

* A conjugation on one sheet is `conjU u z = u * conj z` with
  `‖u‖ = 1`: reflection across a diameter at half the argument of `u`,
  equivalently a phase boundary condition at the fixed circle. Every
  nonzero channel value is fixed by some such conjugation, chosen
  after seeing the value (`exists_conjU_fixed_of_ne_zero`), and on the
  dilation line a boundary phase exists prime by prime at every
  centre (`boundaryPhase_per_prime_mTau`). A *common* boundary phase
  is a common real form (`boundaryPhase_iff_commonRealForm`) and pins
  the centre under global compatibility
  (`tau_eq_zero_of_boundaryPhase_globalCompat`); at `τ = 1` no common
  phase exists, and the two discrete phases `φ = 0, π / 2`
  (Dirichlet/Neumann-type, `u = ±1`) already fail at `p = 2`.
* A Majorana condition on one sheet is commutation of the channel
  operator (multiplication by `z`) with the sheet conjugation. For
  every nonzero `u` this holds exactly when `z` is real, and
  anticommutation exactly when `z` is purely imaginary
  (`majoranaCommute_iff_im`, `majoranaAnti_iff_re`): the choice of
  conjugation cannot help, because `u` cancels. At `τ = 1`, `p = 2`
  the value `exp (i log 2)` has both parts nonzero, so neither
  discrete alternative holds for any sheet conjugation.
* On the googly pair `ℂ × ℂ` with swap-conjugation `pairJ` and pair
  operator `pairV z = diag (z, conj z)`, the intertwining
  `pairJ ∘ pairV z = pairV z ∘ pairJ` is automatic at every `z`
  (`pairJ_pairV`), fixed vectors exist at every `z`, and a fixed
  eigenvector exists exactly when `z` is real
  (`pair_fixed_eigenvector_iff`). Boundary CPT supplies the pair and
  its real form; the eigenvector in the fixed locus is the Majorana
  sector, and it is the anchor.
* Discrete data — orientation sign (which hemisphere is `+`, swapping
  `z` with `conj z`), Pfaffian/spin sign (`z ↦ -z`), and their
  composite — act inside the finite orbit `{±z, ±conj z}`, and
  `DetRay` is invariant under all of them (`detRay_neg`,
  `detRay_conj`). At `τ = 1` every point of the orbit fails `DetRay`
  (`mTau_one_discrete_orbit_not_detRay`): no discrete choice kills
  the continuous centre.
* Boundary-state coefficients `boundaryCoeff τ q = exp (i τ q)` have
  paired product `1` at every centre and every charge, are continuous
  in the modulus `τ`, and at charge `log p` are the prime channels.
  Per-sector coefficient reality is a gauge choice
  (`exists_phase_mul_real_nonneg`): some phase makes any coefficient
  real nonnegative. A common phase is the common real form again.

Controls: the flip and the real shift satisfy the Majorana
commutation at every prime (`majoranaCommute_flipChar`,
`majoranaCommute_alphaTheta`); their gates remain continuity/global
compatibility and unitarity. In the framework's reading Davenport–
Heilbronn has no multiplicative datum, hence no channel operator for a
sheet conjugation to commute with; multiplicativity remains its gate.

Exact scope. Finite-dimensional and coefficient-level models of the
values these constructions would constrain: phase conjugations on
`ℂ`, the two-dimensional googly pair, boundary coefficients at a
charge. No hemisphere Hilbert space, spin structure, boundary state,
or sewing operator is constructed; the constructions are priced by
the finite models, and membership/commutation is classified, not
derived from fold geometry. `s = Δ` regardless; this is the
mechanism layer.

Unconditional. No `sorry`, no axioms beyond the standard three, no
named premises.
-/

namespace GppECorrHemisphereConstruction

open GppAdditiveCoupling GppSewingFormSpec GppSewingAdjunctionIndependence
  GppECorrKleinReality GppECorrDiameterPosition GppECorrOrientedChannels
  GppECorrRealFormLine GppECorrDeterminantSection

/-! ### One-sheet conjugations: reflection across a diameter, phase BC -/

/-- A conjugation on one hemisphere: reflection across the diameter at
half the argument of `u`, equivalently a phase boundary condition at
the fixed circle. For `‖u‖ = 1` it is an antilinear involution. -/
def conjU (u z : ℂ) : ℂ := u * starRingEnd ℂ z

/-- `conjU u` is additive. -/
theorem conjU_add (u z w : ℂ) : conjU u (z + w) = conjU u z + conjU u w := by
  simp [conjU, mul_add]

/-- `conjU u` is antilinear: scalars come out conjugated. -/
theorem conjU_mul (u a z : ℂ) :
    conjU u (a * z) = starRingEnd ℂ a * conjU u z := by
  simp only [conjU, map_mul]
  ring

/-- Unimodular values pair with their conjugate to `1`. -/
theorem mul_conj_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * starRingEnd ℂ z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

/-- For unimodular `z`, `conj z = z⁻¹`. -/
theorem conj_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    starRingEnd ℂ z = z⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [mul_comm]
    exact mul_conj_eq_one_of_norm_eq_one hz)

/-- For unimodular `u`, `conjU u` is an involution: a real structure
on the sheet. -/
theorem conjU_involutive {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    conjU u (conjU u z) = z := by
  have h : u * starRingEnd ℂ u = 1 :=
    mul_conj_eq_one_of_norm_eq_one hu
  simp only [conjU, map_mul, Complex.conj_conj]
  calc u * (starRingEnd ℂ u * z) = (u * starRingEnd ℂ u) * z := by ring
    _ = z := by rw [h, one_mul]

/-- **Per-channel conjugation is vacuous.** Every nonzero value is
fixed by some one-sheet conjugation, with the phase chosen after
seeing the value: a hemisphere can always carry *a* real structure
adapted to its datum. The content is in a conjugation fixed before,
or common across, the channels. -/
theorem exists_conjU_fixed_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ z = conjU u z := by
  refine ⟨z / starRingEnd ℂ z, ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, div_self]
    exact norm_ne_zero_iff.mpr hz
  · have hconj : starRingEnd ℂ z ≠ 0 := by
      simpa using hz
    simp [conjU, div_mul_cancel₀ z hconj]

/-- A common boundary phase: one phase boundary condition
`α p = exp (2 i φ) * conj (α p)` at every prime, the boundary
condition at the fixed circle imposed on the channel values with a
single `φ`. -/
def BoundaryPhase (φ : ℝ) (α : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime →
    α p = conjU (Complex.exp ((2 * φ : ℝ) * Complex.I)) (α p)

/-- On the dilation line a boundary phase exists prime by prime at
every centre: `φ = τ log p` adapts the diameter to the channel.
Per-prime boundary conditions constrain nothing. -/
theorem boundaryPhase_per_prime_mTau (τ : ℝ) (p : ℕ) :
    ∃ φ : ℝ, GppAdditiveCoupling.mTau τ p =
      conjU (Complex.exp ((2 * φ : ℝ) * Complex.I))
        (GppAdditiveCoupling.mTau τ p) := by
  refine ⟨τ * Real.log p, ?_⟩
  rw [conjU, conj_mTau, GppAdditiveCoupling.mTau,
    GppAdditiveCoupling.mTau, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **A common boundary phase is a common real form.** The fixed line
of `conjU (exp (2 i φ))` is the real form at angle `φ`: a phase
boundary condition with one phase for all primes is exactly the
common-angle clause, neither weaker nor stronger. -/
theorem boundaryPhase_iff_commonRealForm {α : ℕ → ℂ} :
    (∃ φ : ℝ, BoundaryPhase φ α) ↔ CommonRealForm α := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun p hp => ?_⟩
    set e : ℂ := Complex.exp ((φ : ℂ) * Complex.I) with he
    have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
    have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm]; norm_num)
    have hconj_e : starRingEnd ℂ e = e⁻¹ :=
      conj_eq_inv_of_norm_eq_one he_norm
    have hsq : Complex.exp ((2 * φ : ℝ) * Complex.I) = e ^ 2 := by
      rw [he, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hfix := hφ p hp
    rw [conjU, hsq] at hfix
    -- `e⁻¹ * α p` is real: it equals its conjugate.
    have hreal : (e⁻¹ * α p).im = 0 := by
      have hcc : starRingEnd ℂ (e⁻¹ * α p) = e⁻¹ * α p := by
        rw [map_mul, map_inv₀, hconj_e, inv_inv]
        calc e * starRingEnd ℂ (α p)
            = e⁻¹ * (e ^ 2 * starRingEnd ℂ (α p)) := by
              field_simp
          _ = e⁻¹ * α p := by rw [← hfix]
      have := congrArg Complex.im hcc
      simp only [Complex.conj_im] at this
      linarith
    refine ⟨(e⁻¹ * α p).re, ?_⟩
    have hval : e⁻¹ * α p = ((e⁻¹ * α p).re : ℂ) := by
      apply Complex.ext <;> simp [hreal]
    calc α p = e * (e⁻¹ * α p) := by field_simp
      _ = e * ((e⁻¹ * α p).re : ℂ) := congrArg (e * ·) hval
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun p hp => ?_⟩
    obtain ⟨r, hr⟩ := hφ p hp
    set e : ℂ := Complex.exp ((φ : ℂ) * Complex.I) with he
    have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
    have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm]; norm_num)
    have hconj_e : starRingEnd ℂ e = e⁻¹ :=
      conj_eq_inv_of_norm_eq_one he_norm
    have hsq : Complex.exp ((2 * φ : ℝ) * Complex.I) = e ^ 2 := by
      rw [he, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [conjU, hsq, hr]
    simp only [map_mul, hconj_e, Complex.conj_ofReal]
    field_simp

/-- **A common boundary phase pins the centre** under global
compatibility, by the common-real-form pin. The phase need not be
known; commonality across primes is the content. -/
theorem tau_eq_zero_of_boundaryPhase_globalCompat {α : ℕ → ℂ} {τ : ℝ}
    (h : GlobalCompat α τ) (hphase : ∃ φ : ℝ, BoundaryPhase φ α) :
    τ = 0 :=
  tau_eq_zero_of_commonRealForm_globalCompat h
    (boundaryPhase_iff_commonRealForm.mp hphase)

/-- At `τ = 1` no common boundary phase exists. -/
theorem not_boundaryPhase_mTau_one :
    ¬ ∃ φ : ℝ, BoundaryPhase φ (GppAdditiveCoupling.mTau 1) := by
  intro hphase
  have hτ := tau_eq_zero_of_boundaryPhase_globalCompat
    (globalCompat_mTau 1) hphase
  norm_num at hτ

/-- The discrete boundary phase `φ = 0` (`u = 1`, Neumann-type) fails
on `M_1` already at `p = 2`: it is reality of the channel value. -/
theorem not_boundaryPhase_zero_mTau_one :
    ¬ BoundaryPhase 0 (GppAdditiveCoupling.mTau 1) := by
  intro h
  have h2 := h 2 Nat.prime_two
  simp only [conjU] at h2
  norm_num at h2
  have him : (GppAdditiveCoupling.mTau 1 2).im = 0 := by
    have := congrArg Complex.im h2
    simp at this
    linarith
  have hpos := channel_mTau_one_two_one_im_pos
  rw [channel] at hpos
  simp only [pow_one] at hpos
  linarith

/-- The discrete boundary phase `φ = π / 2` (`u = -1`,
Dirichlet-type) fails on `M_1` already at `p = 2`: it is pure
imaginarity of the channel value, and `Re (α 2) > 0`. -/
theorem not_boundaryPhase_pi_div_two_mTau_one :
    ¬ BoundaryPhase (Real.pi / 2) (GppAdditiveCoupling.mTau 1) := by
  intro h
  have h2 := h 2 Nat.prime_two
  have hexp : Complex.exp ((2 * (Real.pi / 2) : ℝ) * Complex.I) = -1 := by
    have h1 : (2 * (Real.pi / 2) : ℝ) = Real.pi := by ring
    rw [h1]
    have h2' : ((Real.pi : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
      ring
    rw [h2', Complex.exp_pi_mul_I]
  rw [conjU, hexp] at h2
  simp only [neg_mul, one_mul] at h2
  have hre : (GppAdditiveCoupling.mTau 1 2).re = 0 := by
    have := congrArg Complex.re h2
    simp at this
    linarith
  have hpos := channel_mTau_one_two_one_re_pos
  rw [channel] at hpos
  simp only [pow_one] at hpos
  linarith

/-! ### Majorana condition on one sheet -/

/-- The Majorana condition on one sheet: the channel operator
(multiplication by `z`) commutes with the sheet conjugation
`conjU u`. -/
def MajoranaCommute (u z : ℂ) : Prop :=
  ∀ w : ℂ, conjU u (z * w) = z * conjU u w

/-- The anti-Majorana alternative: the channel operator
anticommutes with the sheet conjugation. -/
def MajoranaAnti (u z : ℂ) : Prop :=
  ∀ w : ℂ, conjU u (z * w) = - (z * conjU u w)

/-- **Majorana commutation is reality, for every sheet conjugation.**
The phase `u` cancels: no choice of diameter, boundary phase, or
real structure on one hemisphere makes a non-real channel value
commute with the conjugation. -/
theorem majoranaCommute_iff_im {u z : ℂ} (hu : u ≠ 0) :
    MajoranaCommute u z ↔ z.im = 0 := by
  constructor
  · intro h
    have h1 := h 1
    have hconj : starRingEnd ℂ z = z :=
      mul_left_cancel₀ hu (by simpa [conjU, mul_comm z u] using h1)
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  · intro him w
    have hconj : starRingEnd ℂ z = z := by
      apply Complex.ext <;> simp [him]
    simp [conjU, map_mul, hconj, mul_assoc, mul_comm z]

/-- **Anti-Majorana is pure imaginarity, for every sheet
conjugation.** The discrete commute/anticommute alternative selects
the real or imaginary axis; it does not select a point of either. -/
theorem majoranaAnti_iff_re {u z : ℂ} (hu : u ≠ 0) :
    MajoranaAnti u z ↔ z.re = 0 := by
  constructor
  · intro h
    have h1 := h 1
    have hconj : starRingEnd ℂ z = -z :=
      mul_left_cancel₀ hu (by simpa [conjU, mul_comm z u] using h1)
    have := congrArg Complex.re hconj
    simp only [Complex.conj_re, Complex.neg_re] at this
    linarith
  · intro hre w
    have hconj : starRingEnd ℂ z = -z := by
      apply Complex.ext <;> simp [hre]
    simp [conjU, map_mul, hconj]
    ring

/-- At `τ = 1`, `p = 2` the Majorana condition fails for every sheet
conjugation: `Im (α 2) > 0`. The located step of any one-sheet
Majorana derivation is this commutation. -/
theorem not_majoranaCommute_mTau_one_two {u : ℂ} (hu : u ≠ 0) :
    ¬ MajoranaCommute u (GppAdditiveCoupling.mTau 1 2) := by
  rw [majoranaCommute_iff_im hu]
  have hpos := channel_mTau_one_two_one_im_pos
  rw [channel] at hpos
  simp only [pow_one] at hpos
  exact ne_of_gt hpos

/-- At `τ = 1`, `p = 2` the anti-Majorana alternative also fails for
every sheet conjugation: `Re (α 2) > 0`. The discrete alternative
does not rescue the construction. -/
theorem not_majoranaAnti_mTau_one_two {u : ℂ} (hu : u ≠ 0) :
    ¬ MajoranaAnti u (GppAdditiveCoupling.mTau 1 2) := by
  rw [majoranaAnti_iff_re hu]
  have hpos := channel_mTau_one_two_one_re_pos
  rw [channel] at hpos
  simp only [pow_one] at hpos
  exact ne_of_gt hpos

/-! ### The googly pair: fixed form automatic, fixed eigenvector is reality -/

/-- Swap-conjugation on the googly pair: boundary CPT exchanging the
two hemispheres. Its fixed locus is the `K`-real form of the pair. -/
def pairJ (v : ℂ × ℂ) : ℂ × ℂ :=
  (starRingEnd ℂ v.2, starRingEnd ℂ v.1)

/-- The prime-shift operator on the googly pair: eigenvalues
`z, conj z`, one per hemisphere. -/
def pairV (z : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (z * v.1, starRingEnd ℂ z * v.2)

/-- `pairJ` is an involution. -/
theorem pairJ_involutive (v : ℂ × ℂ) : pairJ (pairJ v) = v := by
  simp [pairJ]

/-- **Intertwining is automatic.** The pair operator commutes with
boundary CPT at every channel value `z`: the googly pair with its
real form exists at every centre. -/
theorem pairJ_pairV (z : ℂ) (v : ℂ × ℂ) :
    pairJ (pairV z v) = pairV z (pairJ v) := by
  simp [pairJ, pairV, mul_comm]

/-- Fixed vectors of the pair real form exist at every `z`:
`(1, 1)` is `pairJ`-fixed. Existence of the real form and of fixed
vectors is not the Majorana sector. -/
theorem pairJ_fixed_one : pairJ (1, 1) = (1, 1) := by
  simp [pairJ]

/-- **A fixed eigenvector is reality.** The pair operator has a
nonzero eigenvector in the `pairJ`-fixed locus, with eigenvalue
`lam`, exactly when `z` is real (and then `lam = z`): a
one-dimensional real eigenspace inside the googly pair is the
Majorana sector, and selecting it is selecting `Im z = 0`. -/
theorem pair_fixed_eigenvector_iff {z : ℂ} :
    (∃ v : ℂ × ℂ, ∃ lam : ℂ, v ≠ 0 ∧ pairJ v = v ∧
      pairV z v = (lam * v.1, lam * v.2)) ↔ z.im = 0 := by
  constructor
  · rintro ⟨⟨x, y⟩, lam, hv, hfix, heig⟩
    simp only [pairJ, Prod.mk.injEq] at hfix
    simp only [pairV, Prod.mk.injEq] at heig
    obtain ⟨hy, -⟩ := hfix
    obtain ⟨h1, h2⟩ := heig
    have hx : x ≠ 0 := by
      intro hx0
      apply hv
      have hy0 : y = 0 := by
        have : starRingEnd ℂ y = 0 := by rw [hy, hx0]
        simpa using this
      simp [hx0, hy0]
    have hy0 : y ≠ 0 := by
      intro hy00
      apply hx
      rw [← hy, hy00]
      simp
    have hlam1 : lam = z := by
      apply mul_right_cancel₀ hx
      exact h1.symm
    have hlam2 : lam = starRingEnd ℂ z := by
      apply mul_right_cancel₀ hy0
      exact h2.symm
    have hconj : starRingEnd ℂ z = z := by rw [← hlam2, hlam1]
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  · intro him
    have hconj : starRingEnd ℂ z = z := by
      apply Complex.ext <;> simp [him]
    refine ⟨(1, 1), z, by simp, pairJ_fixed_one, ?_⟩
    simp [pairV, hconj]

/-! ### Discrete data: orientation, spin/Pfaffian sign, hemisphere choice -/

/-- `DetRay` is invariant under the Pfaffian/spin sign `α ↦ -α`:
the square does not see the sign. -/
theorem detRay_neg {α : ℕ → ℂ} :
    DetRay (fun n => -α n) ↔ DetRay α := by
  constructor <;> intro h p hp
  · obtain ⟨r, hr, hsq⟩ := h p hp
    exact ⟨r, hr, by simpa using hsq⟩
  · obtain ⟨r, hr, hsq⟩ := h p hp
    exact ⟨r, hr, by simpa using hsq⟩

/-- `DetRay` is invariant under hemisphere exchange
`α ↦ conj α` (which side is called `+`): the conjugate square is in
the ray exactly when the square is. -/
theorem detRay_conj {α : ℕ → ℂ} :
    DetRay (fun n => starRingEnd ℂ (α n)) ↔ DetRay α := by
  constructor <;> intro h p hp
  · obtain ⟨r, hr, hsq⟩ := h p hp
    refine ⟨r, hr, ?_⟩
    have hcc := congrArg (starRingEnd ℂ) hsq
    simpa using hcc
  · obtain ⟨r, hr, hsq⟩ := h p hp
    refine ⟨r, hr, ?_⟩
    rw [← map_pow, hsq]
    simp

/-- **The discrete orbit does not reach the ray.** At `τ = 1` every
point of the orbit under orientation sign, spin/Pfaffian sign, and
their composite fails `DetRay`: discrete hemisphere data cannot kill
the continuous centre, because the clause that pins is invariant
under all of them and false at the centre. -/
theorem mTau_one_discrete_orbit_not_detRay :
    ¬ DetRay (fun n => -GppAdditiveCoupling.mTau 1 n) ∧
    ¬ DetRay (fun n => starRingEnd ℂ (GppAdditiveCoupling.mTau 1 n)) ∧
    ¬ DetRay (fun n => -starRingEnd ℂ (GppAdditiveCoupling.mTau 1 n)) := by
  refine ⟨fun h => not_detRay_mTau_one (detRay_neg.mp h),
    fun h => not_detRay_mTau_one (detRay_conj.mp h), fun h => ?_⟩
  exact not_detRay_mTau_one
    (detRay_conj.mp (detRay_neg.mp h))

/-! ### Boundary-state coefficients: paired product, gauge reality -/

/-- A boundary-state coefficient at charge `q` and modulus `τ`:
the Wilson-line phase `exp (i τ q)`. At charge `log p` it is the
prime channel. -/
noncomputable def boundaryCoeff (τ q : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((τ * q : ℝ) : ℂ))

/-- The boundary coefficient at charge `log p` is the prime channel
of the dilation line. -/
theorem boundaryCoeff_log (τ : ℝ) (p : ℕ) :
    boundaryCoeff τ (Real.log p) = GppAdditiveCoupling.mTau τ p := rfl

/-- The paired boundary coefficient is `1` at every modulus and
every charge: the Ishibashi pairing of a coefficient with its
conjugate is centre-blind. -/
theorem boundaryCoeff_paired (τ q : ℝ) :
    boundaryCoeff τ q * starRingEnd ℂ (boundaryCoeff τ q) = 1 := by
  exact mul_conj_eq_one_of_norm_eq_one
    (Complex.norm_exp_I_mul_ofReal _)

/-- Boundary coefficients are continuous in the modulus `τ`: a
discrete boundary label with a continuous modulus (Wilson line /
boundary position) is a model of all the paired boundary data at
every centre. -/
theorem continuous_boundaryCoeff (q : ℝ) :
    Continuous (fun τ : ℝ => boundaryCoeff τ q) := by
  unfold boundaryCoeff
  continuity

/-- **Per-sector coefficient reality is gauge.** Some phase makes
any boundary coefficient real nonnegative; reality of Cardy-type
coefficients sector by sector constrains nothing. A common phase
across sectors is the common real form. -/
theorem exists_phase_mul_real_nonneg (b : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ u * b = (r : ℂ) := by
  obtain ⟨φ, r, hr, hb⟩ := exists_inPositiveRay b
  refine ⟨Complex.exp (-((φ : ℂ) * Complex.I)), ?_, r, hr, ?_⟩
  · have : Complex.exp (-((φ : ℂ) * Complex.I)) =
        Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
      congr 1
      push_cast
      ring
    rw [this]
    exact Complex.norm_exp_ofReal_mul_I _
  · rw [hb, ← mul_assoc, ← Complex.exp_add]
    simp

/-- The same discrete orientation label is compatible with both
centres: paired boundary coefficients are `1` at every `τ`,
`DetRay` holds at `τ = 0` and fails at `τ = 1`. A discrete datum
does not kill a continuous modulus it does not constrain. -/
theorem discrete_label_not_pin :
    (∀ τ : ℝ, ∀ p : ℕ,
      boundaryCoeff τ (Real.log p) *
        starRingEnd ℂ (boundaryCoeff τ (Real.log p)) = 1) ∧
    DetRay (GppAdditiveCoupling.mTau 0) ∧
    ¬ DetRay (GppAdditiveCoupling.mTau 1) := by
  refine ⟨fun τ p => boundaryCoeff_paired τ _, ?_,
    not_detRay_mTau_one⟩
  intro p _
  refine ⟨1, by norm_num, ?_⟩
  simp [GppAdditiveCoupling.mTau]

/-! ### Controls -/

/-- The flip satisfies the Majorana commutation at every prime:
separate-hemisphere reality does not kill it; continuity/global
compatibility does. -/
theorem majoranaCommute_flipChar (p : ℕ) :
    MajoranaCommute 1 (flipChar p) := by
  rw [majoranaCommute_iff_im one_ne_zero]
  simp only [flipChar]
  split_ifs <;> simp

/-- The real shift satisfies the Majorana commutation at every
prime: hemisphere reality does not kill it; unitarity does. -/
theorem majoranaCommute_alphaTheta (θ : ℝ) (p : ℕ) :
    MajoranaCommute 1 (alphaTheta θ p) := by
  rw [majoranaCommute_iff_im one_ne_zero]
  simp [alphaTheta]

/-! ### Countermodel package -/

/-- **Countermodel.** At `τ = 1` the hemisphere constructions are
all present and the descent clause fails at located channels:
composite `K`-invariance holds; a boundary phase exists prime by
prime; the googly pair intertwines with boundary CPT at every prime
and has fixed vectors; paired boundary coefficients are `1`; and
no common boundary phase exists, the discrete phases `0, π / 2`
fail at `p = 2`, Majorana commutation and anticommutation fail at
`p = 2` for every sheet conjugation, the discrete
orientation/spin orbit fails `DetRay`, and `DetRay` itself fails at
`n = 4`. Separate-hemisphere reality is the missing clause, at
exactly the strength classified above. -/
theorem mTau_one_hemisphere_countermodel :
    KInv (GppAdditiveCoupling.mTau 1) ∧
    (∀ p : ℕ, ∃ φ : ℝ, GppAdditiveCoupling.mTau 1 p =
      conjU (Complex.exp ((2 * φ : ℝ) * Complex.I))
        (GppAdditiveCoupling.mTau 1 p)) ∧
    (∀ p : ℕ, pairJ (pairV (GppAdditiveCoupling.mTau 1 p) (1, 1)) =
      pairV (GppAdditiveCoupling.mTau 1 p) (pairJ (1, 1))) ∧
    (∀ p : ℕ, boundaryCoeff 1 (Real.log p) *
      starRingEnd ℂ (boundaryCoeff 1 (Real.log p)) = 1) ∧
    ¬ (∃ φ : ℝ, BoundaryPhase φ (GppAdditiveCoupling.mTau 1)) ∧
    ¬ BoundaryPhase 0 (GppAdditiveCoupling.mTau 1) ∧
    ¬ BoundaryPhase (Real.pi / 2) (GppAdditiveCoupling.mTau 1) ∧
    (∀ u : ℂ, u ≠ 0 →
      ¬ MajoranaCommute u (GppAdditiveCoupling.mTau 1 2)) ∧
    (∀ u : ℂ, u ≠ 0 →
      ¬ MajoranaAnti u (GppAdditiveCoupling.mTau 1 2)) ∧
    ¬ DetRay (GppAdditiveCoupling.mTau 1) := by
  exact ⟨kInv_mTau 1,
    fun p => boundaryPhase_per_prime_mTau 1 p,
    fun p => pairJ_pairV _ _,
    fun p => boundaryCoeff_paired 1 _,
    not_boundaryPhase_mTau_one,
    not_boundaryPhase_zero_mTau_one,
    not_boundaryPhase_pi_div_two_mTau_one,
    fun _ hu => not_majoranaCommute_mTau_one_two hu,
    fun _ hu => not_majoranaAnti_mTau_one_two hu,
    not_detRay_mTau_one⟩

end GppECorrHemisphereConstruction

#print axioms GppECorrHemisphereConstruction.exists_conjU_fixed_of_ne_zero
#print axioms GppECorrHemisphereConstruction.boundaryPhase_per_prime_mTau
#print axioms GppECorrHemisphereConstruction.boundaryPhase_iff_commonRealForm
#print axioms GppECorrHemisphereConstruction.tau_eq_zero_of_boundaryPhase_globalCompat
#print axioms GppECorrHemisphereConstruction.not_boundaryPhase_zero_mTau_one
#print axioms GppECorrHemisphereConstruction.not_boundaryPhase_pi_div_two_mTau_one
#print axioms GppECorrHemisphereConstruction.majoranaCommute_iff_im
#print axioms GppECorrHemisphereConstruction.majoranaAnti_iff_re
#print axioms GppECorrHemisphereConstruction.pairJ_pairV
#print axioms GppECorrHemisphereConstruction.pair_fixed_eigenvector_iff
#print axioms GppECorrHemisphereConstruction.mTau_one_discrete_orbit_not_detRay
#print axioms GppECorrHemisphereConstruction.boundaryCoeff_paired
#print axioms GppECorrHemisphereConstruction.exists_phase_mul_real_nonneg
#print axioms GppECorrHemisphereConstruction.discrete_label_not_pin
#print axioms GppECorrHemisphereConstruction.mTau_one_hemisphere_countermodel
