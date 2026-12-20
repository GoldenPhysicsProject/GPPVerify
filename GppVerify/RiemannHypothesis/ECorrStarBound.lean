import GppVerify.RiemannHypothesis.ECorrDeterminantSection

/-!
# The spectral upper bound (★): threshold classification

Hybrid positivity `B_τ ≥ 0` on all windows forces the centre `τ = 0`
only together with the spectral upper bound (★): the averaged
untwisted form on the modulated packet family tends to `0`, against a
quantitative archimedean surplus. This module prices, at exact scope,
what kind of sewing output could supply (★), by classifying every
candidate bound by its constant.

The identity is `B_τ(packet) = avg + surplus`, where `avg` is the
average of the untwisted form on the two modulations and
`surplus ≤ -margin τ`, with the guaranteed margin
`margin τ = 8τ²/(1 + 4τ²)` (half the centre surplus bound
`16τ²/(1 + 4τ²)`); the packet identity and the surplus bound are
supplied by the hybrid lane, and here `margin` is the scalar
function of `τ` that enters the threshold arithmetic. The classification is a sharp threshold in the
constant of any proposed upper bound `avg ≤ C`:

* If `C < margin τ`, hybrid positivity fails
  (`hybrid_neg_of_avg_lt_margin`).
* If `C ≥ margin τ`, the scalar countermodel `avg = C`,
  `surplus = -margin τ` has nonnegative sum (`threshold_sharp`, stated
  for abstract reals `C` and `m`, with `m = margin τ` at the
  application). This is the scalar shadow of the `C‖·‖²` countermodel
  of the hybrid lane, whose reading is that positivity of the
  untwisted form, the identity, and the surplus are all present and
  only the prime-side identification — the spectral weight being the
  zero-gap distribution rather than the constant `C` — is absent.
* Reflection positivity, Gram positivity, and complete positivity of
  a sewing channel, without a normalisation, give no constant at
  all: the scaled Gram matrix `C • I` is positive for every `C ≥ 0`
  with form value `C` at a unit vector (`positivity_no_upper_bound`),
  and the Kraus channel `M ↦ K M K` with `K = √C • I` is `C • M`
  (`krausChannel_eq`), preserving form positivity at every scale
  (`krausChannel_preserves_form_pos`). Scaling is the obstruction:
  these are lower-bound (positivity) notions, and (★) is an upper
  bound.
* A normalised contraction bound `avg ≤ 1` would bite only above a
  threshold centre: `1 < margin τ ↔ 1/2 < |τ|`
  (`one_lt_margin_iff`). At `τ = 1` the guaranteed margin is `8/5`,
  so a packet contraction bound would exclude `M_1`; at `τ = 1/4`
  the margin is `2/5 < 1`, so it would not exclude `M_{1/4}`. For
  every fixed `C > 0` there are nonzero centres with
  `margin τ < C` (`exists_small_margin`): no fixed-constant bound
  excludes all `τ ≠ 0`. (★) is exactly the bound with constant
  tending to `0` along the packet family, and that vanishing is the
  zero-gap content, not a normalisation.
* Finite prime packets do not supply (★) either. The truncated
  spectral weight at a packet centre (archimedean face minus the
  prime lags `2, 3, …` up to a cutoff) is a fixed negative number,
  while the full form is nonnegative under ARP and tends to `0`
  under (★); hence the prime tail beyond any cutoff must cancel the
  truncated weight, to within the (★) error
  (`tail_cancels_truncated`, `star_iff_tail_cancels`). The
  cancellation is, in the hybrid lane's reading, the
  explicit-formula/zero-location content; the module proves the
  scalar equivalence (`star_iff_tail_cancels`) and nothing about
  `p = 2, 3` packets themselves.

Controls: the flip and the real shift satisfy the paired/determinant
clauses (`detRay_flipChar`, `detRay_alphaTheta` in the determinant
module), and their gates are continuity and unitarity. In the
framework's reading Davenport–Heilbronn has no multiplicative datum.
None of the bounds classified here is their gate, and in the hybrid
lane's reading the gate for `M_τ` is exactly the vanishing constant
in (★).

Exact scope. Finite-dimensional and scalar algebra: the threshold in
the constant of an upper bound, scaled Gram/Kraus models of
reflection positivity and complete positivity, the contraction
threshold, and the tail-cancellation equivalence. No sewing operator,
channel, or spectral measure is constructed; the candidates are
priced by the finite models of the bounds they would produce. The
packet family, the surplus bound, and the derivation of (★) from the
zero-sum representation are the analytic inputs named in the hybrid
lane; this module shows no positivity-type sewing output replaces
them. `s = Δ` regardless; this is the mechanism layer.

Unconditional. No `sorry`, no axioms beyond the standard three, no
named premises.
-/

namespace GppECorrStarBound

open GppECorrDeterminantSection

/-! ### The sharp threshold in the constant of an upper bound -/

/-- The guaranteed surplus margin at centre `τ`: half the centre
surplus bound `16τ²/(1 + 4τ²)`, so the packet surplus is at most
`-margin τ`. -/
noncomputable def margin (τ : ℝ) : ℝ := 8 * τ ^ 2 / (1 + 4 * τ ^ 2)

/-- **An upper bound below the margin kills hybrid positivity.**
If the averaged untwisted form on the packet is at most `C`, the
surplus is at most `-m`, and `C < m`, then the hybrid value
`avg + surplus` is negative. This is the direction (★) is spent in:
(★) is the case `C → 0` along the packet family, below every fixed
margin `margin τ > 0` for `τ ≠ 0`. -/
theorem hybrid_neg_of_avg_lt_margin {avg surplus C m : ℝ}
    (havg : avg ≤ C) (hsurplus : surplus ≤ -m) (hCm : C < m) :
    avg + surplus < 0 := by
  linarith

/-- **An upper bound at or above the margin does not kill hybrid
positivity.** With `avg = C` (the `C‖·‖²` countermodel value on a
unit packet) and surplus bounded below by `-M ≤ C`, the hybrid value
is nonnegative. For abstract reals the arithmetic is the scalar
shadow of the hybrid lane's countermodel, whose reading is that only
the prime-side identification of the untwisted form is absent. -/
theorem hybrid_nonneg_countermodel {surplus C M : ℝ}
    (hsurplus : -M ≤ surplus) (hMC : M ≤ C) :
    0 ≤ C + surplus := by
  linarith

/-- **The threshold is sharp.** For every constant `C` and margin
`m`: below the margin every admissible hybrid value is negative, and
at or above the margin there is an admissible surplus value making
the hybrid value nonnegative. Any proposed derivation of (★) from
sewing must therefore produce a constant below `margin τ` for the
centre in question — and, since `margin τ → 0` as `τ → 0`
(`exists_small_margin`), a constant tending to `0` along packets to
exclude every nonzero centre. -/
theorem threshold_sharp (C m : ℝ) :
    (C < m → ∀ avg surplus : ℝ, avg ≤ C → surplus ≤ -m →
      avg + surplus < 0) ∧
    (m ≤ C → ∃ surplus : ℝ, surplus = -m ∧ 0 ≤ C + surplus) := by
  constructor
  · intro hCm avg surplus havg hsurplus
    exact hybrid_neg_of_avg_lt_margin havg hsurplus hCm
  · intro hmC
    exact ⟨-m, rfl, by linarith⟩

/-! ### Positivity-type sewing outputs give no constant: scaling -/

/-- The scaled Gram matrix `C • I` on the two-dimensional packet
space: the finite model of a reflection-positive Gram operator, or
of the form operator of a completely positive sewing channel,
without normalisation. -/
noncomputable def scaledGram (C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  C • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- The scaled Gram form value is `C` times the squared norm:
positive for every `C ≥ 0`, at every scale. -/
theorem scaledGram_form (C : ℝ) (v : Fin 2 → ℝ) :
    dotProduct v (Matrix.mulVec (scaledGram C) v) =
      C * (v 0 ^ 2 + v 1 ^ 2) := by
  simp [scaledGram, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **Reflection/Gram positivity gives no upper bound.** For every
proposed bound `B` there is a positive Gram form whose value at a
unit vector exceeds `B`. Positivity is a lower-bound notion and (★)
is an upper bound; the scaled Gram matrix `C • I` is the finite model
of reflection, Gram, and determinant positivity, and it supplies no
constant. -/
theorem positivity_no_upper_bound (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ v : Fin 2 → ℝ,
        0 ≤ dotProduct v (Matrix.mulVec (scaledGram C) v)) ∧
      B < dotProduct ![1, 0] (Matrix.mulVec (scaledGram C) ![1, 0]) := by
  refine ⟨|B| + 1, by positivity, ?_, ?_⟩
  · intro v
    rw [scaledGram_form]
    positivity
  · rw [scaledGram_form]
    simp
    have h : B ≤ |B| := le_abs_self B
    linarith

/-- The Kraus channel with single Kraus operator `K = √C • I`:
`M ↦ K * M * K`. Completely positive by construction, at every
scale `C ≥ 0`. -/
noncomputable def krausChannel (C : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt C • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * M *
    (Real.sqrt C • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- **The Kraus channel is scaling.** For `C ≥ 0`,
`krausChannel C M = C • M`: complete positivity is preserved under
arbitrary positive scaling, so a completely positive sewing channel
without a normalisation (such as contractivity, an extra clause)
carries no bound constant. -/
theorem krausChannel_eq {C : ℝ} (hC : 0 ≤ C)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    krausChannel C M = C • M := by
  simp only [krausChannel, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  rw [smul_smul, Real.mul_self_sqrt hC]

/-- **The Kraus channel preserves form positivity at every scale.**
If `M` has nonnegative form values, so does `krausChannel C M` for
every `C ≥ 0` — including scales far above any surplus margin, where
`threshold_sharp` shows hybrid positivity survives at `τ ≠ 0`.
Complete positivity of the sewing channel therefore does not supply
(★); a contractivity normalisation would be an additional clause,
priced by `one_lt_margin_iff`. -/
theorem krausChannel_preserves_form_pos {C : ℝ} (hC : 0 ≤ C)
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ v : Fin 2 → ℝ, 0 ≤ dotProduct v (Matrix.mulVec M v)) :
    ∀ v : Fin 2 → ℝ,
      0 ≤ dotProduct v (Matrix.mulVec (krausChannel C M) v) := by
  intro v
  rw [krausChannel_eq hC, Matrix.smul_mulVec, dotProduct_smul]
  exact mul_nonneg hC (hM v)

/-! ### A normalised contraction bound bites only above a threshold -/

/-- The margin is below `2` at every centre: even the strongest
surplus margin is a finite constant, so a countermodel constant
`C ≥ 2` defeats the guaranteed-margin argument at every centre
(the exact surplus is larger, but still a fixed finite number at
each centre). -/
theorem margin_lt_two (τ : ℝ) : margin τ < 2 := by
  rw [margin, div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + 4 * τ ^ 2)]
  nlinarith [sq_nonneg τ]

/-- The margin is positive at every nonzero centre. -/
theorem margin_pos {τ : ℝ} (hτ : τ ≠ 0) : 0 < margin τ := by
  rw [margin]
  positivity

/-- **The contraction threshold.** A normalised bound `avg ≤ 1`
(a contractive sewing channel, a reflection-positive contraction)
beats the guaranteed margin exactly when `1/2 < |τ|`. The margin
argument would then exclude `M_1` and every centre with `|τ| > 1/2`,
and does not exclude any centre with `|τ| ≤ 1/2`. Contractivity is therefore at most a
large-centre bound; the small-centre content of (★) — a constant
tending to `0` — is not a normalisation. -/
theorem one_lt_margin_iff (τ : ℝ) : 1 < margin τ ↔ 1 / 2 < |τ| := by
  rw [margin, one_lt_div (by positivity : (0 : ℝ) < 1 + 4 * τ ^ 2)]
  constructor
  · intro h
    have h2 : (1 / 2 : ℝ) ^ 2 < |τ| ^ 2 := by
      rw [sq_abs]
      nlinarith
    have := sq_lt_sq.mp h2
    simpa using this
  · intro h
    have h2 : (1 / 2 : ℝ) ^ 2 < |τ| ^ 2 := by
      apply sq_lt_sq.mpr
      simpa using h
    rw [sq_abs] at h2
    nlinarith

/-- At `τ = 1` the guaranteed margin is `8/5 > 1`: the smallest
centre at which a contraction bound bites with room to spare, and
the cheapest falsifier `M_1` is on the excluded side of a
contraction bound — but not of positivity, complete positivity, or
reflection positivity without normalisation
(`positivity_no_upper_bound`, `krausChannel_preserves_form_pos`). -/
theorem margin_one : margin 1 = 8 / 5 := by
  norm_num [margin]

/-- At `τ = 1/4` the guaranteed margin is `2/5 < 1`: a contraction
bound does not exclude `M_{1/4}`. The bound that excludes every
nonzero centre must have constant below `margin τ` for each `τ`,
hence tending to `0` with `τ` — the vanishing in (★). -/
theorem margin_quarter : margin (1 / 4) = 2 / 5 := by
  norm_num [margin]

/-- **No fixed constant excludes every nonzero centre.** For every
`C > 0` there is a nonzero centre `τ` with `margin τ < C`, so by
`threshold_sharp` a bound `avg ≤ C` is compatible with hybrid
positivity at that centre. (★) must therefore be a bound whose
constant tends to `0` along the packet family; that vanishing is
the zero-gap/spectral-density content, supplied by the zero-sum
representation, not by any fixed-constant sewing bound. -/
theorem exists_small_margin {C : ℝ} (hC : 0 < C) :
    ∃ τ : ℝ, τ ≠ 0 ∧ margin τ < C := by
  refine ⟨Real.sqrt C / 8, by positivity, ?_⟩
  rw [margin, div_lt_iff₀ (by positivity :
    (0 : ℝ) < 1 + 4 * (Real.sqrt C / 8) ^ 2)]
  have hsq : (Real.sqrt C / 8) ^ 2 = C / 64 := by
    rw [div_pow, Real.sq_sqrt hC.le]
    norm_num
  rw [hsq]
  nlinarith [hC]

/-! ### Finite prime packets: the tail must cancel the truncated weight -/

/-- **The prime tail must cancel the truncated weight.** If the
truncated spectral weight (archimedean face minus prime lags up to a
cutoff) at a packet centre is `-a` with `a > 0`, and the full form
value is nonnegative (ARP), then the tail contribution beyond the
cutoff is at least `a`. Positivity of the full form is a global
cancellation between the archimedean face and all prime lags; no
finite packet at `p = 2, 3` is positive by itself. -/
theorem tail_cancels_truncated {truncated tail a : ℝ}
    (htrunc : truncated = -a) (_ha : 0 < a)
    (hfull : 0 ≤ truncated + tail) :
    a ≤ tail := by
  linarith

/-- **(★) is exact tail cancellation.** The full packet value lies
within `ε` of `0` — the (★) conclusion at error `ε` — exactly when
the prime tail cancels the truncated weight to within `ε`. A finite
prime packet computation therefore cannot supply (★): what it
computes is the truncated weight, a fixed nonzero number, and (★) is
the statement that the tail beyond every cutoff cancels it. That
cancellation is, in the hybrid lane's reading, the explicit formula
with zeros located — the zero-gap input; this theorem is the scalar
equivalence. -/
theorem star_iff_tail_cancels (truncated tail ε : ℝ) :
    |truncated + tail| ≤ ε ↔ |tail - (-truncated)| ≤ ε := by
  have h : truncated + tail = tail - (-truncated) := by ring
  rw [h]

/-! ### The countermodel package -/

/-- **Countermodel package.** At the cheapest falsifier `M_1`:
the guaranteed margin `8/5` exceeds the contraction constant `1`,
so a normalised contraction bound on packets would exclude it; but
positivity-type sewing outputs — Gram/reflection positivity and
complete positivity of a channel — hold at every scale with no
constant (`positivity_no_upper_bound`,
`krausChannel_preserves_form_pos`), the threshold in any bound
constant is sharp (`threshold_sharp`), and centres with
`|τ| ≤ 1/2` survive even a contraction bound
(`one_lt_margin_iff`, `margin_quarter`). The missing input is
exactly (★): an upper bound with constant tending to `0`, the
zero-gap spectral content. Controls: the flip and the real shift
satisfy `DetRay` and die by continuity and unitarity; no bound
classified here is their gate. -/
theorem star_bound_countermodel_package :
    margin 1 = 8 / 5 ∧
    margin (1 / 4) = 2 / 5 ∧
    (∀ τ : ℝ, 1 < margin τ ↔ 1 / 2 < |τ|) ∧
    (∀ B : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ v : Fin 2 → ℝ,
        0 ≤ dotProduct v (Matrix.mulVec (scaledGram C) v)) ∧
      B < dotProduct ![1, 0] (Matrix.mulVec (scaledGram C) ![1, 0])) ∧
    GppECorrRealFormLine.DetRay GppSewingAdjunctionIndependence.flipChar ∧
    ∀ θ : ℝ, GppECorrRealFormLine.DetRay (GppECorrKleinReality.alphaTheta θ) :=
  ⟨margin_one, margin_quarter, one_lt_margin_iff,
    positivity_no_upper_bound, detRay_flipChar, detRay_alphaTheta⟩

end GppECorrStarBound

#print axioms GppECorrStarBound.hybrid_neg_of_avg_lt_margin
#print axioms GppECorrStarBound.hybrid_nonneg_countermodel
#print axioms GppECorrStarBound.threshold_sharp
#print axioms GppECorrStarBound.scaledGram_form
#print axioms GppECorrStarBound.positivity_no_upper_bound
#print axioms GppECorrStarBound.krausChannel_eq
#print axioms GppECorrStarBound.krausChannel_preserves_form_pos
#print axioms GppECorrStarBound.margin_lt_two
#print axioms GppECorrStarBound.one_lt_margin_iff
#print axioms GppECorrStarBound.exists_small_margin
#print axioms GppECorrStarBound.tail_cancels_truncated
#print axioms GppECorrStarBound.star_iff_tail_cancels
#print axioms GppECorrStarBound.star_bound_countermodel_package
