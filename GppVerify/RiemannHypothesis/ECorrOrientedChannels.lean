import GppVerify.RiemannHypothesis.ECorrDiameterPosition

/-!
# Complex oriented prime channels: gluing, projection, and the positive ray

The complex test space sees the full complex prime channel
`channel α p k = (α p) ^ k`, not only its real projection. This module
formalises that decomposition at coefficient level and prices exactly what
an orientation sign law would add to it.

## Results

* The channel is multiplicative under self-gluing (`channel_add`), its
  weighted real part is the four-face local coefficient
  (`weightedChannel_re`), and its weighted imaginary part is the odd-symbol
  coefficient (`weightedChannel_im`). The channel symbol splits into an even
  part carrying `Re (α p ^ k)` and an odd part carrying `Im (α p ^ k)`
  (`channelSymbol_even`, `channelSymbol_odd`); reversing the orientation
  conjugates the channel and exchanges the symbol at `r` and `-r`
  (`channelSymbol_conj`). Orientation in this sense is the choice of lag
  direction: it distinguishes `α` from `ᾱ` and constrains neither.
* The Krein/P-C sign of a channel is the sign of its real projection
  (`kreinSign`). Projection does not commute with gluing: on the dilation
  line at `τ = 1`, prime `2`, the signs at `k = 1, 2` are positive and the
  sign at `k = 3` (the channel `n = 8`) is negative, so
  `kreinSign_not_multiplicative_mTau_one`. The finite tower to depth `2`
  passes with sign `1` and depth `3` fails
  (`finite_depth_two_mTau_one`): no finite gluing depth is the sign law.
* Classification of the sign law. For one complex number `z` and a sign
  `ε ∈ {1, -1}`, the oriented half-plane condition
  `0 ≤ ε ^ k * (z ^ k).re` for every `k` holds exactly when `z` lies on the
  positive ray `ε * ℝ≥0` (`exists_nonneg_eq_eps_mul_of_oriented`,
  `oriented_of_eq_eps_mul_nonneg`). The proof is the doubling dynamics of
  the tower lemma read on `Re (z ^ (2 ^ j))`. Consequently
  `OrientMult α` is exactly reality at every prime
  (`orientMult_iff_prime_real`), with no unitarity needed; under
  unimodularity it forces `α p ∈ {1, -1}` at every prime
  (`alpha_prime_eq_one_or_neg_one_of_orientMult_unimodular`, the forward
  direction as proved). The real
  shift satisfies it (`orientMult_alphaTheta`); unitarity is the gate that
  kills the shift, and global compatibility is the gate that kills the
  flip (`orientMult_flipChar` in `ECorrDiameterPosition`).
* Countermodel package (`mTau_one_orientedChannel_countermodel`): at
  `τ = 1` the complex channel decomposition, its gluing law, composite
  `K`-invariance, and a nonzero odd coefficient all hold, while
  `OrientMult` fails. The complex oriented decomposition therefore does
  not supply the sign law; the missing clause is that the channel section
  lie in a real form (equivalently, by the classification, in a positive
  ray of an oriented real line), not merely in its complexification.

Exact scope. Coefficient-level algebra and elementary trigonometry. The
complex channel, its symbol split, and the sign classification are
constructed and proved; no sewing operator is built here, and the sign law
is classified, not derived from sewing data. `s = Δ` regardless; this is
the mechanism layer.

Unconditional. No `sorry`, no axioms beyond the standard three, no named
premises.
-/

namespace GppECorrOrientedChannels

open GppAdditiveCoupling GppSewingFormSpec GppSewingAdjunctionIndependence
  GppECorrKleinReality GppECorrDiameterPosition

/-! ### The complex oriented channel -/

/-- The normalised complex prime channel at the `k`-fold self-gluing of the
prime boundary: the complex value whose real part the four-face form sees
and whose imaginary part the odd symbol sees. -/
def channel (α : ℕ → ℂ) (p k : ℕ) : ℂ := (α p) ^ k

/-- The positive real prefactor `(log p) p ^ (-k / 2)` of the local
coefficient. -/
noncomputable def channelWeight (p k : ℕ) : ℝ :=
  Real.log p * (p : ℝ) ^ (-(k : ℝ) / 2)

/-- The weighted complex channel. -/
noncomputable def weightedChannel (α : ℕ → ℂ) (p k : ℕ) : ℂ :=
  (channelWeight p k : ℂ) * channel α p k

/-- The conjugate datum, the channel datum read with reversed orientation. -/
def conjAlpha (α : ℕ → ℂ) (n : ℕ) : ℂ := starRingEnd ℂ (α n)

/-- **Gluing is multiplicative on complex channels.** The `(k + l)`-fold
self-gluing channel is the product of the `k`- and `l`-fold channels. This
is the gluing law the geometry supplies; it is a law on complex values,
not on signs of real projections. -/
theorem channel_add (α : ℕ → ℂ) (p k l : ℕ) :
    channel α p (k + l) = channel α p k * channel α p l := by
  simp [channel, pow_add]

/-- The channel weight is positive at a prime. -/
theorem channelWeight_pos {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 < channelWeight p k :=
  coeff_prefactor_pos hp k

/-- The real projection of the weighted complex channel is the four-face
local coefficient. -/
theorem weightedChannel_re (α : ℕ → ℂ) (p k : ℕ) :
    (weightedChannel α p k).re = localCoeff (α p) p k := by
  simp only [weightedChannel, channelWeight, channel, localCoeff,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The imaginary part of the weighted complex channel is the odd-symbol
coefficient: the complex test space sees `Im (α p ^ k)` with the same
positive prefactor. -/
theorem weightedChannel_im (α : ℕ → ℂ) (p k : ℕ) :
    (weightedChannel α p k).im = channelWeight p k * (channel α p k).im := by
  simp [weightedChannel]

/-- Orientation reversal conjugates every channel. -/
theorem channel_conj (α : ℕ → ℂ) (p k : ℕ) :
    channel (conjAlpha α) p k = starRingEnd ℂ (channel α p k) := by
  simp [channel, conjAlpha, ← map_pow]

/-! ### The channel symbol: even and odd parts -/

/-- The normalised spectral symbol contribution of one prime channel, with
the sign convention of the four-face form: the prime term enters as
`-2 (Re Z cos x + Im Z sin x)` at lag `x = r * k * log p`. The positive
weight `pc (p ^ k)` is omitted; it scales both parts. -/
noncomputable def channelSymbol (α : ℕ → ℂ) (p k : ℕ) (r : ℝ) : ℝ :=
  -2 * ((channel α p k).re * Real.cos (r * ((k : ℝ) * Real.log p)) +
    (channel α p k).im * Real.sin (r * ((k : ℝ) * Real.log p)))

/-- The even part of the channel symbol carries exactly the real
projection `Re (α p ^ k)`. Reading this as what a real test space integrates
is framing, not a statement proved here. -/
theorem channelSymbol_even (α : ℕ → ℂ) (p k : ℕ) (r : ℝ) :
    (channelSymbol α p k r + channelSymbol α p k (-r)) / 2 =
      -2 * ((channel α p k).re * Real.cos (r * ((k : ℝ) * Real.log p))) := by
  simp only [channelSymbol, neg_mul, Real.cos_neg, Real.sin_neg]
  ring

/-- The odd part of the channel symbol carries exactly the imaginary part:
complex tests detect it, and it is consistent with `Im (α p) ≠ 0`. -/
theorem channelSymbol_odd (α : ℕ → ℂ) (p k : ℕ) (r : ℝ) :
    (channelSymbol α p k r - channelSymbol α p k (-r)) / 2 =
      -2 * ((channel α p k).im * Real.sin (r * ((k : ℝ) * Real.log p))) := by
  simp only [channelSymbol, neg_mul, Real.cos_neg, Real.sin_neg]
  ring

/-- Reversing the orientation conjugates the datum and reflects the
symbol. The orientation choice distinguishes `α` from `ᾱ`; it does not
constrain the channel value. -/
theorem channelSymbol_conj (α : ℕ → ℂ) (p k : ℕ) (r : ℝ) :
    channelSymbol (conjAlpha α) p k r = channelSymbol α p k (-r) := by
  rw [channelSymbol, channelSymbol, channel_conj]
  simp only [Complex.conj_re, Complex.conj_im, neg_mul, Real.cos_neg,
    Real.sin_neg]
  ring

/-! ### The Krein sign does not glue -/

/-- The P/C (Krein) sign of a channel: the sign of its real projection,
the quantity the signed assembly swaps on. -/
noncomputable def kreinSign (α : ℕ → ℂ) (p k : ℕ) : ℝ :=
  if 0 ≤ (channel α p k).re then 1 else -1

/-- Real parts of the `2`-channels on the dilation line at `τ = 1`. -/
theorem channel_mTau_one_two_re (k : ℕ) :
    (channel (GppAdditiveCoupling.mTau 1) 2 k).re =
      Real.cos ((k : ℝ) * Real.log 2) := by
  rw [channel, globalCompat_coeff (globalCompat_mTau 1) Nat.prime_two k]
  congr 1
  push_cast
  ring

theorem channel_mTau_one_two_one_re_pos :
    0 < (channel (GppAdditiveCoupling.mTau 1) 2 1).re := by
  rw [channel_mTau_one_two_re]
  simp only [Nat.cast_one, one_mul]
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [Real.pi_pos, Real.log_two_gt_d9]
  · linarith [Real.pi_gt_three, Real.log_two_lt_d9]

theorem channel_mTau_one_two_two_re_pos :
    0 < (channel (GppAdditiveCoupling.mTau 1) 2 2).re := by
  rw [channel_mTau_one_two_re]
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · push_cast
    linarith [Real.pi_pos, Real.log_two_gt_d9]
  · push_cast
    linarith [Real.pi_gt_three, Real.log_two_lt_d9]

theorem channel_mTau_one_two_three_re_neg :
    (channel (GppAdditiveCoupling.mTau 1) 2 3).re < 0 := by
  rw [channel_mTau_one_two_re]
  norm_num only [Nat.cast_ofNat]
  apply Real.cos_neg_of_pi_div_two_lt_of_lt
  · linarith [Real.pi_lt_d2, Real.log_two_gt_d9]
  · linarith [Real.pi_gt_three, Real.log_two_lt_d9]

/-- The odd coefficient at the prime `2` is nonzero at `τ = 1`: complex
tests see a genuinely complex channel. -/
theorem channel_mTau_one_two_one_im_pos :
    0 < (channel (GppAdditiveCoupling.mTau 1) 2 1).im := by
  have h : channel (GppAdditiveCoupling.mTau 1) 2 1 =
      GppAdditiveCoupling.mTau 1 2 := by simp [channel]
  rw [h, im_mTau]
  simp only [Nat.cast_ofNat, one_mul]
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact Real.log_pos (by norm_num)
  · linarith [Real.pi_gt_three, Real.log_two_lt_d9]

/-- **The Krein sign is not multiplicative under gluing.** At `τ = 1`,
prime `2`: the sign at `k = 1` is `1`, so a multiplicative orientation
line would put the `k = 3` channel (n = 8) on the same side; its sign is
`-1`. The signed assembly swaps P/C roles per channel exactly here. -/
theorem kreinSign_not_multiplicative_mTau_one :
    kreinSign (GppAdditiveCoupling.mTau 1) 2 3 ≠
      (kreinSign (GppAdditiveCoupling.mTau 1) 2 1) ^ 3 := by
  have h3 : kreinSign (GppAdditiveCoupling.mTau 1) 2 3 = -1 := by
    simp [kreinSign, not_le.mpr channel_mTau_one_two_three_re_neg]
  have h1 : kreinSign (GppAdditiveCoupling.mTau 1) 2 1 = 1 := by
    simp [kreinSign, channel_mTau_one_two_one_re_pos.le]
  rw [h3, h1]
  norm_num

/-- Finite gluing depth does not pin: at `τ = 1`, prime `2`, the oriented
condition with sign `1` holds to depth `2` and fails at depth `3`. The
sign law is the whole infinite tower, and by the classification below the
whole tower is reality. -/
theorem finite_depth_two_mTau_one :
    (∀ k : ℕ, k ≤ 2 →
      0 ≤ (1 : ℝ) ^ k * (channel (GppAdditiveCoupling.mTau 1) 2 k).re) ∧
    ¬ 0 ≤ (1 : ℝ) ^ 3 * (channel (GppAdditiveCoupling.mTau 1) 2 3).re := by
  constructor
  · intro k hk
    interval_cases k
    · simp [channel]
    · simpa using channel_mTau_one_two_one_re_pos.le
    · simpa using channel_mTau_one_two_two_re_pos.le
  · simp only [one_pow, one_mul]
    exact not_le.mpr channel_mTau_one_two_three_re_neg

/-! ### Classification: the oriented half-plane tower is the positive ray -/

/-- Doubling dynamics on the real projection: if `‖z‖ = 1` and every
`Re (z ^ k)` is nonnegative, then `z = 1`. Only the subsequence
`k = 2 ^ j` is used, via `Re (w ^ 2) = 2 (Re w) ^ 2 - 1` at `‖w‖ = 1`. -/
theorem eq_one_of_norm_eq_one_of_nonneg_re_pow {z : ℂ} (hz : ‖z‖ = 1)
    (h : ∀ k : ℕ, 0 ≤ (z ^ k).re) : z = 1 := by
  have hnorm : ∀ j : ℕ, ‖z ^ (2 ^ j)‖ = 1 := by
    intro j
    rw [norm_pow, hz, one_pow]
  have hre_sq : ∀ j : ℕ,
      (z ^ (2 ^ (j + 1))).re = 2 * ((z ^ (2 ^ j)).re) ^ 2 - 1 := by
    intro j
    set w : ℂ := z ^ (2 ^ j) with hw
    have hww : z ^ (2 ^ (j + 1)) = w ^ 2 := by
      rw [hw, ← pow_mul, pow_succ]
    have hnormw : w.re ^ 2 + w.im ^ 2 = 1 := by
      have hcc := Complex.sq_norm w
      rw [hnorm j, Complex.normSq_apply] at hcc
      nlinarith [hcc]
    rw [hww]
    simp only [pow_two, Complex.mul_re]
    nlinarith [hnormw]
  have hclaim : ∀ j : ℕ,
      (2 : ℝ) ^ j * (1 - z.re) ≤ 1 - (z ^ (2 ^ j)).re := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hx0 : 0 ≤ (z ^ (2 ^ j)).re := h (2 ^ j)
      have hx1 : (z ^ (2 ^ j)).re ≤ 1 := by
        have := Complex.re_le_norm (z ^ (2 ^ j))
        rwa [hnorm j] at this
      rw [hre_sq j, pow_succ]
      nlinarith [ih, mul_nonneg (sub_nonneg.mpr hx1) hx0]
  have hre1 : z.re = 1 := by
    by_contra hc
    have hlt : z.re < 1 := by
      have hle : z.re ≤ 1 := by
        have := Complex.re_le_norm z
        rwa [hz] at this
      exact lt_of_le_of_ne hle hc
    have hpos : (0 : ℝ) < 1 - z.re := by linarith
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / (1 - z.re))
      (by norm_num : (1 : ℝ) < 2)
    have hj' : (1 : ℝ) < (2 : ℝ) ^ j * (1 - z.re) :=
      (div_lt_iff₀ hpos).mp hj
    have hnn : 0 ≤ (z ^ (2 ^ j)).re := h (2 ^ j)
    have := hclaim j
    linarith
  have him : z.im = 0 := by
    have hcc := Complex.sq_norm z
    rw [hz, Complex.normSq_apply, hre1] at hcc
    have : z.im ^ 2 = 0 := by nlinarith [hcc]
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp this
  apply Complex.ext <;> simp [hre1, him]

/-- The oriented half-plane tower at a unimodular value forces the value
to be the orientation sign itself. -/
theorem eq_eps_of_norm_eq_one_of_oriented {z : ℂ} {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hz : ‖z‖ = 1)
    (h : ∀ k : ℕ, 0 ≤ ε ^ k * (z ^ k).re) : z = (ε : ℂ) := by
  rcases hε with rfl | rfl
  · simpa using eq_one_of_norm_eq_one_of_nonneg_re_pow hz (fun k => by
      simpa using h k)
  · have hneg : -z = 1 := by
      apply eq_one_of_norm_eq_one_of_nonneg_re_pow (by simp [hz])
      intro k
      have hre : ((-z) ^ k).re = (-1 : ℝ) ^ k * (z ^ k).re := by
        rw [show (-z : ℂ) = (-1 : ℂ) * z by ring, mul_pow,
          show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, ← Complex.ofReal_pow]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [hre]
      exact h k
    have : z = -1 := by linear_combination -hneg
    simpa using this

/-- **Classification, forward.** The oriented half-plane condition at every
gluing depth forces the channel value onto the positive ray of the
oriented real line: `z = ε * r` with `r ≥ 0`. No unitarity is used; the
modulus is the ray coordinate. -/
theorem exists_nonneg_eq_eps_mul_of_oriented {z : ℂ} {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (h : ∀ k : ℕ, 0 ≤ ε ^ k * (z ^ k).re) :
    ∃ r : ℝ, 0 ≤ r ∧ z = (ε : ℂ) * (r : ℂ) := by
  by_cases hz0 : z = 0
  · exact ⟨0, le_refl 0, by simp [hz0]⟩
  · set u : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z with hu
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hu_norm : ‖u‖ = 1 := by
      rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
    have hu_oriented : ∀ k : ℕ, 0 ≤ ε ^ k * (u ^ k).re := by
      intro k
      have hre : (u ^ k).re = ‖z‖⁻¹ ^ k * (z ^ k).re := by
        rw [hu, mul_pow, ← Complex.ofReal_pow]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [hre, show ε ^ k * (‖z‖⁻¹ ^ k * (z ^ k).re) =
          ‖z‖⁻¹ ^ k * (ε ^ k * (z ^ k).re) by ring]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hnorm_pos.le) k) (h k)
    have hu_eq : u = (ε : ℂ) :=
      eq_eps_of_norm_eq_one_of_oriented hε hu_norm hu_oriented
    refine ⟨‖z‖, hnorm_pos.le, ?_⟩
    have hmul := congrArg (fun w : ℂ => (‖z‖ : ℂ) * w) hu_eq
    rw [hu] at hmul
    simp only [← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hnorm_pos.ne', Complex.ofReal_one, one_mul] at hmul
    calc z = ((‖z‖ * ε : ℝ) : ℂ) := hmul
      _ = (ε : ℂ) * ((‖z‖ : ℝ) : ℂ) := by push_cast; ring

/-- **Classification, converse.** A value on the positive ray satisfies the
oriented half-plane condition at every depth, with oriented weight
`r ^ k`. -/
theorem oriented_of_eq_eps_mul_nonneg {z : ℂ} {ε r : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hr : 0 ≤ r) (hz : z = (ε : ℂ) * (r : ℂ)) :
    ∀ k : ℕ, 0 ≤ ε ^ k * (z ^ k).re := by
  intro k
  have hre : (z ^ k).re = ε ^ k * r ^ k := by
    rw [hz, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, ← mul_assoc, ← mul_pow]
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [hεε, one_pow, one_mul]
  exact pow_nonneg hr k

/-- The unoriented tower `Re (z ^ k) ≥ 0` at every depth is the
nonnegative real ray. -/
theorem nonneg_re_pow_iff {z : ℂ} :
    (∀ k : ℕ, 0 ≤ (z ^ k).re) ↔ ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) := by
  constructor
  · intro h
    obtain ⟨r, hr, hz⟩ := exists_nonneg_eq_eps_mul_of_oriented (Or.inl rfl)
      (fun k => by simpa using h k)
    exact ⟨r, hr, by simpa using hz⟩
  · rintro ⟨r, hr, rfl⟩ k
    have := oriented_of_eq_eps_mul_nonneg (ε := (1 : ℝ)) (z := ((r : ℝ) : ℂ))
      (Or.inl rfl) hr (by simp) k
    simpa using this

/-! ### Orientation multiplicativity is reality at the primes -/

/-- **`OrientMult` is exactly reality at every prime**, with no unitarity
hypothesis. The orientation sign at `p` is the sign of the real value
`α p`; the oriented weight at depth `k` is `|α p| ^ k`. Adjoining a
multiplicative orientation line with nonnegative oriented channel weights
is adjoining a real form containing every prime channel. -/
theorem orientMult_iff_prime_real {α : ℕ → ℂ} :
    OrientMult α ↔ ∀ p : ℕ, p.Prime → (α p).im = 0 := by
  constructor
  · intro hor p hp
    obtain ⟨ε, hε, hk⟩ := hor p hp
    obtain ⟨r, -, hz⟩ := exists_nonneg_eq_eps_mul_of_oriented hε hk
    rw [hz]
    simp
  · intro him p hp
    by_cases hsign : 0 ≤ (α p).re
    · refine ⟨1, Or.inl rfl, ?_⟩
      apply oriented_of_eq_eps_mul_nonneg (Or.inl rfl) hsign
      apply Complex.ext <;> simp [him p hp]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      apply oriented_of_eq_eps_mul_nonneg (Or.inr rfl)
        (by linarith : (0 : ℝ) ≤ -(α p).re)
      apply Complex.ext <;> simp [him p hp]

/-- Under unimodularity, orientation multiplicativity is
`α p ∈ {1, -1}` at every prime: the flip sector is exactly what survives,
and global compatibility is the gate that kills it. -/
theorem alpha_prime_eq_one_or_neg_one_of_orientMult_unimodular
    {α : ℕ → ℂ} (hor : OrientMult α) (hU : Unimodular α)
    {p : ℕ} (hp : p.Prime) : α p = 1 ∨ α p = -1 := by
  obtain ⟨ε, hε, hk⟩ := hor p hp
  have hz : α p = (ε : ℂ) :=
    eq_eps_of_norm_eq_one_of_oriented hε (hU p hp.one_le) hk
  rcases hε with rfl | rfl
  · exact Or.inl (by simpa using hz)
  · exact Or.inr (by simpa using hz)

/-- The real shift satisfies orientation multiplicativity for every `θ`:
its prime channels lie on the positive ray. Unitarity, not the sign law,
is the gate that kills `F_θ`. -/
theorem orientMult_alphaTheta (θ : ℝ) : OrientMult (alphaTheta θ) := by
  rw [orientMult_iff_prime_real]
  intro p _
  simp [alphaTheta]

/-! ### The countermodel package -/

/-- **Countermodel.** At `τ = 1` the complex oriented channel
decomposition exists with multiplicative gluing, composite `K`-invariance
holds, the odd coefficient at `2` is nonzero, and orientation
multiplicativity fails (at the channel `n = 8`). The decomposition, the
odd symbol, and the orientation choice therefore do not supply the sign
law; the missing clause is the real-form/positive-ray condition of the
classification, which is reality at the primes. -/
theorem mTau_one_orientedChannel_countermodel :
    (∀ k l : ℕ,
      channel (GppAdditiveCoupling.mTau 1) 2 (k + l) =
        channel (GppAdditiveCoupling.mTau 1) 2 k *
          channel (GppAdditiveCoupling.mTau 1) 2 l) ∧
    KInv (GppAdditiveCoupling.mTau 1) ∧
    0 < (channel (GppAdditiveCoupling.mTau 1) 2 1).im ∧
    ¬ OrientMult (GppAdditiveCoupling.mTau 1) :=
  ⟨fun k l => channel_add _ 2 k l, kInv_mTau 1,
    channel_mTau_one_two_one_im_pos, not_orientMult_mTau_one⟩

end GppECorrOrientedChannels

#print axioms GppECorrOrientedChannels.channel_add
#print axioms GppECorrOrientedChannels.weightedChannel_re
#print axioms GppECorrOrientedChannels.weightedChannel_im
#print axioms GppECorrOrientedChannels.channelSymbol_even
#print axioms GppECorrOrientedChannels.channelSymbol_odd
#print axioms GppECorrOrientedChannels.channelSymbol_conj
#print axioms GppECorrOrientedChannels.kreinSign_not_multiplicative_mTau_one
#print axioms GppECorrOrientedChannels.finite_depth_two_mTau_one
#print axioms GppECorrOrientedChannels.eq_one_of_norm_eq_one_of_nonneg_re_pow
#print axioms GppECorrOrientedChannels.exists_nonneg_eq_eps_mul_of_oriented
#print axioms GppECorrOrientedChannels.oriented_of_eq_eps_mul_nonneg
#print axioms GppECorrOrientedChannels.orientMult_iff_prime_real
#print axioms GppECorrOrientedChannels.alpha_prime_eq_one_or_neg_one_of_orientMult_unimodular
#print axioms GppECorrOrientedChannels.orientMult_alphaTheta
#print axioms GppECorrOrientedChannels.mTau_one_orientedChannel_countermodel
