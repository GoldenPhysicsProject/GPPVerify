import GppVerify.RiemannHypothesis.ECorrHemisphereConstruction

/-!
# Arithmetic reflection positivity from sewing geometry: pricing the routes

Lane 18 of the `e_corr` continuation. The hybrid packet identity
(lane 5) reads `B_τ(packet) = avg + surplus` with guaranteed surplus
margin `margin τ = 8τ² / (1 + 4τ²)`, and lane 16 priced every
positivity-type sewing output by the constant it can produce in an
upper bound `avg ≤ C`: none (scale-free positivity), `1`
(normalised contraction, threshold `|τ| > 1/2`), or a vanishing
constant, which is the zero-gap statement `(★)` itself. This module
prices the remaining construction routes for
`ArithmeticReflectionPositivity` / hybrid positivity `H_τ` at finite
and scalar level, with the failing packet located in each.

* **Bootstrap / rescaling ceiling.** `margin τ < 2` for every `τ`
  (`margin_lt_two`), and `margin` exceeds every `C < 2` at large
  centre (`exists_margin_gt_of_lt_two`). So a normalised bound
  `avg ≤ C` bootstrapped by rescaling or by powering the centre
  `τ ↦ kτ` can exclude centres only if `C < 2`; at `C ≥ 2` the
  countermodel value `C - margin τ` stays positive at every centre
  and every power (`bootstrap_ceiling`). In the hybrid lane's
  reading the surplus grows like `log k` under powering while the
  archimedean face of `avg` grows by the same amount, and growth
  cancelling growth leaves the hybrid value invariant; the module
  proves the arithmetic of that cancellation, the identity
  `(A + g) + (-g - m) = A - m` (`power_bootstrap_cancels`).
* **Pole normalisation does not fix the core scale.** On the finite
  model `coreForm C x a b = C x² + (a² - b²)` — core coordinate `x`,
  pole coordinates `(a, b)` of signature `(1, 1)` — the pole face is
  normalised (coefficient of `a²` equal to `1`) for every `C`,
  positivity on the pole-killed core `a = b = 0` holds for every
  `C ≥ 0`, and the core value at the unit packet is `C`, arbitrary
  (`pole_normalisation_not_core_scale`). Normalising the pole faces
  therefore does not produce the constant `C` in `avg ≤ C`; the
  packet family is pole-killed, so the pole face vanishes on it.
* **Reflection-positivity insertion Gram.** A two-insertion Gram
  form `gramForm C c x y = C (x² + y²) - 2 c x y` with diagonal `C`
  and prime-face off-diagonal `-c` is positive semidefinite exactly
  when `|c| ≤ C` (`gramForm_nonneg_iff`), and the packet `(1, 1)`
  violates it with value `2 (C - c)` when `c > C`
  (`gramForm_one_one`). For the prime coefficient
  `primeCoeff p = log p / √p`: `primeCoeff 2 < 1 / 2`
  (`primeCoeff_two_lt_half`) but `1 / 2 < primeCoeff 3`
  (`half_lt_primeCoeff_three`). A pole-normalised diagonal
  `C = 1 / 2` therefore survives the prime-2 insertion and fails
  first at prime 3, on the explicit packet `(1, 1)`
  (`insertion_gram_prime_three_fails`). The diagonal `2 / e` survives
  every prime insertion (`primeCoeff_le_two_div_exp`), so the least
  diagonal surviving every prime insertion lies above `1 / 2` (prime 3
  fails there) and at most `2 / e ≈ 0.7358`: the insertion Gram prices
  the diagonal scale in that window, not at the pole normalisation
  `1 / 2`. Reflection positivity across the fixed circle with prime
  insertions is, in this reading, a scale statement, and the scale is
  not the pole scale.
* **Positivity at all scales gives no vanishing constant.** The
  constant family `C(L) = C` is positive at every scale and does
  not tend to `0` (`constant_scale_not_tendsto_zero`); scaled forms
  `C • ‖·‖²` are positive with unit value exceeding any prescribed
  bound (`positivity_no_vanishing_constant`). Archimedean growth
  `ρ̄(r) ~ log r` makes the form large at large spectral centre; it
  is a lower-bound growth and produces no upper bound at the packet
  centre.

Controls. The flip coefficient `-primeCoeff 2` has the same Gram
threshold as `primeCoeff 2` (`gramForm_flip_threshold`): the
insertion Gram is sign-blind, and the flip's gate remains Item 2
continuity. The real shift coefficient `primeCoeff 2 * 2 ^ θ`
exceeds `primeCoeff 2` for `θ > 0` (`theta_coeff_gt`), so its Gram
threshold is strictly higher; its gate remains unitarity.
In the framework's reading Davenport–Heilbronn has a lag-`log 6`
coefficient where `primeCoeff`-type data vanish; any nonzero off-diagonal `c` with
`|c| > C` violates the insertion Gram on `(1, 1)` or `(1, -1)`
(`gramForm_violating_packet`), and its gate remains
multiplicativity. For `M_τ` the gate is the vanishing constant in
`(★)`, priced here at the bootstrap ceiling `2` and the insertion
scale `2 / e`.

Exact scope. Finite-dimensional and scalar models of the constants
these constructions would have to produce: the guaranteed margin,
a core-plus-pole quadratic form, a two-insertion Gram form, scaled
forms. No Osterwalder–Schrader reconstruction, sewing operator, or
spectral measure is constructed, and
`ArithmeticReflectionPositivity` is neither asserted nor derived;
the routes are priced and their failing packets located. `s = Δ`
regardless; this is the mechanism layer.

Unconditional. No `sorry`, no axioms beyond the standard three, no
named premises.
-/

namespace GppECorrArpPositivity

open Filter Topology

/-! ### The guaranteed margin and the bootstrap ceiling -/

/-- The guaranteed hybrid surplus margin at centre `τ`
(lane 5: half the centre surplus bound `16τ² / (1 + 4τ²)`). -/
noncomputable def margin (τ : ℝ) : ℝ := 8 * τ ^ 2 / (1 + 4 * τ ^ 2)

theorem margin_pos {τ : ℝ} (hτ : τ ≠ 0) : 0 < margin τ := by
  unfold margin
  positivity

theorem margin_nonneg (τ : ℝ) : 0 ≤ margin τ := by
  unfold margin
  positivity

/-- The margin is bounded by `2` at every centre: the bootstrap
ceiling. Rescaling or powering the centre cannot push the
guaranteed margin past `2`. -/
theorem margin_lt_two (τ : ℝ) : margin τ < 2 := by
  unfold margin
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + 4 * τ ^ 2)]
  nlinarith [sq_nonneg τ]

theorem margin_one : margin 1 = 8 / 5 := by
  norm_num [margin]

theorem margin_half : margin (1 / 2) = 1 := by
  norm_num [margin]

theorem margin_quarter : margin (1 / 4) = 2 / 5 := by
  norm_num [margin]

/-- A normalised bound `avg ≤ 1` bites exactly above `|τ| = 1 / 2`
at guaranteed-margin level. -/
theorem one_lt_margin_iff {τ : ℝ} : 1 < margin τ ↔ 1 / 2 < |τ| := by
  unfold margin
  rw [one_lt_div (by positivity : (0 : ℝ) < 1 + 4 * τ ^ 2)]
  constructor
  · intro h
    have h2 : (1 : ℝ) / 4 < τ ^ 2 := by linarith
    by_contra hc
    have hc' : |τ| ≤ 1 / 2 := not_lt.mp hc
    have hprod : (0 : ℝ) ≤ (1 / 2 - |τ|) * (|τ| + 1 / 2) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [sq_abs τ, hprod]
  · intro h
    have hprod : (0 : ℝ) < (|τ| - 1 / 2) * (|τ| + 1 / 2) :=
      mul_pos (by linarith) (by positivity)
    nlinarith [sq_abs τ, hprod]

/-- Every constant below the ceiling is exceeded by the margin at
some centre: powering/rescaling does improve the margin up to, but
not past, `2`. -/
theorem exists_margin_gt_of_lt_two {C : ℝ} (hC : C < 2) :
    ∃ τ : ℝ, C < margin τ := by
  by_cases hC0 : C ≤ 0
  · exact ⟨1, by rw [margin_one]; linarith⟩
  · have hC0' : 0 < C := not_le.mp hC0
    -- choose τ² > C / (8 - 4C) with τ a natural number
    obtain ⟨n, hn⟩ := exists_nat_gt (C / (8 - 4 * C))
    have hn1 : (1 : ℝ) ≤ n := by
      have hpos : (0 : ℝ) < C / (8 - 4 * C) := div_pos hC0' (by linarith)
      have : (0 : ℝ) < n := hpos.trans hn
      exact_mod_cast Nat.one_le_cast.mpr (by exact_mod_cast this)
    refine ⟨(n : ℝ), ?_⟩
    have hτ : C / (8 - 4 * C) < (n : ℝ) ^ 2 := by
      calc C / (8 - 4 * C) < n := hn
        _ = n * 1 := by ring
        _ ≤ n * n := by
            apply mul_le_mul_of_nonneg_left hn1 (by positivity)
        _ = (n : ℝ) ^ 2 := by ring
    unfold margin
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + 4 * (n : ℝ) ^ 2)]
    have hden : (0 : ℝ) < 8 - 4 * C := by linarith
    have h2 : C < (n : ℝ) ^ 2 * (8 - 4 * C) := by
      rw [div_lt_iff₀ hden] at hτ
      linarith [hτ]
    nlinarith [h2]

/-- **Bootstrap ceiling.** If the normalised constant satisfies
`C ≥ 2`, the countermodel hybrid value `C - margin τ` is positive
at every centre, hence at every power `kτ` and every rescaling:
bootstrapping a fixed constant cannot exclude any centre. -/
theorem bootstrap_ceiling {C : ℝ} (hC : 2 ≤ C) (τ : ℝ) :
    0 < C - margin τ := by
  have := margin_lt_two τ
  linarith

/-- **Power-bootstrap cancellation.** If under powering the centre
the averaged term grows by `g k` (archimedean growth) and the
surplus decreases by the same `g k`, the hybrid value is invariant;
the hypothesis is the cancellation, and the theorem is its
arithmetic. -/
theorem power_bootstrap_cancels (A m : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    (A + g k) + (-g k - m) = A - m := by ring

/-! ### Pole normalisation does not fix the core scale -/

/-- Finite model: core coordinate `x`, pole coordinates `(a, b)` of
signature `(1, 1)`, core scale `C`. -/
def coreForm (C x a b : ℝ) : ℝ := C * x ^ 2 + (a ^ 2 - b ^ 2)

/-- **Pole normalisation is not a core scale.** The pole face of
`coreForm C` is normalised for every `C` (value `1` at
`(x, a, b) = (0, 1, 0)`), the form is nonnegative on the
pole-killed core `a = b = 0` for every `C ≥ 0`, and the core value
at the unit packet is `C`, arbitrary. Normalising the pole faces
therefore produces no bound `avg ≤ C` on pole-killed packets. -/
theorem pole_normalisation_not_core_scale :
    (∀ C : ℝ, coreForm C 0 1 0 = 1) ∧
    (∀ C : ℝ, 0 ≤ C → ∀ x : ℝ, 0 ≤ coreForm C x 0 0) ∧
    (∀ C : ℝ, coreForm C 1 0 0 = C) := by
  refine ⟨fun C => by norm_num [coreForm], fun C hC x => ?_, fun C => by
    norm_num [coreForm]⟩
  unfold coreForm
  positivity

/-! ### The reflection-positivity insertion Gram -/

/-- Two-insertion Gram form: diagonal `C`, prime-face
off-diagonal `-c`. -/
def gramForm (C c x y : ℝ) : ℝ := C * (x ^ 2 + y ^ 2) - 2 * c * x * y

theorem gramForm_one_one (C c : ℝ) : gramForm C c 1 1 = 2 * (C - c) := by
  unfold gramForm; ring

theorem gramForm_one_neg_one (C c : ℝ) :
    gramForm C c 1 (-1) = 2 * (C + c) := by
  unfold gramForm; ring

/-- The insertion Gram is positive semidefinite exactly when the
diagonal dominates the prime coefficient. -/
theorem gramForm_nonneg_iff {C c : ℝ} (hC : 0 ≤ C) :
    (∀ x y : ℝ, 0 ≤ gramForm C c x y) ↔ |c| ≤ C := by
  constructor
  · intro h
    have h1 := h 1 1
    have h2 := h 1 (-1)
    rw [gramForm_one_one] at h1
    rw [gramForm_one_neg_one] at h2
    rw [abs_le]
    constructor <;> linarith
  · intro h x y
    unfold gramForm
    have habs : |2 * c * x * y| ≤ C * (x ^ 2 + y ^ 2) := by
      calc |2 * c * x * y| = 2 * |c| * |x * y| := by
            simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
            ring
        _ ≤ 2 * C * |x * y| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            linarith [h]
        _ ≤ C * (x ^ 2 + y ^ 2) := by
            have hxy : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
              have h1 : (0 : ℝ) ≤ (|x| - |y|) ^ 2 := sq_nonneg _
              rw [abs_mul] at *
              nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]
            calc 2 * C * |x * y| = C * (2 * |x * y|) := by ring
              _ ≤ C * (x ^ 2 + y ^ 2) :=
                  mul_le_mul_of_nonneg_left hxy hC
    have := neg_abs_le (2 * c * x * y)
    linarith [le_abs_self (2 * c * x * y)]

/-- Any off-diagonal exceeding the diagonal in absolute value has
an explicit violating insertion packet, `(1, 1)` or `(1, -1)`. -/
theorem gramForm_violating_packet {C c : ℝ} (h : C < |c|) :
    gramForm C c 1 1 < 0 ∨ gramForm C c 1 (-1) < 0 := by
  rw [gramForm_one_one, gramForm_one_neg_one]
  rcases le_or_gt 0 c with hc | hc
  · left
    rw [abs_of_nonneg hc] at h
    linarith
  · right
    rw [abs_of_neg hc] at h
    linarith

/-- The prime coefficient `log p / √p`. -/
noncomputable def primeCoeff (p : ℕ) : ℝ := Real.log p / Real.sqrt p

theorem primeCoeff_two_lt_half : primeCoeff 2 < 1 / 2 := by
  have heq : primeCoeff 2 = Real.log 2 / Real.sqrt 2 := by
    norm_num [primeCoeff]
  rw [heq, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
  have hsqrt : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlog := Real.log_two_lt_d9
  linarith

theorem half_lt_primeCoeff_three : 1 / 2 < primeCoeff 3 := by
  have heq : primeCoeff 3 = Real.log 3 / Real.sqrt 3 := by
    norm_num [primeCoeff]
  rw [heq, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))]
  have hsqrt : Real.sqrt 3 < 1.74 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlog : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    have := Real.exp_one_lt_d9
    linarith
  nlinarith [hsqrt, hlog]

/-- **The pole-normalised insertion Gram fails first at prime 3.**
With diagonal `C = 1 / 2` the prime-2 insertion Gram is positive
semidefinite, and the prime-3 insertion Gram is violated by the
packet `(1, 1)` with value `2 * (1 / 2 - primeCoeff 3) < 0`. -/
theorem insertion_gram_prime_three_fails :
    (∀ x y : ℝ, 0 ≤ gramForm (1 / 2) (primeCoeff 2) x y) ∧
    gramForm (1 / 2) (primeCoeff 3) 1 1 < 0 := by
  constructor
  · rw [gramForm_nonneg_iff (by norm_num)]
    rw [abs_of_nonneg]
    · exact le_of_lt primeCoeff_two_lt_half
    · unfold primeCoeff
      positivity
  · rw [gramForm_one_one]
    have := half_lt_primeCoeff_three
    linarith

/-- Every prime coefficient is at most `2 / e`: a diagonal of
`2 / e` survives every prime insertion in the finite Gram model, so
the least surviving diagonal is at most `2 / e`, not the pole
normalisation `1 / 2` (prime 3 already fails there). -/
theorem primeCoeff_le_two_div_exp (p : ℕ) (hp : 1 ≤ p) :
    primeCoeff p ≤ 2 / Real.exp 1 := by
  unfold primeCoeff
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hsqrt : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.2 hp0
  rw [div_le_iff₀ hsqrt]
  -- log p = 2 log √p ≤ 2 √p / e, since log t ≤ t / e for t > 0
  have hlog_sqrt : Real.log (Real.sqrt p) ≤ Real.sqrt p / Real.exp 1 := by
    have h1 : Real.log (Real.sqrt p / Real.exp 1) ≤ Real.sqrt p / Real.exp 1 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (ne_of_gt hsqrt) (Real.exp_ne_zero 1), Real.log_exp] at h1
    linarith
  have hlog_p : Real.log p = 2 * Real.log (Real.sqrt p) := by
    have h := Real.log_sqrt (le_of_lt hp0)
    linarith [h]
  rw [hlog_p]
  have hexp : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  calc 2 * Real.log (Real.sqrt p) ≤ 2 * (Real.sqrt p / Real.exp 1) := by
        linarith [hlog_sqrt]
    _ = 2 / Real.exp 1 * Real.sqrt p := by ring

/-! ### Positivity at all scales: no vanishing constant -/

/-- A constant scale family does not vanish: positivity at every
scale is compatible with `C(L) = C` for any fixed `C ≠ 0`. -/
theorem constant_scale_not_tendsto_zero {C : ℝ} (hC : C ≠ 0) :
    ¬ Tendsto (fun _ : ℕ => C) atTop (𝓝 0) := by
  rw [tendsto_const_nhds_iff]
  exact hC

/-- Scaled form on `ℝ × ℝ`. -/
def scaledForm (C : ℝ) (x : ℝ × ℝ) : ℝ := C * (x.1 ^ 2 + x.2 ^ 2)

/-- **Positivity produces no upper constant, at any scale.**
For every prescribed bound there is a positive form, at every
scale simultaneously, whose unit-packet value exceeds the bound. -/
theorem positivity_no_vanishing_constant (B : ℝ) :
    ∃ C : ℝ, (∀ (_L : ℕ) (x : ℝ × ℝ), 0 ≤ scaledForm C x) ∧
      B < scaledForm C (1, 0) := by
  refine ⟨|B| + 1, fun _L x => ?_, ?_⟩
    <;> simp [scaledForm]
  · positivity
  · have := le_abs_self B
    linarith

/-! ### Controls -/

/-- Flip control: the insertion Gram threshold is sign-blind; the
flip coefficient `-primeCoeff 2` is dominated by exactly the same
diagonals as `primeCoeff 2`. Its gate remains continuity. -/
theorem gramForm_flip_threshold {C : ℝ} (hC : 0 ≤ C) :
    (∀ x y : ℝ, 0 ≤ gramForm C (-primeCoeff 2) x y) ↔
      (∀ x y : ℝ, 0 ≤ gramForm C (primeCoeff 2) x y) := by
  rw [gramForm_nonneg_iff hC, gramForm_nonneg_iff hC, abs_neg]

/-- Real-shift control: for `θ > 0` the twisted prime-2
coefficient `primeCoeff 2 * 2 ^ θ` strictly exceeds
`primeCoeff 2`, so its insertion-Gram threshold is strictly
higher. Its gate remains unitarity. -/
theorem theta_coeff_gt {θ : ℝ} (hθ : 0 < θ) :
    primeCoeff 2 < primeCoeff 2 * (2 : ℝ) ^ θ := by
  have hpc : 0 < primeCoeff 2 := by
    unfold primeCoeff
    positivity
  have hpow : (1 : ℝ) < (2 : ℝ) ^ θ :=
    Real.one_lt_rpow (by norm_num) hθ
  calc primeCoeff 2 = primeCoeff 2 * 1 := by ring
    _ < primeCoeff 2 * (2 : ℝ) ^ θ :=
        mul_lt_mul_of_pos_left hpow hpc

/-- **Countermodel package at `τ = 1`.** The guaranteed margin is
`8 / 5`, below the bootstrap ceiling `2`; a normalised constant
`C = 2` survives every centre and power; the pole-normalised
insertion Gram survives prime 2 and fails at prime 3 on `(1, 1)`;
pole normalisation leaves the core scale arbitrary; and positivity
at all scales is compatible with a nonvanishing constant. The
missing input is the vanishing constant of `(★)`, at exactly the
strength priced here. -/
theorem arp_positivity_countermodel_package :
    margin 1 = 8 / 5 ∧
    (∀ τ : ℝ, 0 < 2 - margin τ) ∧
    (∀ x y : ℝ, 0 ≤ gramForm (1 / 2) (primeCoeff 2) x y) ∧
    gramForm (1 / 2) (primeCoeff 3) 1 1 < 0 ∧
    (∀ C : ℝ, coreForm C 1 0 0 = C) ∧
    ¬ Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 0) := by
  refine ⟨margin_one, fun τ => bootstrap_ceiling le_rfl τ,
    insertion_gram_prime_three_fails.1,
    insertion_gram_prime_three_fails.2,
    fun C => pole_normalisation_not_core_scale.2.2 C,
    constant_scale_not_tendsto_zero (by norm_num)⟩

end GppECorrArpPositivity

#print axioms GppECorrArpPositivity.margin_lt_two
#print axioms GppECorrArpPositivity.one_lt_margin_iff
#print axioms GppECorrArpPositivity.exists_margin_gt_of_lt_two
#print axioms GppECorrArpPositivity.bootstrap_ceiling
#print axioms GppECorrArpPositivity.power_bootstrap_cancels
#print axioms GppECorrArpPositivity.pole_normalisation_not_core_scale
#print axioms GppECorrArpPositivity.gramForm_nonneg_iff
#print axioms GppECorrArpPositivity.gramForm_violating_packet
#print axioms GppECorrArpPositivity.primeCoeff_two_lt_half
#print axioms GppECorrArpPositivity.half_lt_primeCoeff_three
#print axioms GppECorrArpPositivity.insertion_gram_prime_three_fails
#print axioms GppECorrArpPositivity.primeCoeff_le_two_div_exp
#print axioms GppECorrArpPositivity.constant_scale_not_tendsto_zero
#print axioms GppECorrArpPositivity.positivity_no_vanishing_constant
#print axioms GppECorrArpPositivity.gramForm_flip_threshold
#print axioms GppECorrArpPositivity.theta_coeff_gt
#print axioms GppECorrArpPositivity.arp_positivity_countermodel_package
