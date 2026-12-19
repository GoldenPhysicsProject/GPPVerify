import GppVerify.RiemannHypothesis.ECorrOrientedChannels

/-!
# Real form / orientation line: line, trivialisation, section membership

The complex oriented channel decomposition (`ECorrOrientedChannels`)
constructs the channel section `α p` in the complexification of an
orientation line and classifies the sign law as the section lying on a
positive ray. This module separates the three data that the words
"orientation line bundle with trivialisation" conflate, and prices each
one exactly.

## Results

* A real form is a rotated real line `exp (φ * I) * ℝ` (`InRealForm`), a
  positive ray is `exp (φ * I) * ℝ≥0` (`InPositiveRay`). Per prime, the
  choice of form is vacuous: every complex value lies in a positive ray
  of some real form, its own argument (`exists_inPositiveRay`). A
  trivialisation chosen prime by prime therefore constrains nothing.
* The squared line is canonical. For a real line `ℓ`, `ℓ ⊗ ℓ` has a
  canonical positive ray (squares), with no sign choice: the
  determinant/Pfaffian reading is `pf = α p`, `det = (α p) ^ 2`, and
  `DetRay` says the determinant section lies in that canonical ray.
  One depth already decides: `(∃ r ≥ 0, z ^ 2 = r) ↔ z.im = 0`
  (`sq_mem_nonneg_ray_iff_im_eq_zero`), so `DetRay` is exactly reality
  at the primes (`detRay_iff_prime_real`). The half-plane version at
  even depths only, where the orientation sign is `ε ^ (2m) = 1`
  canonically, is also exactly reality (`evenTower_iff_prime_real`):
  the choice-free part of the sign law is already the whole anchor.
* A common real form is content. `CommonRealForm α` says one angle `φ`
  serves every prime. Under global compatibility it pins the centre
  (`tau_eq_zero_of_commonRealForm_globalCompat`): the squares
  `(α p) ^ 2` are all equal, so `τ * log (3 / 2)` and `τ * log (5 / 3)`
  are both multiples of `π`, and the two logarithms are
  incommensurable (`nat_log_ratio`). The angle `φ` need not be known,
  and need not be `0`: commonality across three primes is the content.
  Two primes do not suffice (`commonRealForm_two_primes_not_pin`):
  at `τ = π / log (5 / 3)` the values at `3` and `5` are negatives of
  each other, on one common real line, with `τ ≠ 0`.
* A global orientation sign is stronger than a per-prime sign.
  `GlobalOrient` is one `ε` for every prime tower; it implies
  `OrientMult`, under unimodularity it forces `α p = ε` at every prime,
  and the flip fails it (`not_globalOrient_flipChar`): a trivialisation
  over a connected base has one sign, not one sign per prime boundary.
  The real shift satisfies it (`globalOrient_alphaTheta`); unitarity
  remains its gate.
* Countermodel package at `τ = 1`
  (`mTau_one_realForm_countermodel`): composite `K`-invariance holds,
  a per-prime positive ray exists at every prime (vacuously), and the
  common real form, the global orientation sign, the determinant ray,
  and the even-depth tower all fail. The located receipts are
  `Im (α 2 ^ 2) > 0` (determinant section off the canonical ray at
  `n = 4`, although its real part is positive) and
  `Re (α 2 ^ 4) < 0` (the canonical even-depth half-plane condition
  fails at `n = 16`, although depth `2` passes).

Exact scope. Coefficient-level algebra and elementary trigonometry.
The orientation line, its trivialisations, and the determinant ray are
modelled at the level of the channel values they would constrain; no
bundle over a prime boundary and no sewing operator is constructed, and
section membership in a real form is classified, not derived from
sewing data. `s = Δ` regardless; this is the mechanism layer.

Unconditional. No `sorry`, no axioms beyond the standard three, no named
premises.
-/

namespace GppECorrRealFormLine

open GppAdditiveCoupling GppSewingFormSpec GppSewingAdjunctionIndependence
  GppECorrKleinReality GppECorrDiameterPosition GppECorrOrientedChannels

/-! ### Real forms and positive rays -/

/-- The channel value lies in the real form `exp (φ * I) * ℝ`: a rotated
real line in `ℂ`. The angle `φ` is the trivialisation data. -/
def InRealForm (φ : ℝ) (z : ℂ) : Prop :=
  ∃ r : ℝ, z = Complex.exp ((φ : ℂ) * Complex.I) * (r : ℂ)

/-- The channel value lies in the positive ray `exp (φ * I) * ℝ≥0` of
that real form. -/
def InPositiveRay (φ : ℝ) (z : ℂ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ z = Complex.exp ((φ : ℂ) * Complex.I) * (r : ℂ)

/-- One real form, with one angle, contains every prime channel. This is
the content a trivialisation over a connected base would have: the
angle is common, not chosen prime by prime. -/
def CommonRealForm (α : ℕ → ℂ) : Prop :=
  ∃ φ : ℝ, ∀ p : ℕ, p.Prime → InRealForm φ (α p)

/-- One orientation sign for every prime tower: the trivialisation sign
of an orientation line over a connected base, as opposed to one sign
per prime boundary component (`OrientMult`). -/
def GlobalOrient (α : ℕ → ℂ) : Prop :=
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 ≤ ε ^ k * (α p ^ k).re

/-- The determinant section lies in the canonical positive ray of the
squared orientation line: `(α p) ^ 2` is a nonnegative real. In
Pfaffian language `α p` is the Pfaffian section and `(α p) ^ 2` the
determinant section; the squared line needs no sign choice. -/
def DetRay (α : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℝ, 0 ≤ r ∧ (α p) ^ 2 = (r : ℂ)

/-- The even-depth half-plane tower: at even depths the orientation
sign is `ε ^ (2m) = 1` for either choice of `ε`, so this condition is
canonical, with no trivialisation choice in it. -/
def EvenTower (α : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 ≤ ((α p) ^ (2 * m)).re

/-- A positive ray sits inside its real form. -/
theorem inRealForm_of_inPositiveRay {φ : ℝ} {z : ℂ}
    (h : InPositiveRay φ z) : InRealForm φ z := by
  obtain ⟨r, -, hz⟩ := h
  exact ⟨r, hz⟩

/-- **Per-prime trivialisation is vacuous.** Every complex value lies
in the positive ray of some real form: its own argument. Choosing the
orientation line trivialisation prime by prime, after seeing the
channel, constrains nothing; the content of a trivialisation is that
one angle, or one sign, serves all primes at once. -/
theorem exists_inPositiveRay (z : ℂ) : ∃ φ : ℝ, InPositiveRay φ z := by
  refine ⟨Complex.arg z, ‖z‖, norm_nonneg z, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [mul_comm] at h
  exact h.symm

/-! ### The squared line: determinant ray and even depths -/

/-- **The determinant ray decides at one depth.** The square of a
channel value lies in the canonical positive ray of the squared line
exactly when the value is real. Ray membership is an equality
(`Im (z ^ 2) = 0` and `Re (z ^ 2) ≥ 0`), strictly stronger than the
half-plane condition `Re (z ^ 2) ≥ 0` at the same depth. -/
theorem sq_mem_nonneg_ray_iff_im_eq_zero {z : ℂ} :
    (∃ r : ℝ, 0 ≤ r ∧ z ^ 2 = (r : ℂ)) ↔ z.im = 0 := by
  constructor
  · rintro ⟨r, hr, hz⟩
    have hre : z.re ^ 2 - z.im ^ 2 = r := by
      have h := congrArg Complex.re hz
      simp [pow_two, Complex.mul_re] at h
      linarith
    have him : 2 * z.re * z.im = 0 := by
      have h := congrArg Complex.im hz
      simp [pow_two, Complex.mul_im] at h
      linarith
    by_contra hne
    have hre0 : z.re = 0 := by
      rcases mul_eq_zero.mp him with h | h
      · linarith
      · exact absurd h hne
    rw [hre0] at hre
    nlinarith [sq_pos_of_ne_zero hne]
  · intro him
    refine ⟨z.re ^ 2, sq_nonneg z.re, ?_⟩
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, him]

/-- **The canonical even-depth tower is reality.** The half-plane
condition at even depths only, where no orientation sign choice
appears, already forces the value real: applied to `z ^ 2` it is the
unoriented tower of `ECorrOrientedChannels`, whose positive ray is
`z ^ 2 ∈ ℝ≥0`. -/
theorem even_tower_iff_im_eq_zero {z : ℂ} :
    (∀ m : ℕ, 0 ≤ (z ^ (2 * m)).re) ↔ z.im = 0 := by
  constructor
  · intro h
    have h2 : ∀ m : ℕ, 0 ≤ ((z ^ 2) ^ m).re := by
      intro m
      have e : (z ^ 2) ^ m = z ^ (2 * m) := by rw [← pow_mul]
      rw [e]
      exact h m
    obtain ⟨r, hr, hz⟩ := nonneg_re_pow_iff.mp h2
    exact sq_mem_nonneg_ray_iff_im_eq_zero.mp ⟨r, hr, hz⟩
  · intro him m
    have hz : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hz, ← Complex.ofReal_pow, Complex.ofReal_re]
    have e : z.re ^ (2 * m) = (z.re ^ 2) ^ m := by rw [← pow_mul]
    rw [e]
    exact pow_nonneg (sq_nonneg z.re) m

/-- **`DetRay` is exactly reality at the primes.** Adjoining that the
determinant section lies in the canonical positive ray of the squared
orientation line is adjoining a real form containing the prime
channels, at one depth per prime. -/
theorem detRay_iff_prime_real {α : ℕ → ℂ} :
    DetRay α ↔ ∀ p : ℕ, p.Prime → (α p).im = 0 := by
  constructor
  · intro h p hp
    exact sq_mem_nonneg_ray_iff_im_eq_zero.mp (h p hp)
  · intro h p hp
    exact sq_mem_nonneg_ray_iff_im_eq_zero.mpr (h p hp)

/-- **`EvenTower` is exactly reality at the primes.** The choice-free
part of the orientation sign law is already the whole anchor. -/
theorem evenTower_iff_prime_real {α : ℕ → ℂ} :
    EvenTower α ↔ ∀ p : ℕ, p.Prime → (α p).im = 0 := by
  constructor
  · intro h p hp
    exact even_tower_iff_im_eq_zero.mp (h p hp)
  · intro h p hp
    exact even_tower_iff_im_eq_zero.mpr (h p hp)

/-! ### Global orientation sign -/

/-- A global orientation sign is a per-prime orientation sign. -/
theorem orientMult_of_globalOrient {α : ℕ → ℂ}
    (h : GlobalOrient α) : OrientMult α := by
  obtain ⟨ε, hε, hk⟩ := h
  exact fun p hp => ⟨ε, hε, hk p hp⟩

/-- Under unimodularity a global orientation sign forces every prime
value to be that sign: `α p = ε` at every prime, not `α p ∈ {1, -1}`
with the choice varying by prime. -/
theorem globalOrient_unimodular {α : ℕ → ℂ} {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hk : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 ≤ ε ^ k * (α p ^ k).re)
    (hU : Unimodular α) {p : ℕ} (hp : p.Prime) : α p = (ε : ℂ) :=
  eq_eps_of_norm_eq_one_of_oriented hε (hU p hp.one_le) (hk p hp)

/-- **The flip fails the global sign.** It satisfies `OrientMult` with
sign `-1` at `2` and `1` elsewhere; one sign for the whole base
cannot orient both towers. A trivialisation over a connected base is
therefore strictly stronger than per-component trivialisations, and
the flip is the separating control. -/
theorem not_globalOrient_flipChar : ¬ GlobalOrient flipChar := by
  rintro ⟨ε, hε, hk⟩
  rcases hε with rfl | rfl
  · have h := hk 2 Nat.prime_two 1
    have h2 : flipChar 2 = -1 := by simp [flipChar]
    rw [h2] at h
    norm_num at h
  · have h := hk 3 Nat.prime_three 1
    have h3 : flipChar 3 = 1 := by simp [flipChar]
    rw [h3] at h
    norm_num at h

/-- The real shift satisfies the global orientation sign with
`ε = 1`: its prime channels lie on the common positive ray.
Unitarity, not any orientation datum, is the gate that kills `F_θ`. -/
theorem globalOrient_alphaTheta (θ : ℝ) : GlobalOrient (alphaTheta θ) := by
  refine ⟨1, Or.inl rfl, fun p hp => ?_⟩
  apply oriented_of_eq_eps_mul_nonneg (Or.inl rfl)
    (Real.rpow_nonneg (Nat.cast_nonneg p) θ)
  simp [alphaTheta]

/-- Reality at the primes is a common real form at angle `0`. -/
theorem commonRealForm_of_prime_real {α : ℕ → ℂ}
    (h : ∀ p : ℕ, p.Prime → (α p).im = 0) : CommonRealForm α := by
  refine ⟨0, fun p hp => ⟨(α p).re, ?_⟩⟩
  apply Complex.ext <;> simp [h p hp]

/-- The flip lies in a common real form (angle `0`): commonality of
the form does not kill the flip; global compatibility does. -/
theorem commonRealForm_flipChar : CommonRealForm flipChar :=
  commonRealForm_of_prime_real (fun p _ => by
    simp only [flipChar]
    split_ifs <;> simp)

/-- The real shift lies in a common real form (angle `0`) for every
`θ`: commonality does not kill `F_θ`; unitarity does. -/
theorem commonRealForm_alphaTheta (θ : ℝ) :
    CommonRealForm (alphaTheta θ) :=
  commonRealForm_of_prime_real (fun p _ => by simp [alphaTheta])

/-! ### A common real form pins the centre -/

/-- The logarithms of `3 / 2` and `5 / 3` are incommensurable:
`a * log (3 / 2) = b * log (5 / 3)` with natural `a, b` forces
`a = b = 0`, by unique factorisation at the prime `5`. -/
theorem nat_log_ratio {a b : ℕ}
    (h : (a : ℝ) * Real.log (3 / 2) = (b : ℝ) * Real.log (5 / 3)) :
    a = 0 ∧ b = 0 := by
  have h32 : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h53 : (0 : ℝ) < Real.log (5 / 3) := Real.log_pos (by norm_num)
  have hlog : Real.log ((3 / 2 : ℝ) ^ a) = Real.log ((5 / 3 : ℝ) ^ b) := by
    rw [Real.log_pow, Real.log_pow]
    exact h
  have heq : (3 / 2 : ℝ) ^ a = (5 / 3 : ℝ) ^ b :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) hlog
  rw [div_pow, div_pow, div_eq_div_iff (by positivity) (by positivity)] at heq
  have hnat : 3 ^ (a + b) = 2 ^ a * 5 ^ b := by
    have h' : ((3 ^ (a + b) : ℕ) : ℝ) = ((2 ^ a * 5 ^ b : ℕ) : ℝ) := by
      push_cast
      rw [pow_add]
      linarith [heq]
    exact_mod_cast h'
  have hb : b = 0 := by
    by_contra hb
    have h5dvd : 5 ∣ 3 ^ (a + b) := by
      rw [hnat]
      exact dvd_mul_of_dvd_right (dvd_pow_self 5 hb) _
    have h53' := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h5dvd
    omega
  refine ⟨?_, hb⟩
  rw [hb] at h
  simp only [Nat.cast_zero, zero_mul] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact_mod_cast h'
  · linarith

/-- **A common real form pins the centre under global
compatibility.** One angle `φ` for every prime channel, with `φ`
unknown and not assumed `0`, already forces `τ = 0`: unimodularity
makes the real coordinate `±1`, so the squares `(α p) ^ 2` are one
common value at `2, 3, 5`; hence `τ * log (3 / 2)` and
`τ * log (5 / 3)` are multiples of `π`, and incommensurability
(`nat_log_ratio`) leaves `τ = 0`. Commonality across three primes is
the whole content; the trivialisation angle itself is free. -/
theorem tau_eq_zero_of_commonRealForm_globalCompat {α : ℕ → ℂ} {τ : ℝ}
    (h : GlobalCompat α τ) (hform : CommonRealForm α) : τ = 0 := by
  obtain ⟨φ, hφ⟩ := hform
  -- The square at every prime is the common value `exp (φ * I) ^ 2`.
  have hsq : ∀ p : ℕ, p.Prime → (α p) ^ 2 =
      Complex.exp ((φ : ℂ) * Complex.I) ^ 2 := by
    intro p hp
    obtain ⟨r, hr⟩ := hφ p hp
    have hnorm : ‖α p‖ = 1 := globalCompat_localUnitary h p hp
    rw [hr, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real] at hnorm
    have hr2 : r ^ 2 = 1 := by
      have : |r| = 1 := by simpa [Real.norm_eq_abs] using hnorm
      rw [← sq_abs, this]
      norm_num
    rw [hr, mul_pow, ← Complex.ofReal_pow, hr2]
    simp
  -- Equal squares at `2, 3` and at `3, 5` give the two period equations.
  have hperiod : ∀ p q : ℕ, p.Prime → q.Prime →
      ∃ n : ℤ, τ * (Real.log p - Real.log q) = (n : ℝ) * Real.pi := by
    intro p q hp hq
    have heq : Complex.exp (Complex.I * ((2 * τ * Real.log p : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * τ * Real.log q : ℝ) : ℂ)) := by
      have hsp : (α p) ^ 2 =
          Complex.exp (Complex.I * ((2 * τ * Real.log p : ℝ) : ℂ)) := by
        rw [h p hp, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hsq' : (α q) ^ 2 =
          Complex.exp (Complex.I * ((2 * τ * Real.log q : ℝ) : ℂ)) := by
        rw [h q hq, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [← hsp, ← hsq', hsq p hp, hsq q hq]
    have hsub : Complex.exp
        (Complex.I * ((2 * τ * (Real.log p - Real.log q) : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((2 * τ * (Real.log p - Real.log q) : ℝ) : ℂ) =
          Complex.I * ((2 * τ * Real.log p : ℝ) : ℂ) -
            Complex.I * ((2 * τ * Real.log q : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq_one hsub
    refine ⟨n, ?_⟩
    have : 2 * (τ * (Real.log p - Real.log q)) = 2 * ((n : ℝ) * Real.pi) := by
      linear_combination hn
    linarith
  obtain ⟨n, hn⟩ := hperiod 3 2 Nat.prime_three Nat.prime_two
  obtain ⟨m, hm⟩ := hperiod 5 3 Nat.prime_five Nat.prime_three
  have h32 : Real.log ((3 : ℕ) : ℝ) - Real.log ((2 : ℕ) : ℝ) =
      Real.log (3 / 2) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h53 : Real.log ((5 : ℕ) : ℝ) - Real.log ((3 : ℕ) : ℝ) =
      Real.log (5 / 3) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [h32] at hn
  rw [h53] at hm
  by_contra hτ
  -- Cross-multiplying the period equations removes `τ` and `π`.
  have hcross : (m : ℝ) * Real.log (3 / 2) = (n : ℝ) * Real.log (5 / 3) := by
    have h1 : τ * ((m : ℝ) * Real.log (3 / 2) -
        (n : ℝ) * Real.log (5 / 3)) = 0 := by
      have e1 : (m : ℝ) * (τ * Real.log (3 / 2)) =
          (n : ℝ) * (τ * Real.log (5 / 3)) := by
        rw [hn, hm]
        ring
      linarith
    have h2 := (mul_eq_zero.mp h1).resolve_left hτ
    linarith
  have h32pos : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h53pos : (0 : ℝ) < Real.log (5 / 3) := Real.log_pos (by norm_num)
  have habs : ((m.natAbs : ℕ) : ℝ) * Real.log (3 / 2) =
      ((n.natAbs : ℕ) : ℝ) * Real.log (5 / 3) := by
    have habs' := congrArg abs hcross
    rw [abs_mul, abs_mul, abs_of_pos h32pos, abs_of_pos h53pos] at habs'
    simpa [Nat.cast_natAbs, Int.cast_abs] using habs'
  obtain ⟨hm0, -⟩ := nat_log_ratio habs
  have hm' : m = 0 := Int.natAbs_eq_zero.mp hm0
  rw [hm'] at hm
  simp only [Int.cast_zero, zero_mul] at hm
  exact hτ ((mul_eq_zero.mp hm).resolve_right h53pos.ne')

/-- **Two primes do not suffice for a common real form.** At
`τ = π / log (5 / 3) ≠ 0` the values at `3` and `5` lie on one common
real line, as negatives of each other. The third prime is what
incommensurability needs; a common form at two primes is a discrete
ambiguity, like reality at one prime. -/
theorem commonRealForm_two_primes_not_pin :
    ∃ τ : ℝ, τ ≠ 0 ∧ ∃ φ : ℝ,
      InRealForm φ (GppAdditiveCoupling.mTau τ 3) ∧
      InRealForm φ (GppAdditiveCoupling.mTau τ 5) := by
  set τ : ℝ := Real.pi / Real.log (5 / 3) with hτdef
  have hlog53 : (0 : ℝ) < Real.log (5 / 3) := Real.log_pos (by norm_num)
  have hτ : τ ≠ 0 := div_ne_zero Real.pi_ne_zero hlog53.ne'
  refine ⟨τ, hτ, τ * Real.log 3, ⟨1, ?_⟩, ⟨-1, ?_⟩⟩
  · show GppAdditiveCoupling.mTau τ 3 = _
    rw [GppAdditiveCoupling.mTau]
    simp only [Nat.cast_ofNat, Complex.ofReal_one, mul_one]
    congr 1
    push_cast
    ring
  · have hstep : τ * Real.log 5 = τ * Real.log 3 + Real.pi := by
      have hdiv : Real.log (5 / 3 : ℝ) = Real.log 5 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num)]
      have hmul : τ * (Real.log 5 - Real.log 3) = Real.pi := by
        rw [← hdiv, hτdef, div_mul_cancel₀ _ hlog53.ne']
      linarith
    show GppAdditiveCoupling.mTau τ 5 = _
    rw [GppAdditiveCoupling.mTau]
    simp only [Nat.cast_ofNat]
    have e : Complex.I * ((τ * Real.log 5 : ℝ) : ℂ) =
        ((τ * Real.log 3 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
      rw [hstep]
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_pi_mul_I]
    push_cast
    ring

/-! ### Falsifier receipts at `τ = 1` -/

/-- The determinant section at `2` is off the canonical ray at
`τ = 1`: `Im (α 2 ^ 2) = sin (2 log 2) > 0`, although
`Re (α 2 ^ 2) > 0`. Half-plane membership at depth `2` passes;
ray membership, the determinant condition, already fails at `n = 4`. -/
theorem channel_mTau_one_two_two_im_pos :
    0 < (channel (GppAdditiveCoupling.mTau 1) 2 2).im := by
  have h : channel (GppAdditiveCoupling.mTau 1) 2 2 =
      Complex.exp (Complex.I * ((2 * Real.log 2 : ℝ) : ℂ)) := by
    rw [channel, globalCompat_mTau 1 2 Nat.prime_two, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    linarith
  · linarith [Real.pi_gt_three, Real.log_two_lt_d9]

/-- The canonical even-depth half-plane condition fails at `τ = 1`,
depth `4`: `Re (α 2 ^ 4) = cos (4 log 2) < 0` at the channel
`n = 16`, although depth `2` passes. No orientation sign choice is
involved at even depths, so this is the located step for any
derivation of the sign law from the squared line alone. -/
theorem channel_mTau_one_two_four_re_neg :
    (channel (GppAdditiveCoupling.mTau 1) 2 4).re < 0 := by
  rw [channel_mTau_one_two_re]
  norm_num only [Nat.cast_ofNat]
  apply Real.cos_neg_of_pi_div_two_lt_of_lt
  · linarith [Real.pi_lt_d2, Real.log_two_gt_d9]
  · linarith [Real.pi_gt_three, Real.log_two_lt_d9]

/-- Finite even depth does not pin: depth `2` passes the canonical
condition at `τ = 1`, depth `4` fails it. -/
theorem finite_even_depth_mTau_one :
    0 ≤ (channel (GppAdditiveCoupling.mTau 1) 2 2).re ∧
    (channel (GppAdditiveCoupling.mTau 1) 2 4).re < 0 :=
  ⟨channel_mTau_one_two_two_re_pos.le, channel_mTau_one_two_four_re_neg⟩

/-- No common real form contains the prime channels at `τ = 1`. -/
theorem not_commonRealForm_mTau_one :
    ¬ CommonRealForm (GppAdditiveCoupling.mTau 1) := by
  intro hform
  have hτ := tau_eq_zero_of_commonRealForm_globalCompat
    (globalCompat_mTau 1) hform
  norm_num at hτ

/-- No global orientation sign orients the towers at `τ = 1`. -/
theorem not_globalOrient_mTau_one :
    ¬ GlobalOrient (GppAdditiveCoupling.mTau 1) :=
  fun h => not_orientMult_mTau_one (orientMult_of_globalOrient h)

/-- The determinant section is off the canonical ray at `τ = 1`. -/
theorem not_detRay_mTau_one : ¬ DetRay (GppAdditiveCoupling.mTau 1) := by
  rw [detRay_iff_prime_real]
  intro h
  have h2 := h 2 Nat.prime_two
  have hpos := channel_mTau_one_two_one_im_pos
  rw [channel] at hpos
  simp only [pow_one] at hpos
  linarith

/-- The canonical even-depth tower fails at `τ = 1`. -/
theorem not_evenTower_mTau_one : ¬ EvenTower (GppAdditiveCoupling.mTau 1) := by
  rw [evenTower_iff_prime_real]
  intro h
  have h2 := h 2 Nat.prime_two
  have hpos := channel_mTau_one_two_one_im_pos
  rw [channel] at hpos
  simp only [pow_one] at hpos
  linarith

/-! ### The countermodel package -/

/-- **Countermodel.** At `τ = 1`: composite `K`-invariance holds, a
per-prime positive ray exists at every prime (the vacuous
trivialisation), and the common real form, the global orientation
sign, the determinant ray, and the canonical even-depth tower all
fail. The orientation line and its per-prime trivialisations therefore
do not supply section membership in a real form; commonality of the
angle, globality of the sign, and ray membership of the determinant
section are each exactly the missing clause, at the strengths
classified above. -/
theorem mTau_one_realForm_countermodel :
    KInv (GppAdditiveCoupling.mTau 1) ∧
    (∀ p : ℕ, p.Prime →
      ∃ φ : ℝ, InPositiveRay φ (GppAdditiveCoupling.mTau 1 p)) ∧
    ¬ CommonRealForm (GppAdditiveCoupling.mTau 1) ∧
    ¬ GlobalOrient (GppAdditiveCoupling.mTau 1) ∧
    ¬ DetRay (GppAdditiveCoupling.mTau 1) ∧
    ¬ EvenTower (GppAdditiveCoupling.mTau 1) :=
  ⟨kInv_mTau 1, fun _ _ => exists_inPositiveRay _,
    not_commonRealForm_mTau_one, not_globalOrient_mTau_one,
    not_detRay_mTau_one, not_evenTower_mTau_one⟩

end GppECorrRealFormLine

#print axioms GppECorrRealFormLine.exists_inPositiveRay
#print axioms GppECorrRealFormLine.sq_mem_nonneg_ray_iff_im_eq_zero
#print axioms GppECorrRealFormLine.even_tower_iff_im_eq_zero
#print axioms GppECorrRealFormLine.detRay_iff_prime_real
#print axioms GppECorrRealFormLine.evenTower_iff_prime_real
#print axioms GppECorrRealFormLine.not_globalOrient_flipChar
#print axioms GppECorrRealFormLine.globalOrient_alphaTheta
#print axioms GppECorrRealFormLine.nat_log_ratio
#print axioms GppECorrRealFormLine.tau_eq_zero_of_commonRealForm_globalCompat
#print axioms GppECorrRealFormLine.commonRealForm_two_primes_not_pin
#print axioms GppECorrRealFormLine.channel_mTau_one_two_two_im_pos
#print axioms GppECorrRealFormLine.channel_mTau_one_two_four_re_neg
#print axioms GppECorrRealFormLine.mTau_one_realForm_countermodel
