/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import Mathlib
import GppVerify.RiemannHypothesis.SewingFormSpec

/-!
# The vacuum premise and `GlobalCompat`: a common continuous eigenvector is a character

`SewingFormSpec` carries three separate premises on a prime-indexed family `α p`: `LocalUnitary`
(`‖α p‖ = 1`), `GlobalCompat` (`α p = exp(I τ log p)` for one real `τ`), `ArchTrivial` (`τ = 0`).
This module proves what the **existence of a vacuum** does to level 2.

## The object

For a prime `p` the dilation correspondence acts on a boundary function `ψ` on `(0, ∞)` by the
unitary normalization `V_p ψ = √p · ψ(p ·)` (`√p` is the half-density Jacobian: on the measure
`dx` the plain pullback has norm² scaling `p⁻¹`).  A **vacuum with multiplier `α`** is a `ψ`
satisfying `√p · ψ(p x) = α p · ψ(x)` for every `x > 0` and every prime `p`.

## What is proved

* `char_exp`: a continuous multiplicative `χ : ℝ → ℂ` with `χ 0 = 1` is `t ↦ exp(λ t)`.
* `two_lag_exponential`: a continuous nonzero `h` with two quasi-periods `a, b`, `a / b`
  irrational, satisfies `h(u + t) = exp(λ t) h(u)` for all `t, u`.
* `irrational_log_ratio`: distinct primes have `log p / log q` irrational.
* **forward** (`vacuum_globalCompat`): a continuous vacuum, nonzero at one point, with unimodular
  multiplier, gives `∃ τ, GlobalCompat α τ`, literally the tree's definition.
* **converse** (`vacuum_of_globalCompat`): `GlobalCompat α τ` is realised by the explicit
  continuous vacuum `ψ(x) = x^{−1/2 + iτ}`.
* **uniqueness** (`globalCompat_tau_unique`): `τ` is determined by `α`.
* **centred** (`centred_vacuum`): a continuous vacuum with multiplier `1` at every prime is
  `c · x^{−1/2}`; with `ArchTrivial τ` this is the `GlobalCompat` multiplier `1`
  (`levels_two_three`).
* **signs** (`vacuum_sign_trivial`, `single_prime_sign_allowed`): sign multipliers `s_p² = 1` at
  *both* primes `2` and `3` force `s₂ = s₃ = 1` and `ψ = C · x^{−1/2}`; a sign at a *single* prime is
  allowed (`x^{−1/2 + iπ/log 2}`).  So the Liouville-type twist `α_p = −1` has no continuous vacuum;
  the exclusion needs two incommensurable lags (density plus continuity), not connectedness alone.
* control (`psiP_eigen`, `psiP_not_vacuum`): the single-prime log-periodic family
  `x^{−1/2}(2 + sin(2π log x / log p))` is a `V_p`-fixed vector that is not `c · x^{−1/2}`.

## Scope, stated exactly

* The premise is **pointwise everywhere**: the eigen-equation at every `x > 0` for every prime,
  `ψ` **continuous** on `(0, ∞)`, nonzero at one point.  A vacuum delivered as an `L²` class,
  distribution, or generalized eigenvector in a rigged space does **not** feed these theorems; the
  regularity/representative step between such an object and a continuous `ψ` is an **open joint**
  and is not discharged here.
* Existence of a vacuum for the sewing correspondence is **not** proved; this module derives the
  consequences of a vacuum, and the boundary-pairing identification (the half-density
  normalization on `dx`) is a named premise elsewhere.
* Level 3 (`ArchTrivial`) is not derived.
-/

open Set MeasureTheory intervalIntegral

namespace GppVacuumGlobalCompat

/-- A continuous multiplicative `χ : ℝ → ℂ` with `χ 0 = 1` is `t ↦ exp (λ t)`. -/
theorem char_exp (χ : ℝ → ℂ) (hc : Continuous χ) (hmul : ∀ s t, χ (s + t) = χ s * χ t)
    (h0 : χ 0 = 1) : ∃ l : ℂ, ∀ t, χ t = Complex.exp (l * t) := by
  -- step 1: a window δ with ∫_0^δ χ ≠ 0
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∫ s in (0:ℝ)..δ, χ s ≠ 0 := by
    obtain ⟨ε, hε, hεs⟩ := Metric.continuousAt_iff.mp hc.continuousAt (1 / 2) (by norm_num)
    refine ⟨ε / 2, by linarith, ?_⟩
    intro hz
    have hb : ‖∫ s in (0:ℝ)..(ε / 2), (χ s - 1)‖ ≤ (1 / 2) * |ε / 2 - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [uIoc_of_le (by linarith)] at hs
      have := hεs (x := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2])
      rw [dist_eq_norm, h0] at this
      exact this.le
    have hint : ∫ s in (0:ℝ)..(ε / 2), (χ s - 1) = (∫ s in (0:ℝ)..(ε / 2), χ s) - (ε / 2 : ℝ) := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const]
      simp
    have hn : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hint, hz, zero_sub, norm_neg, hn, sub_zero, abs_of_pos (by linarith)] at hb
    linarith
  obtain ⟨δ, hδpos, hcne⟩ := hδ
  set c : ℂ := ∫ s in (0:ℝ)..δ, χ s with hcdef
  -- step 2: smoothness: χ t * c = G(t+δ) - G t
  let G : ℝ → ℂ := fun t => ∫ s in (0:ℝ)..t, χ s
  have hG : ∀ t, HasDerivAt G (χ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hrel : ∀ t, χ t * c = G (t + δ) - G t := by
    intro t
    have : ∫ s in (0:ℝ)..δ, χ (t + s) = ∫ s in t..(t + δ), χ s := by
      have := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := δ) χ t
      rwa [add_zero] at this
    have e1 : ∫ s in (0:ℝ)..δ, χ (t + s) = χ t * c := by
      simp_rw [hmul t]; rw [intervalIntegral.integral_const_mul]
    rw [← e1, this]
    exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have hder : ∀ t, HasDerivAt χ (((χ δ - 1) / c) * χ t) t := by
    intro t
    have h1 : HasDerivAt (fun t => c⁻¹ * (G (t + δ) - G t)) (c⁻¹ * (χ (t + δ) - χ t)) t := by
      have a1 : HasDerivAt (fun t => G (t + δ)) (χ (t + δ)) t := by
        simpa using (hG (t + δ)).comp_add_const t δ
      exact (a1.sub (hG t)).const_mul c⁻¹
    have hfun : (fun t => c⁻¹ * (G (t + δ) - G t)) = χ := by
      ext t; rw [← hrel t]; field_simp
    rw [hfun] at h1
    convert h1 using 1
    rw [hmul t δ]; field_simp
  -- step 3: ODE uniqueness
  refine ⟨(χ δ - 1) / c, fun t => ?_⟩
  set l := (χ δ - 1) / c
  have hd : ∀ t, HasDerivAt (fun t : ℝ => χ t * Complex.exp (-(l * t))) 0 t := by
    intro t
    have e : HasDerivAt (fun t : ℝ => Complex.exp (-(l * t))) (Complex.exp (-(l * t)) * (-l)) t := by
      have := ((hasDerivAt_id (t:ℝ)).ofReal_comp.const_mul l).neg.cexp
      simpa using this
    have := (hder t).mul e
    convert this using 1
    ring
  have hconst : ∀ t, χ t * Complex.exp (-(l * t)) = χ 0 * Complex.exp (-(l * (0:ℝ))) :=
    fun t => is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  have := hconst t
  simp [h0] at this
  have hne : Complex.exp (-(l * t)) ≠ 0 := Complex.exp_ne_zero _
  calc χ t = χ t * Complex.exp (-(l * t)) * Complex.exp (l * t) := by
        rw [mul_assoc, ← Complex.exp_add]; simp
    _ = _ := by rw [this, one_mul]

/-- **Two incommensurable quasi-periods force an exponential.**  A continuous nonzero
`h : ℝ → ℂ` with `h(u+a) = α h(u)` and `h(u+b) = β h(u)`, `a/b` irrational, has
`α = exp(λ a)`, `β = exp(λ b)` for a single `λ`. -/
theorem two_lag_exponential (h : ℝ → ℂ) (hc : Continuous h) {u₀ : ℝ} (hu₀ : h u₀ ≠ 0)
    {a b : ℝ} (α β : ℂ) (ha : ∀ u, h (u + a) = α * h u) (hb : ∀ u, h (u + b) = β * h u)
    (hab : Irrational (a / b)) :
    ∃ l : ℂ, (∀ t u, h (u + t) = Complex.exp (l * t) * h u) ∧
      α = Complex.exp (l * a) ∧ β = Complex.exp (l * b) := by
  let Z : AddSubgroup ℝ :=
    { carrier := {t | ∀ u, h (u + t) * h u₀ = h (u₀ + t) * h u}
      zero_mem' := fun u => by simp [mul_comm]
      add_mem' := fun {s t} hs ht u => by
        have h1 := ht (u + s)
        have h2 := hs u
        have h3 := ht (u₀ + s)
        rw [← add_assoc, ← add_assoc]
        apply mul_left_cancel₀ hu₀
        linear_combination (h u₀) * h1 + (h (u₀ + t)) * h2 - (h u) * h3
      neg_mem' := fun {t} ht u => by
        have h1 := ht (u + -t)
        have h3 := ht (u₀ + -t)
        rw [add_assoc, neg_add_cancel, add_zero] at h1 h3
        have hA : h (u₀ + t) ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at h3
          exact hu₀ (mul_self_eq_zero.mp h3)
        apply mul_left_cancel₀ hA
        linear_combination (-(h u₀)) * h1 + (h u) * h3 }
  have hclosed : IsClosed (Z : Set ℝ) := by
    have : (Z : Set ℝ) = ⋂ u : ℝ, {t | h (u + t) * h u₀ = h (u₀ + t) * h u} := by
      ext t; simp [Z]
    rw [this]
    exact isClosed_iInter fun u => isClosed_eq
      ((hc.comp (continuous_const.add continuous_id)).mul continuous_const)
      ((hc.comp (continuous_const.add continuous_id)).mul continuous_const)
  have hsub : (AddSubgroup.closure {a, b} : Set ℝ) ⊆ Z := by
    have : AddSubgroup.closure {a, b} ≤ Z := by
      rw [AddSubgroup.closure_le]
      intro t ht
      rcases ht with rfl | rfl
      · intro u; show h (u + t) * h u₀ = h (u₀ + t) * h u
        rw [ha u, ha u₀]; ring
      · intro u; show h (u + t) * h u₀ = h (u₀ + t) * h u
        rw [hb u, hb u₀]; ring
    exact this
  have hdense := dense_addSubgroupClosure_pair_iff.mpr hab
  have hall : ∀ t : ℝ, ∀ u, h (u + t) * h u₀ = h (u₀ + t) * h u := by
    intro t
    have := hclosed.closure_subset_iff.mpr hsub
    rw [hdense.closure_eq] at this
    exact this (mem_univ t)
  let χ : ℝ → ℂ := fun t => h (u₀ + t) / h u₀
  have hχc : Continuous χ := (hc.comp (continuous_const.add continuous_id)).div_const _
  have hχm : ∀ s t, χ (s + t) = χ s * χ t := by
    intro s t
    have := hall t (u₀ + s)
    simp only [χ]
    rw [← add_assoc]
    field_simp
    linear_combination this
  have hχ0 : χ 0 = 1 := by simp [χ, hu₀]
  obtain ⟨l, hl⟩ := char_exp χ hχc hχm hχ0
  have hglob : ∀ t u, h (u + t) = Complex.exp (l * t) * h u := by
    intro t u
    have h1 := hall t u
    have h2 := hl t
    simp only [χ] at h2
    have h2' : h (u₀ + t) = Complex.exp (l * t) * h u₀ := by
      rw [← h2]; field_simp
    apply mul_left_cancel₀ hu₀
    linear_combination h1 + (h u) * h2'
  refine ⟨l, hglob, ?_, ?_⟩
  · have := hl a
    simp only [χ] at this
    rw [ha u₀] at this
    field_simp at this
    rw [← this]
  · have := hl b
    simp only [χ] at this
    rw [hb u₀] at this
    field_simp at this
    rw [← this]


/-! ### Distinct primes have irrational log-ratio. -/

theorem irrational_log_ratio {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Irrational (Real.log p / Real.log q) := by
  rintro ⟨r, hr⟩
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hrpos : 0 < r := by
    have : (0 : ℝ) < r := by rw [hr]; exact div_pos hlp hlq
    exact_mod_cast this
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hnum : 0 < r.num := Rat.num_pos.mpr hrpos
  have hrq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
  have e : (r.den : ℝ) * Real.log p = (r.num : ℝ) * Real.log q := by
    rw [hrq] at hr
    field_simp at hr
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = r.num := ⟨r.num.toNat, Int.toNat_of_nonneg hnum.le⟩
  have e2 : (r.den : ℝ) * Real.log p = (a : ℝ) * Real.log q := by
    rw [e, ← ha]; simp
  have hpow : (p : ℝ) ^ r.den = (q : ℝ) ^ a := by
    have h := congrArg Real.exp e2
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hp.pos),
      Real.exp_log (by exact_mod_cast hq.pos)] at h
    exact h
  have hnat : p ^ r.den = q ^ a := by exact_mod_cast hpow
  have hdvd : p ∣ q ^ a := by
    rw [← hnat]; exact dvd_pow_self p r.den_nz
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd))

/-- If `exp (l a) = exp (l b) = 1` for incommensurable `a, b`, then `l = 0`. -/
theorem exp_pair_eq_one {l : ℂ} {a b : ℝ} (hab : Irrational (a / b))
    (h1 : Complex.exp (l * a) = 1) (h2 : Complex.exp (l * b) = 1) : l = 0 := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h2
  by_contra hl
  have hb : b ≠ 0 := by
    rintro rfl
    exact hab ⟨0, by simp⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    rcases hk with h | h
    · exact hl h
    · exact hb h
  have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have key : l * ((a : ℂ) * k - (b : ℂ) * m) = 0 := by
    linear_combination (k : ℂ) * hm - (m : ℂ) * hk
  have key2 : (a : ℂ) * k - (b : ℂ) * m = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hl
    · exact h
  have key3 : a * (k : ℝ) = b * (m : ℝ) := by
    have : (a : ℂ) * (k : ℂ) = (b : ℂ) * (m : ℂ) := by linear_combination key2
    exact_mod_cast this
  refine hab ⟨(m : ℚ) / k, ?_⟩
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  push_cast
  field_simp
  linarith

/-- Complex half-density `u ↦ e^{u/2} ψ(e^u)`. -/
noncomputable def halfDensityC (ψ : ℝ → ℂ) (u : ℝ) : ℂ := (Real.exp (u / 2) : ℂ) * ψ (Real.exp u)

theorem halfDensityC_lag (ψ : ℝ → ℂ) (p : ℝ) (hp : 0 < p) (α : ℂ)
    (hV : ∀ x, 0 < x → (Real.sqrt p : ℂ) * ψ (p * x) = α * ψ x) (u : ℝ) :
    halfDensityC ψ (u + Real.log p) = α * halfDensityC ψ u := by
  unfold halfDensityC
  have e1 : Real.exp ((u + Real.log p) / 2) = Real.exp (u / 2) * Real.sqrt p := by
    rw [add_div, Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]
    congr 2; ring
  have e2 : Real.exp (u + Real.log p) = p * Real.exp u := by
    rw [Real.exp_add, Real.exp_log hp, mul_comm]
  rw [e1, e2, Complex.ofReal_mul]
  have := hV (Real.exp u) (Real.exp_pos u)
  calc (Real.exp (u / 2) : ℂ) * (Real.sqrt p : ℂ) * ψ (p * Real.exp u)
      = (Real.exp (u / 2) : ℂ) * ((Real.sqrt p : ℂ) * ψ (p * Real.exp u)) := by ring
    _ = _ := by rw [this]; ring


/-- The `exp`-form of a vacuum: `α p = exp (λ log p)` at every prime for one `λ`, together with the
global law `h(u + t) = exp (λ t) h(u)` for the half-density `h`. -/
theorem vacuum_exponential (ψ : ℝ → ℂ) (hψ : ContinuousOn ψ (Ioi 0))
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hne : ψ x₀ ≠ 0) (α : ℕ → ℂ)
    (hV : ∀ p : ℕ, p.Prime → ∀ x, 0 < x → (Real.sqrt p : ℂ) * ψ (p * x) = α p * ψ x) :
    ∃ l : ℂ, (∀ t u, halfDensityC ψ (u + t) = Complex.exp (l * t) * halfDensityC ψ u) ∧
      ∀ p : ℕ, p.Prime → α p = Complex.exp (l * Real.log p) := by
  have hcont : Continuous (halfDensityC ψ) := by
    unfold halfDensityC
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_id.div_const 2))).mul (hψ.comp_continuous Real.continuous_exp
        (fun u => Real.exp_pos u))
  have hu₀ : halfDensityC ψ (Real.log x₀) ≠ 0 := by
    unfold halfDensityC
    rw [Real.exp_log hx₀]
    exact mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') hne
  have h2 : (2:ℕ).Prime := Nat.prime_two
  have h3 : (3:ℕ).Prime := Nat.prime_three
  have hirr : Irrational (Real.log (2:ℕ) / Real.log (3:ℕ)) :=
    irrational_log_ratio h2 h3 (by norm_num)
  obtain ⟨l, hl, -, -⟩ := two_lag_exponential (halfDensityC ψ) hcont hu₀ (α 2) (α 3)
    (fun u => halfDensityC_lag ψ 2 (by norm_num) (α 2) (hV 2 h2) u)
    (fun u => halfDensityC_lag ψ 3 (by norm_num) (α 3) (hV 3 h3) u) hirr
  refine ⟨l, hl, fun p hp => ?_⟩
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have a1 := halfDensityC_lag ψ p hp0 (α p) (hV p hp) (Real.log x₀)
  have a2 := hl (Real.log p) (Real.log x₀)
  rw [a1] at a2
  exact mul_right_cancel₀ hu₀ (by rw [a2])

/-- **Forward.**  A continuous vacuum, nonzero at one point, with unimodular multiplier gives
the tree's `GlobalCompat` literally. -/
theorem vacuum_globalCompat (ψ : ℝ → ℂ) (hψ : ContinuousOn ψ (Ioi 0))
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hne : ψ x₀ ≠ 0) (α : ℕ → ℂ)
    (hV : ∀ p : ℕ, p.Prime → ∀ x, 0 < x → (Real.sqrt p : ℂ) * ψ (p * x) = α p * ψ x)
    (hU : GppSewingFormSpec.LocalUnitary α) :
    ∃ τ : ℝ, GppSewingFormSpec.GlobalCompat α τ := by
  obtain ⟨l, -, hl⟩ := vacuum_exponential ψ hψ hx₀ hne α hV
  have hre : l.re = 0 := by
    have h2 := hU 2 Nat.prime_two
    rw [hl 2 Nat.prime_two, Complex.norm_exp] at h2
    have hlog : 0 < Real.log ((2:ℕ) : ℝ) := Real.log_pos (by norm_num)
    have hre2 : (l * (Real.log ((2:ℕ) : ℝ) : ℂ)).re = l.re * Real.log ((2:ℕ) : ℝ) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hre2] at h2
    have h3 : l.re * Real.log ((2:ℕ) : ℝ) = 0 := Real.exp_eq_one_iff _ |>.mp h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd h hlog.ne'
  refine ⟨l.im, fun p hp => ?_⟩
  rw [hl p hp]
  congr 1
  apply Complex.ext <;> simp [hre]

/-- The explicit vacuum `ψ_τ(x) = x^{−1/2 + iτ}`. -/
noncomputable def vacuumτ (τ : ℝ) (x : ℝ) : ℂ := (x : ℂ) ^ ((-1 / 2 : ℂ) + Complex.I * τ)

theorem vacuumτ_continuousOn (τ : ℝ) : ContinuousOn (vacuumτ τ) (Ioi 0) := by
  unfold vacuumτ
  refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn (fun x hx => ?_)
  exact Complex.ofReal_mem_slitPlane.mpr hx

theorem vacuumτ_ne_zero (τ : ℝ) : vacuumτ τ 1 ≠ 0 := by
  unfold vacuumτ; simp

/-- **Converse, eigen-equation.**  `√p · ψ_τ(p x) = exp(I τ log p) · ψ_τ(x)`. -/
theorem vacuumτ_eigen (τ : ℝ) {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    (Real.sqrt p : ℂ) * vacuumτ τ (p * x)
      = Complex.exp (Complex.I * ((τ * Real.log p : ℝ) : ℂ)) * vacuumτ τ x := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hs : (Real.sqrt p : ℂ) = (p : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    have := Complex.ofReal_cpow hp.le (1 / 2 : ℝ)
    simpa using this
  unfold vacuumτ
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hp.le hx.le, hs, ← mul_assoc,
    ← Complex.cpow_add _ _ hp']
  have e : (1 : ℂ) / 2 + ((-1 / 2 : ℂ) + Complex.I * τ) = Complex.I * τ := by ring
  rw [e, Complex.cpow_def_of_ne_zero hp', ← Complex.ofReal_log hp.le]
  congr 2
  push_cast; ring

/-- **Converse.**  `GlobalCompat α τ` is realised by a continuous vacuum, nonzero at `x₀ = 1`,
with multiplier `α` at every prime. -/
theorem vacuum_of_globalCompat {α : ℕ → ℂ} {τ : ℝ} (h : GppSewingFormSpec.GlobalCompat α τ) :
    ContinuousOn (vacuumτ τ) (Ioi 0) ∧ vacuumτ τ 1 ≠ 0 ∧
      ∀ p : ℕ, p.Prime → ∀ x, 0 < x →
        (Real.sqrt p : ℂ) * vacuumτ τ (p * x) = α p * vacuumτ τ x := by
  refine ⟨vacuumτ_continuousOn τ, vacuumτ_ne_zero τ, fun p hp x hx => ?_⟩
  rw [vacuumτ_eigen τ (by exact_mod_cast hp.pos) hx, h p hp]

/-- `τ` is determined by `α`: the period `2π / log 2` of `p = 2` is killed by `p = 3`. -/
theorem globalCompat_tau_unique {α : ℕ → ℂ} {τ τ' : ℝ} (h : GppSewingFormSpec.GlobalCompat α τ)
    (h' : GppSewingFormSpec.GlobalCompat α τ') : τ = τ' := by
  have key : ∀ p : ℕ, p.Prime →
      Complex.exp ((Complex.I * ((τ - τ' : ℝ) : ℂ)) * (Real.log p : ℝ)) = 1 := by
    intro p hp
    have e := (h p hp).symm.trans (h' p hp)
    have e2 : (Complex.I * ((τ - τ' : ℝ) : ℂ)) * (Real.log p : ℝ)
        = Complex.I * ((τ * Real.log p : ℝ) : ℂ) - Complex.I * ((τ' * Real.log p : ℝ) : ℂ) := by
      push_cast; ring
    rw [e2, Complex.exp_sub, e]
    exact div_self (Complex.exp_ne_zero _)
  have hl : (Complex.I * ((τ - τ' : ℝ) : ℂ)) = 0 :=
    exp_pair_eq_one (irrational_log_ratio Nat.prime_two Nat.prime_three (by norm_num))
      (key 2 Nat.prime_two) (key 3 Nat.prime_three)
  have : ((τ - τ' : ℝ) : ℂ) = 0 := by
    rcases mul_eq_zero.mp hl with h0 | h0
    · exact absurd h0 Complex.I_ne_zero
    · exact h0
  have := Complex.ofReal_eq_zero.mp this
  linarith

/-- **Centred.**  A continuous vacuum with multiplier `1` at every prime is `c · x^{−1/2}`:
the trivial character, the self-dual half-density. -/
theorem centred_vacuum (ψ : ℝ → ℂ) (hψ : ContinuousOn ψ (Ioi 0))
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hne : ψ x₀ ≠ 0)
    (hV : ∀ p : ℕ, p.Prime → ∀ x, 0 < x → (Real.sqrt p : ℂ) * ψ (p * x) = ψ x) :
    ∃ c : ℂ, ∀ x, 0 < x → ψ x = c * (x : ℂ) ^ (-1 / 2 : ℂ) := by
  obtain ⟨l, hg, hl⟩ := vacuum_exponential ψ hψ hx₀ hne (fun _ => 1)
    (fun p hp x hx => by rw [one_mul]; exact hV p hp x hx)
  have hl0 : l = 0 := exp_pair_eq_one
    (irrational_log_ratio Nat.prime_two Nat.prime_three (by norm_num))
    (by rw [← hl 2 Nat.prime_two]) (by rw [← hl 3 Nat.prime_three])
  subst hl0
  have hconst : ∀ u, halfDensityC ψ u = halfDensityC ψ 0 := by
    intro u
    have := hg u 0
    simpa using this
  refine ⟨halfDensityC ψ 0, fun x hx => ?_⟩
  have h1 : ((Real.exp (Real.log x / 2) : ℝ) : ℂ) * ψ x = halfDensityC ψ 0 := by
    have := hconst (Real.log x)
    simpa only [halfDensityC, Real.exp_log hx] using this
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpow : (x : ℂ) ^ (-1 / 2 : ℂ) = Complex.exp (-((Real.log x / 2 : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hx', ← Complex.ofReal_log hx.le]
    congr 1; push_cast; ring
  have hexp : ((Real.exp (Real.log x / 2) : ℝ) : ℂ) = Complex.exp ((Real.log x / 2 : ℝ) : ℂ) :=
    Complex.ofReal_exp _
  rw [hpow, ← h1, hexp]
  have : Complex.exp ((Real.log x / 2 : ℝ) : ℂ) * Complex.exp (-((Real.log x / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc ψ x = (Complex.exp ((Real.log x / 2 : ℝ) : ℂ) * Complex.exp (-((Real.log x / 2 : ℝ) : ℂ)))
        * ψ x := by rw [this, one_mul]
    _ = _ := by ring

/-! ### Control: the single-prime log-periodic family fails the two-prime hypothesis.
`ψ_P(x) = x^{-1/2} · (2 + sin(2π log x / log p))` satisfies `V_p ψ_P = ψ_P` but is not
`c · x^{-1/2}`; by `centred_vacuum` it therefore cannot be a vacuum at a second prime. -/

noncomputable def psiP (p : ℝ) (x : ℝ) : ℝ :=
  x ^ (-(1 : ℝ) / 2) * (2 + Real.sin (2 * Real.pi * Real.log x / Real.log p))

theorem psiP_eigen (p : ℝ) (hp : 1 < p) (x : ℝ) (hx : 0 < x) :
    Real.sqrt p * psiP p (p * x) = psiP p x := by
  have hp0 : 0 < p := by linarith
  have hlp : Real.log p ≠ 0 := (Real.log_pos hp).ne'
  unfold psiP
  rw [Real.mul_rpow hp0.le hx.le, Real.log_mul hp0.ne' hx.ne']
  have hper : Real.sin (2 * Real.pi * (Real.log p + Real.log x) / Real.log p)
      = Real.sin (2 * Real.pi * Real.log x / Real.log p) := by
    have : 2 * Real.pi * (Real.log p + Real.log x) / Real.log p
        = 2 * Real.pi * Real.log x / Real.log p + 2 * Real.pi := by field_simp; ring
    rw [this, Real.sin_add_two_pi]
  have hs : Real.sqrt p * p ^ (-(1 : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp0]; norm_num
  rw [hper]
  calc Real.sqrt p * (p ^ (-(1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2) *
        (2 + Real.sin (2 * Real.pi * Real.log x / Real.log p)))
      = (Real.sqrt p * p ^ (-(1 : ℝ) / 2)) * (x ^ (-(1 : ℝ) / 2) *
        (2 + Real.sin (2 * Real.pi * Real.log x / Real.log p))) := by ring
    _ = _ := by rw [hs, one_mul]

theorem psiP_not_vacuum (p : ℝ) (hp : 1 < p) : ¬ ∃ c : ℝ, ∀ x, 0 < x → psiP p x = c * x ^ (-(1 : ℝ) / 2) := by
  rintro ⟨c, hc⟩
  have hlp : 0 < Real.log p := Real.log_pos hp
  have h1 := hc 1 one_pos
  have h2 := hc (Real.exp (Real.log p / 4)) (Real.exp_pos _)
  unfold psiP at h1 h2
  simp at h1
  have hl : Real.log (Real.exp (Real.log p / 4)) = Real.log p / 4 := Real.log_exp _
  rw [hl] at h2
  have hs : 2 * Real.pi * (Real.log p / 4) / Real.log p = Real.pi / 2 := by field_simp; norm_num
  rw [hs, Real.sin_pi_div_two] at h2
  have hpos : 0 < (Real.exp (Real.log p / 4)) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have : (2 + 1) * (Real.exp (Real.log p / 4)) ^ (-(1 : ℝ) / 2) = 2 * (Real.exp (Real.log p / 4)) ^ (-(1 : ℝ) / 2) := by
    rw [mul_comm, h2, h1]
  nlinarith


/-- **Centred ⟺ trivial character.**  For a `GlobalCompat` family the multiplier is `1` at every
prime iff `τ = 0` (`ArchTrivial`): the vacuum is the self-dual half-density exactly when the
archimedean character is trivial. -/
theorem centred_iff_archTrivial {α : ℕ → ℂ} {τ : ℝ} (h : GppSewingFormSpec.GlobalCompat α τ) :
    (∀ p : ℕ, p.Prime → α p = 1) ↔ GppSewingFormSpec.ArchTrivial τ := by
  constructor
  · intro h1
    have h0 : GppSewingFormSpec.GlobalCompat α 0 := fun p hp => by simp [h1 p hp]
    exact globalCompat_tau_unique h h0
  · intro h3 p hp
    exact GppSewingFormSpec.levels_two_three h h3 hp

#print axioms centred_iff_archTrivial
#print axioms vacuum_globalCompat
#print axioms vacuum_of_globalCompat
#print axioms globalCompat_tau_unique
#print axioms centred_vacuum
#print axioms psiP_not_vacuum

/-! ### Signs: a parity twist has no vacuum on two incommensurable lags -/

/-- **Signs on two incommensurable lags are trivial.**  If a continuous nonzero `ψ` on `(0,∞)`
satisfies `√p ψ(p x) = s_p ψ(x)` at **both** primes `2` and `3`, with `s_p² = 1`, then
`s₂ = s₃ = 1` and `ψ(x) = C · x^{-1/2}`.  Scope: a sign at a *single* prime is allowed
(`x^{-1/2 + iπ/log 2}` has `√2 ψ(2x) = −ψ(x)`); the exclusion needs both lags, via density of
the subgroup generated by `log 2, log 3` plus continuity. -/
theorem vacuum_sign_trivial (ψ : ℝ → ℂ) (hψ : ContinuousOn ψ (Ioi 0))
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hne : ψ x₀ ≠ 0) (s₂ s₃ : ℂ)
    (h₂ : s₂ * s₂ = 1) (h₃ : s₃ * s₃ = 1)
    (hV2 : ∀ x, 0 < x → (Real.sqrt (2:ℕ) : ℂ) * ψ ((2:ℕ) * x) = s₂ * ψ x)
    (hV3 : ∀ x, 0 < x → (Real.sqrt (3:ℕ) : ℂ) * ψ ((3:ℕ) * x) = s₃ * ψ x) :
    s₂ = 1 ∧ s₃ = 1 ∧ ∃ C : ℂ, ∀ x, 0 < x → ψ x = C * (x : ℂ) ^ (-1 / 2 : ℂ) := by
  have hcont : Continuous (halfDensityC ψ) := by
    unfold halfDensityC
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_id.div_const 2))).mul (hψ.comp_continuous Real.continuous_exp
        (fun u => Real.exp_pos u))
  have hu₀ : halfDensityC ψ (Real.log x₀) ≠ 0 := by
    unfold halfDensityC
    rw [Real.exp_log hx₀]
    exact mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') hne
  have hirr : Irrational (Real.log (2:ℕ) / Real.log (3:ℕ)) :=
    irrational_log_ratio Nat.prime_two Nat.prime_three (by norm_num)
  obtain ⟨l, hg, e2, e3⟩ := two_lag_exponential (halfDensityC ψ) hcont hu₀ s₂ s₃
    (fun u => halfDensityC_lag ψ _ (by norm_num) s₂ hV2 u)
    (fun u => halfDensityC_lag ψ _ (by norm_num) s₃ hV3 u) hirr
  have k2 : Complex.exp ((2 * l) * (Real.log (2:ℕ) : ℝ)) = 1 := by
    rw [show (2 * l) * (Real.log (2:ℕ) : ℝ) = l * (Real.log (2:ℕ) : ℝ) + l * (Real.log (2:ℕ) : ℝ) by ring,
      Complex.exp_add, ← e2, h₂]
  have k3 : Complex.exp ((2 * l) * (Real.log (3:ℕ) : ℝ)) = 1 := by
    rw [show (2 * l) * (Real.log (3:ℕ) : ℝ) = l * (Real.log (3:ℕ) : ℝ) + l * (Real.log (3:ℕ) : ℝ) by ring,
      Complex.exp_add, ← e3, h₃]
  have hl : 2 * l = 0 := exp_pair_eq_one hirr k2 k3
  have hl0 : l = 0 := by
    rcases mul_eq_zero.mp hl with h | h
    · norm_num at h
    · exact h
  subst hl0
  simp at e2 e3
  refine ⟨e2, e3, halfDensityC ψ 0, fun x hx => ?_⟩
  have h1 : ((Real.exp (Real.log x / 2) : ℝ) : ℂ) * ψ x = halfDensityC ψ 0 := by
    have := hg (Real.log x) 0
    simpa only [halfDensityC, Real.exp_log hx, zero_add, zero_mul, Complex.exp_zero, one_mul]
      using this
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpow : (x : ℂ) ^ (-1 / 2 : ℂ) = Complex.exp (-((Real.log x / 2 : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hx', ← Complex.ofReal_log hx.le]
    congr 1; push_cast; ring
  have hexp : ((Real.exp (Real.log x / 2) : ℝ) : ℂ) = Complex.exp ((Real.log x / 2 : ℝ) : ℂ) :=
    Complex.ofReal_exp _
  rw [hpow, ← h1, hexp]
  have : Complex.exp ((Real.log x / 2 : ℝ) : ℂ) * Complex.exp (-((Real.log x / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc ψ x = (Complex.exp ((Real.log x / 2 : ℝ) : ℂ) * Complex.exp (-((Real.log x / 2 : ℝ) : ℂ)))
        * ψ x := by rw [this, one_mul]
    _ = _ := by ring

/-- A sign at a single prime is allowed: `ψ(x) = x^{-1/2 + iπ/log 2}` has `√2 ψ(2x) = −ψ(x)`. -/
theorem single_prime_sign_allowed :
    ∃ ψ : ℝ → ℂ, ContinuousOn ψ (Ioi 0) ∧ ψ 1 ≠ 0 ∧
      ∀ x, 0 < x → (Real.sqrt (2:ℕ) : ℂ) * ψ ((2:ℕ) * x) = -ψ x := by
  obtain ⟨hc, hne, hV⟩ := vacuum_of_globalCompat
    (α := fun p => Complex.exp (Complex.I * (((Real.pi / Real.log 2 : ℝ) * Real.log p : ℝ) : ℂ)))
    (τ := Real.pi / Real.log 2) (fun p hp => rfl)
  refine ⟨vacuumτ (Real.pi / Real.log 2), hc, hne, fun x hx => ?_⟩
  have := hV 2 Nat.prime_two x hx
  rw [this]
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have : Complex.exp (Complex.I * (((Real.pi / Real.log 2 : ℝ) * Real.log ((2:ℕ) : ℝ) : ℝ) : ℂ))
      = -1 := by
    have e : (((Real.pi / Real.log 2 : ℝ) * Real.log ((2:ℕ) : ℝ) : ℝ) : ℂ) = (Real.pi : ℂ) := by
      push_cast
      have hlC : (Real.log 2 : ℂ) ≠ 0 := by exact_mod_cast hl
      field_simp
    rw [e, mul_comm, Complex.exp_pi_mul_I]
  rw [this]; ring

/-- Corollary: signs `s₂ = −1` at 2 and any sign at 3 admit no continuous vacuum (both lags needed). -/
theorem no_vacuum_sign_two (ψ : ℝ → ℂ) (hψ : ContinuousOn ψ (Ioi 0))
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hne : ψ x₀ ≠ 0) (s₃ : ℂ) (h₃ : s₃ * s₃ = 1)
    (hV2 : ∀ x, 0 < x → (Real.sqrt (2:ℕ) : ℂ) * ψ ((2:ℕ) * x) = -ψ x)
    (hV3 : ∀ x, 0 < x → (Real.sqrt (3:ℕ) : ℂ) * ψ ((3:ℕ) * x) = s₃ * ψ x) : False := by
  have := (vacuum_sign_trivial ψ hψ hx₀ hne (-1) s₃ (by norm_num) h₃
    (fun x hx => by simpa using hV2 x hx) hV3).1
  norm_num at this

#print axioms vacuum_sign_trivial
#print axioms no_vacuum_sign_two
#print axioms single_prime_sign_allowed

end GppVacuumGlobalCompat
