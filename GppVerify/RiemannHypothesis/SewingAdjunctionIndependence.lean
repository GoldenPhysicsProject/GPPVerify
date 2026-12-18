import GppVerify.RiemannHypothesis.SewingFormSpec

/-!
# Independence receipts for the three adjoined items of the sewing form

The sewing form `Qspec` on windows is specified in `SewingFormSpec`. Identifying its prime part
with the Euler-factor coefficients of `ζ` takes three adjoined items on top of the shadow package:

1. **Level 1** `LocalUnitary`: a unitary local character `α_p` at each prime.
2. **Level 2** `GlobalCompat`: one `τ` with `α_p = p^{iτ}` at every prime.
3. **Level 3** `ArchTrivial`: `τ = 0`.

This module records, as exact statements about those definitions, why none of the three can be
read off from the next one down.

* **Item 1** (`unitary_not_both_zero`, `localUnitary_prime_coeffs_not_both_zero`): at any prime,
  a unitary `α` cannot make both coefficients `(log p)p^{-k/2} Re(α^k)` vanish at `k = 1, 2`.
  Coefficient data vanishing at two powers of one prime is therefore incompatible with level 1.
* **Item 2** (`flipChar`, `flip_localUnitary`, `flip_not_globalCompat`,
  `localUnitary_not_globalCompat`): the character `α_2 = −1`, `α_p = 1` for odd `p` has level 1
  and has no `τ` at level 2. The three distinct primes `2, 3, 5` and the `ℚ`-linear independence
  of `log 3` and `log 5` carry the proof.
* **Item 3** (`mTau`, `mTau_globalCompat`, `mTau_not_archTrivial`, `mTau_coeff_ne_zeta`,
  `globalCompat_coeff_neg`): the model `α_p = p^{iτ}`, `τ = 1`, has levels 1 and 2 and has
  `τ ≠ 0`; its first local coefficient at `2` differs from the `ζ` coefficient. The coefficient
  `cos(k τ log p)` is even in `τ`, so `τ` and `−τ` give the same coefficients.

Each statement is about the three level definitions of `SewingFormSpec`. The countermodels'
shadow-package side (Plancherel weights, vacuum, `L`-function continuation) lives in Turbo's note
`s-delta-adjunction-independence-2026-12-17`; the receipts here are the arithmetic cores.
-/

namespace GppSewingAdjunctionIndependence

open GppSewingFormSpec

/-! ### Item 1: the unitarity no-go -/

/-- A complex number of modulus `1` cannot have both `Re a = 0` and `Re (a²) = 0`. -/
theorem unitary_not_both_zero {a : ℂ} (h : ‖a‖ = 1) : ¬ (a.re = 0 ∧ (a ^ 2).re = 0) := by
  rintro ⟨h1, h2⟩
  have h3 : a.re * a.re + a.im * a.im = 1 := by
    have := Complex.sq_norm a
    rw [h, Complex.normSq_apply] at this
    linarith
  have h4 : a.re * a.re - a.im * a.im = 0 := by
    rw [pow_two, Complex.mul_re] at h2
    exact h2
  rw [h1] at h3 h4
  nlinarith

/-- **Item 1 no-go.** With level 1 at a prime `p`, the coefficients `k = 1` and `k = 2` of
`localCoeff` do not vanish together. -/
theorem localUnitary_prime_coeffs_not_both_zero {α : ℕ → ℂ} (hU : LocalUnitary α) {p : ℕ}
    (hp : p.Prime) : ¬ (localCoeff (α p) p 1 = 0 ∧ localCoeff (α p) p 2 = 0) := by
  rintro ⟨h1, h2⟩
  unfold localCoeff at h1 h2
  have e1 := (mul_eq_zero.mp h1).resolve_left (coeff_prefactor_pos hp 1).ne'
  have e2 := (mul_eq_zero.mp h2).resolve_left (coeff_prefactor_pos hp 2).ne'
  rw [pow_one] at e1
  exact unitary_not_both_zero (hU p hp) ⟨e1, e2⟩

/-! ### Item 2: the flip character -/

/-- The flip character: `α_2 = −1`, `α_p = 1` at every other prime. -/
noncomputable def flipChar : ℕ → ℂ := fun p => if p = 2 then -1 else 1

/-- The flip character has level 1. -/
theorem flip_localUnitary : LocalUnitary flipChar := by
  intro p _
  unfold flipChar
  split_ifs <;> simp

/-- `cos x = 1` gives `x = 2π n`, in the form used for `exp(i · x) = 1`. -/
theorem exists_int_of_exp_eq_one {x : ℝ}
    (h : Complex.exp (Complex.I * (x : ℂ)) = 1) : ∃ n : ℤ, x = (n : ℝ) * (2 * Real.pi) := by
  have h1 := congrArg Complex.re h
  rw [mul_comm, Complex.exp_ofReal_mul_I_re] at h1
  simp only [Complex.one_re] at h1
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff x).mp h1
  exact ⟨n, hn.symm⟩

/-- Distinct logarithms of `3` and `5` are not commensurable: `a log 5 = b log 3` with
`a, b` natural numbers forces `a = b = 0`. -/
theorem nat_log_three_five {a b : ℕ} (h : (a : ℝ) * Real.log 5 = (b : ℝ) * Real.log 3) :
    a = 0 ∧ b = 0 := by
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have h5 : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num)
  have hlog : Real.log ((5 : ℝ) ^ a) = Real.log ((3 : ℝ) ^ b) := by
    rw [Real.log_pow, Real.log_pow]
    exact h
  have heq : ((5 : ℝ) ^ a) = (3 : ℝ) ^ b :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlog
  have hnat : 5 ^ a = 3 ^ b := by exact_mod_cast heq
  by_cases hb : b = 0
  · subst hb
    have ha : a = 0 := by
      by_contra ha
      have : (5 : ℕ) ^ a ≥ 5 := by
        calc (5 : ℕ) ^ a ≥ 5 ^ 1 := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero ha)
          _ = 5 := by norm_num
      omega
    exact ⟨ha, rfl⟩
  · exfalso
    have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 hb
    rw [← hnat] at h3b
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3b
    omega

/-- Level 2 with `α_3 = α_5 = 1` forces `τ = 0`. -/
theorem globalCompat_trivial_of_three_five {α : ℕ → ℂ} {τ : ℝ} (h : GlobalCompat α τ)
    (h3 : α 3 = 1) (h5 : α 5 = 1) : τ = 0 := by
  have e3 : Complex.exp (Complex.I * ((τ * Real.log (3 : ℕ) : ℝ) : ℂ)) = 1 := by
    rw [← h 3 Nat.prime_three]; exact h3
  have e5 : Complex.exp (Complex.I * ((τ * Real.log (5 : ℕ) : ℝ) : ℂ)) = 1 := by
    rw [← h 5 Nat.prime_five]; exact h5
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq_one e3
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq_one e5
  have l3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have l5 : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num)
  simp only [Nat.cast_ofNat] at hn hm
  by_contra hτ
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hn
    exact hτ ((mul_eq_zero.mp hn).resolve_right l3.ne')
  have hcross : (m : ℝ) * Real.log 3 = (n : ℝ) * Real.log 5 := by
    have : τ * ((m : ℝ) * Real.log 3 - (n : ℝ) * Real.log 5) = 0 := by
      have h1 : (m : ℝ) * (τ * Real.log 3) = (n : ℝ) * (τ * Real.log 5) := by
        rw [hn, hm]; ring
      linarith
    have := (mul_eq_zero.mp this).resolve_left hτ
    linarith
  have habs : ((m.natAbs : ℕ) : ℝ) * Real.log 3 = ((n.natAbs : ℕ) : ℝ) * Real.log 5 := by
    have := congrArg abs hcross
    rw [abs_mul, abs_mul, abs_of_pos l3, abs_of_pos l5] at this
    simpa [Nat.cast_natAbs, Int.cast_abs] using this
  have := nat_log_three_five habs.symm
  have hn' : n = 0 := Int.natAbs_eq_zero.mp this.1
  exact hn0 (by simp [hn'])

/-- **Item 2 receipt.** The flip character has level 1 and admits no `τ` at level 2. -/
theorem flip_not_globalCompat : ¬ ∃ τ : ℝ, GlobalCompat flipChar τ := by
  rintro ⟨τ, h⟩
  have h3 : flipChar 3 = 1 := by simp [flipChar]
  have h5 : flipChar 5 = 1 := by simp [flipChar]
  have hτ := globalCompat_trivial_of_three_five h h3 h5
  have h2 := h 2 Nat.prime_two
  rw [hτ] at h2
  simp only [flipChar, ↓reduceIte, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h2
  have := congrArg Complex.re h2
  norm_num at this

/-- Level 1 does not imply level 2. -/
theorem localUnitary_not_globalCompat :
    ∃ α : ℕ → ℂ, LocalUnitary α ∧ ¬ ∃ τ : ℝ, GlobalCompat α τ :=
  ⟨flipChar, flip_localUnitary, flip_not_globalCompat⟩

/-! ### Item 3: the displaced model -/

/-- The displaced model `α_p = p^{iτ}` with `τ = 1`. -/
noncomputable def mTau : ℕ → ℂ := fun p => Complex.exp (Complex.I * ((1 * Real.log p : ℝ) : ℂ))

/-- The displaced model has level 2 (hence level 1). -/
theorem mTau_globalCompat : GlobalCompat mTau 1 := fun _ _ => rfl

/-- The displaced model has `τ ≠ 0`. -/
theorem mTau_not_archTrivial : ¬ ArchTrivial (1 : ℝ) := by
  unfold ArchTrivial
  norm_num

/-- Levels 1 and 2 do not imply level 3. -/
theorem globalCompat_not_archTrivial :
    ∃ (α : ℕ → ℂ) (τ : ℝ), LocalUnitary α ∧ GlobalCompat α τ ∧ ¬ ArchTrivial τ :=
  ⟨mTau, 1, globalCompat_localUnitary mTau_globalCompat, mTau_globalCompat, mTau_not_archTrivial⟩

/-- The first local coefficient of the displaced model at `2` differs from the `ζ` coefficient. -/
theorem mTau_coeff_ne_zeta : localCoeff (mTau 2) 2 1 ≠ thetaCoeff 0 2 1 := by
  have hc := globalCompat_coeff mTau_globalCompat Nat.prime_two 1
  unfold localCoeff thetaCoeff
  rw [hc]
  have hpos := coeff_prefactor_pos Nat.prime_two 1
  intro h
  have h' := mul_left_cancel₀ hpos.ne' h
  simp only [Nat.cast_one, one_mul, mul_zero, zero_mul, Real.cosh_zero] at h'
  have hl : Real.log ((2 : ℕ) : ℝ) < 1 := by
    have : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    simpa using this
  have hl0 : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have hcos : Real.cos (Real.log ((2 : ℕ) : ℝ)) < Real.cos 0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three]) hl0
  rw [Real.cos_zero] at hcos
  linarith

/-- **Sign blindness.** The coefficients `Re(α_p^k) = cos(k τ log p)` are even in `τ`: the
models at `τ` and `−τ` have identical local coefficients. -/
theorem globalCompat_coeff_neg {α β : ℕ → ℂ} {τ : ℝ} (hα : GlobalCompat α τ)
    (hβ : GlobalCompat β (-τ)) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    localCoeff (α p) p k = localCoeff (β p) p k := by
  unfold localCoeff
  rw [globalCompat_coeff hα hp k, globalCompat_coeff hβ hp k]
  congr 1
  rw [← Real.cos_neg]
  congr 1
  ring

end GppSewingAdjunctionIndependence

#print axioms GppSewingAdjunctionIndependence.localUnitary_prime_coeffs_not_both_zero
#print axioms GppSewingAdjunctionIndependence.flip_not_globalCompat
#print axioms GppSewingAdjunctionIndependence.globalCompat_not_archTrivial
#print axioms GppSewingAdjunctionIndependence.mTau_coeff_ne_zeta
#print axioms GppSewingAdjunctionIndependence.globalCompat_coeff_neg
