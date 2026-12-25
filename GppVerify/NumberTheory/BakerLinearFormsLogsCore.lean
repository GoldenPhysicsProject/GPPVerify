import Mathlib.Tactic

/-!
# Baker's theorem on linear forms in logarithms: statement + applications

Baker's theorem gives an effective lower bound for a nonzero linear form
in logarithms of algebraic numbers.  This module separates the three layers
exactly.

**Proved here (qualitative core).**  Logarithms of distinct primes are
linearly independent over `ℤ` in pairs
(`int_log_prime_independent`): `m log p + n log q = 0` with `p ≠ q` prime
forces `m = n = 0`.  Hence `log p / log q` is irrational
(`irrational_log_div_log_prime`).  This is the `Λ ≠ 0` input every
application of Baker needs, for prime logarithms, proved elementarily from
unique factorisation.

**Named open statement.**  `BakerBound C` is Baker's bound as a schema:
for algebraic `αᵢ > 1` (here only `αᵢ > 1` is recorded; algebraicity and
the dependence of the constant on the heights of the `αᵢ` are absorbed
into `C`, which is allowed to depend on the full tuple `α`) and integer
coefficients `β` of height `H = ∑ |βᵢ|`, a nonzero linear form satisfies
`|∑ βᵢ log αᵢ| ≥ exp (-C n α H)`.  The theorem itself (Baker 1966,
effective via auxiliary functions / zero estimates) is not in Mathlib and
is outside the stated scope.

**Applications proved from the bound.**  Assuming `BakerBound C`:
* prime-log separation: `|m log p + n log q| ≥ exp (-C 2 ![p,q] (|m|+|n|))`
  for `(m, n) ≠ (0, 0)` (`prime_log_separation_of_baker`);
* Diophantine approximation: `log p / log q` is not approximable by
  rationals `a/b` better than `exp (-C 2 ![p,q] (b + |a|)) / (b log q)`
  (`log_ratio_approx_bound_of_baker`).
-/

namespace GppGoogle80.Baker

open scoped BigOperators

/-! ## Qualitative core: independence of prime logarithms -/

theorem nat_pow_eq_pow_prime {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (h : p ^ a = q ^ b) : a = 0 ∧ b = 0 := by
  constructor
  · by_contra ha
    have hdvd : p ∣ q ^ b := by
      rw [← h]
      exact dvd_pow_self p ha
    rcases (Nat.Prime.dvd_of_dvd_pow hp hdvd) with hdvdq
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdvdq
    exact hpq this
  · by_contra hb
    have hdvd : q ∣ p ^ a := by
      rw [h]
      exact dvd_pow_self q hb
    have hdvdq : q ∣ p := Nat.Prime.dvd_of_dvd_pow hq hdvd
    have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvdq
    exact hpq this.symm

/-- **Linear independence of `log p, log q` over `ℤ`** for distinct primes. -/
theorem int_log_prime_independent {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {m n : ℤ}
    (h : m * Real.log p + n * Real.log q = 0) : m = 0 ∧ n = 0 := by
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq.one_lt)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  -- Exponentiating a natural-coefficient equality of log multiples.
  have hexp : ∀ a b : ℕ, (a : ℝ) * Real.log p = (b : ℝ) * Real.log q →
      p ^ a = q ^ b := by
    intro a b hab
    have h1 : Real.exp ((a : ℝ) * Real.log p) = (p : ℝ) ^ a := by
      rw [Real.exp_nat_mul, Real.exp_log hp0]
    have h2 : Real.exp ((b : ℝ) * Real.log q) = (q : ℝ) ^ b := by
      rw [Real.exp_nat_mul, Real.exp_log hq0]
    have h3 : (p : ℝ) ^ a = (q : ℝ) ^ b := by rw [← h1, ← h2, hab]
    exact_mod_cast h3
  rcases le_or_gt 0 m with hm | hm <;> rcases le_or_gt 0 n with hn | hn
  · -- Both nonnegative: both terms nonnegative, sum zero.
    have h1 : (0:ℝ) ≤ m * Real.log p :=
      mul_nonneg (by exact_mod_cast hm) hlogp.le
    have h2 : (0:ℝ) ≤ n * Real.log q :=
      mul_nonneg (by exact_mod_cast hn) hlogq.le
    have hm0 : (m : ℝ) * Real.log p = 0 := by linarith [h, h1, h2]
    have hn0 : (n : ℝ) * Real.log q = 0 := by linarith [h, h1, h2]
    constructor
    · have : (m : ℝ) = 0 :=
        (mul_eq_zero.mp hm0).resolve_right (ne_of_gt hlogp)
      exact_mod_cast this
    · have : (n : ℝ) = 0 :=
        (mul_eq_zero.mp hn0).resolve_right (ne_of_gt hlogq)
      exact_mod_cast this
  · -- m ≥ 0, n < 0: m log p = |n| log q.
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, m = a := ⟨m.toNat, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = -b := ⟨n.natAbs, by omega⟩
    have hab : (a : ℝ) * Real.log p = (b : ℝ) * Real.log q := by
      push_cast at h ⊢
      linarith [h]
    obtain ⟨ha, hb⟩ := nat_pow_eq_pow_prime hp hq hpq (hexp a b hab)
    simp [ha, hb]
  · -- m < 0, n ≥ 0: |m| log p = n log q.
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, m = -a := ⟨m.natAbs, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = b := ⟨n.toNat, by omega⟩
    have hab : (a : ℝ) * Real.log p = (b : ℝ) * Real.log q := by
      push_cast at h ⊢
      linarith [h]
    obtain ⟨ha, hb⟩ := nat_pow_eq_pow_prime hp hq hpq (hexp a b hab)
    simp [ha, hb]
  · -- Both negative: both terms nonpositive, sum zero.
    have h1 : (m : ℝ) * Real.log p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm.le) hlogp.le
    have h2 : (n : ℝ) * Real.log q ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn.le) hlogq.le
    have hm0 : (m : ℝ) * Real.log p = 0 := by linarith [h, h1, h2]
    have hn0 : (n : ℝ) * Real.log q = 0 := by linarith [h, h1, h2]
    constructor
    · have : (m : ℝ) = 0 :=
        (mul_eq_zero.mp hm0).resolve_right (ne_of_gt hlogp)
      exact_mod_cast this
    · have : (n : ℝ) = 0 :=
        (mul_eq_zero.mp hn0).resolve_right (ne_of_gt hlogq)
      exact_mod_cast this

/-- `log p / log q` is irrational for distinct primes `p, q`. -/
theorem irrational_log_div_log_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : Irrational (Real.log p / Real.log q) := by
  rintro ⟨r, hr⟩
  have hlogq : Real.log (q : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast hq.one_lt))
  have h1 : Real.log p = r * Real.log q := by
    rw [hr]
    field_simp
  -- Clear denominators: den * log p - num * log q = 0.
  have h2 : ((r.den : ℤ) : ℝ) * Real.log p
      + ((-r.num : ℤ) : ℝ) * Real.log q = 0 := by
    have hden : (r.den : ℝ) ≠ 0 := by
      exact_mod_cast r.den_nz
    have hr' : (r : ℝ) = r.num / r.den := by
      rw [Rat.cast_def]
    have h3 : (r.den : ℝ) * Real.log p = r.num * Real.log q := by
      rw [h1, hr']
      field_simp
    push_cast
    linarith [h3]
  obtain ⟨hden0, -⟩ := int_log_prime_independent hp hq hpq h2
  exact r.den_nz (by exact_mod_cast hden0)

/-! ## Baker's bound as a named open statement -/

/-- Height of an integer coefficient vector. -/
noncomputable def height {n : ℕ} (β : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (β i).natAbs

/-- **Baker bound (named open statement, schema form).**  `C` may depend on
the number of terms, the full tuple `α` (absorbing algebraicity and the
heights of the `αᵢ`), and the coefficient height.  A nonzero linear form
in logarithms is at least `exp (-C n α H)` in absolute value. -/
def BakerBound (C : (n : ℕ) → (Fin n → ℝ) → ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℝ) (β : Fin n → ℤ),
    (∀ i, 1 < α i) →
    (∑ i : Fin n, (β i : ℝ) * Real.log (α i)) ≠ 0 →
    Real.exp (-C n α (height β))
      ≤ |∑ i : Fin n, (β i : ℝ) * Real.log (α i)|

/-! ## Applications, proved from the bound -/

/-- **Prime-log separation from Baker.**  The nonvanishing input is the
proved independence theorem above; the bound then gives an explicit
separation depending only on `|m| + |n|` (and the constant for `![p, q]`). -/
theorem prime_log_separation_of_baker
    {C : (n : ℕ) → (Fin n → ℝ) → ℕ → ℝ} (hBaker : BakerBound C)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {m n : ℤ} (hmn : m ≠ 0 ∨ n ≠ 0) :
    Real.exp (-C 2 ![p, q] (m.natAbs + n.natAbs))
      ≤ |(m : ℝ) * Real.log p + (n : ℝ) * Real.log q| := by
  have hne : (m : ℝ) * Real.log p + (n : ℝ) * Real.log q ≠ 0 := by
    intro hcon
    obtain ⟨hm, hn⟩ := int_log_prime_independent hp hq hpq hcon
    rcases hmn with h | h
    · exact h hm
    · exact h hn
  have h := hBaker 2 ![p, q] ![m, n] (by
    intro i
    fin_cases i
    · show (1 : ℝ) < p
      exact_mod_cast hp.one_lt
    · show (1 : ℝ) < q
      exact_mod_cast hq.one_lt) (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hne)
  have hheight : height ![m, n] = m.natAbs + n.natAbs := by
    simp [height, Fin.sum_univ_two]
  rw [hheight] at h
  refine h.trans_eq ?_
  congr 1
  simp [Fin.sum_univ_two]

/-- **Diophantine approximation bound from Baker**: rationals `a/b`
approximate `log p / log q` no better than the stated quantity. -/
theorem log_ratio_approx_bound_of_baker
    {C : (n : ℕ) → (Fin n → ℝ) → ℕ → ℝ} (hBaker : BakerBound C)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a : ℤ) {b : ℕ} (hb : 0 < b) :
    Real.exp (-C 2 ![p, q] (b + a.natAbs)) / (b * Real.log q)
      ≤ |Real.log p / Real.log q - a / b| := by
  have hlogq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq.one_lt)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hsep := prime_log_separation_of_baker hBaker hp hq hpq
    (m := (b : ℤ)) (n := -a) (Or.inl (by exact_mod_cast hb.ne'))
  have hheight : (b : ℤ).natAbs + (-a).natAbs = b + a.natAbs := by simp
  rw [hheight] at hsep
  have hform : ((b : ℤ) : ℝ) * Real.log p + ((-a : ℤ) : ℝ) * Real.log q
      = (b * Real.log q) * (Real.log p / Real.log q - a / b) := by
    push_cast
    field_simp
    ring
  rw [hform, abs_mul] at hsep
  have hpos : (0:ℝ) < b * Real.log q := mul_pos hb' hlogq
  rw [abs_of_pos hpos] at hsep
  exact (div_le_iff₀ hpos).mpr (by linarith [hsep])

end GppGoogle80.Baker
