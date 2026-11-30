/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements from Turbo's determinant note §27, run 10)
-/
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# The Front B completion in exact arithmetic: the sawtooth Gram in Smith coordinates, definiteness, dilation

The sawtooth system `f_k(x) = {kx} − ½` on `(0,1)` has Gram `S_{kl} = gcd(k,l)²/(12 k l)`
(`gram`), entrywise independent of the truncation `N` (`Q N x = Σ_{k,l ≤ N} x_k x_l S_{kl}`).
With the Jordan totient `J₂(n) = Σ_{d | n} μ(d)(n/d)²` this file proves, over `ℚ`:

* `sum_divisors_J2`: `Σ_{d | n} J₂(d) = n²`; `J2_pos`: `J₂(n) > 0` for `n ≥ 1` (multiplicativity and the
  prime-power values `J2_prime_pow`: `J₂(p^k) = p^{2k} − p^{2k−2}`);
* **`Q_eq_smith`**: with the Smith coordinates `y_d = Σ_{k ≤ N, d | k} x_k / k` (`smith`),
  `Q_N(x) = (1/12) Σ_{d ≤ N} J₂(d) y_d²`, the form is diagonal with weights `J₂(d)/12`;
* `Q_nonneg` and `eq_zero_of_Q_eq_zero`: `Q_N` is positive definite; `eq_zero_of_smith_eq_zero`: the
  Smith map is injective (triangularity: `y_k = x_k/k + Σ_{j > k, k | j} x_j/j`), hence a bijection of
  `ℚ^N`, whose inverse is Möbius inversion;
* **`Q_dil`**: the integer dilation `V_m : e_k ↦ e_{mk}` (`dil`) is an isometry,
  `Q_{mN}(V_m x) = Q_N(x)` (`gram_mul`: `S_{mk, ml} = S_{kl}`).

The completion of finite sequences under `Q` is `ℓ²(ℕ, J₂(d)/12)` in Smith coordinates, and the dilations
`V_m` are commuting isometries of it, proper for `m ≥ 2`; the Hilbert-space packaging is the next layer.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

namespace GppSmith

/-- The Jordan totient `J₂(n) = Σ_{d | n} μ(d) (n/d)²`. -/
def J2 (n : ℕ) : ℤ := ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℤ) * (x.2 : ℤ) ^ 2

theorem sum_divisors_J2 (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, J2 d = (n : ℤ) ^ 2 := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (f := J2) (g := fun n : ℕ => (n : ℤ) ^ 2)).2
    (fun m hm => by
      simp [J2]) n hn
  exact h


/-- `J₂` as the Dirichlet convolution `μ * n²`. -/
def J2fn : ArithmeticFunction ℤ := μ * ((pow 2 : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)

theorem J2fn_apply (n : ℕ) : J2fn n = J2 n := by
  simp [J2fn, J2, mul_apply, natCoe_apply, pow_apply]

theorem J2fn_mult : J2fn.IsMultiplicative :=
  isMultiplicative_moebius.mul (isMultiplicative_pow.natCast)

theorem J2_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    J2 (p ^ k) = (p : ℤ) ^ (2 * k) - (p : ℤ) ^ (2 * k - 2) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold J2
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (μ i : ℤ) * (j : ℤ) ^ 2),
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : ∀ i ∈ Finset.range k', (μ (p ^ (i + 1 + 1)) : ℤ) * ((p ^ (k' + 1) / p ^ (i + 1 + 1) : ℕ) : ℤ) ^ 2 = 0 := by
    intro i _
    rw [moebius_apply_prime_pow hp (by omega)]
    simp
  rw [Finset.sum_eq_zero h0]
  have hpos : 0 < p := hp.pos
  have e1 : p ^ (k' + 1) / p ^ 0 = p ^ (k' + 1) := by simp
  have e2 : p ^ (k' + 1) / p ^ (0 + 1) = p ^ k' := by
    rw [zero_add, pow_one, pow_succ' p k', Nat.mul_div_cancel_left _ hpos]
  rw [e1, e2, moebius_apply_prime_pow hp (by omega)]
  simp only [pow_zero, zero_add, moebius_apply_one, if_true, Nat.cast_pow, one_mul]
  simp
  ring_nf
  rw [show 2 + k' * 2 - 2 = k' * 2 from by omega]

theorem J2_prime_pow_pos {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : 0 < J2 (p ^ k) := by
  rw [J2_prime_pow hp hk]
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hlt : (p : ℤ) ^ (2 * k - 2) < (p : ℤ) ^ (2 * k) :=
    pow_lt_pow_right₀ (by omega) (by omega)
  linarith

/-- **`J₂(n) > 0` for `n ≥ 1`.** -/
theorem J2_pos {n : ℕ} (hn : 0 < n) : 0 < J2 n := by
  rw [← J2fn_apply, J2fn_mult.multiplicative_factorization J2fn hn.ne']
  refine Finset.prod_pos fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hk : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (by simpa using hp))
  show 0 < J2fn (p ^ n.factorization p)
  rw [J2fn_apply]
  exact J2_prime_pow_pos hpp hk


/-- The sawtooth Gram `∫₀¹ ({kx} − ½)({lx} − ½) dx = gcd(k,l)²/(12 k l)`. -/
def gram (k l : ℕ) : ℚ := ((Nat.gcd k l : ℕ) : ℚ) ^ 2 / (12 * k * l)

/-- The finite sawtooth quadratic form on coefficients `x_1, …, x_N`. -/
def Q (N : ℕ) (x : ℕ → ℚ) : ℚ := ∑ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N, x k * x l * gram k l

/-- Smith coordinates `y_d = Σ_{k ≤ N, d | k} x_k / k`. -/
def smith (N : ℕ) (x : ℕ → ℚ) (d : ℕ) : ℚ := ∑ k ∈ (Icc 1 N).filter (d ∣ ·), x k / k

theorem gram_eq {N k l : ℕ} (hk : k ∈ Icc 1 N) (hl : l ∈ Icc 1 N) :
    gram k l = (1 / 12) * (1 / ((k : ℚ) * l)) *
      ∑ d ∈ (Icc 1 N).filter (fun d => d ∣ k ∧ d ∣ l), (J2 d : ℚ) := by
  have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
  have hl1 : 1 ≤ l := (mem_Icc.1 hl).1
  have hg : 0 < Nat.gcd k l := Nat.gcd_pos_of_pos_left _ hk1
  have hfil : (Icc 1 N).filter (fun d => d ∣ k ∧ d ∣ l) = (Nat.gcd k l).divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, hg.ne'⟩
    · rintro ⟨h, _⟩
      have hd : d ∣ k := h.1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hk1
      exact ⟨⟨hd1, (Nat.le_of_dvd (by omega) hd).trans (mem_Icc.1 hk).2⟩, h⟩
  rw [hfil]
  have h1 : (∑ d ∈ (Nat.gcd k l).divisors, (J2 d : ℚ)) = ((Nat.gcd k l : ℕ) : ℚ) ^ 2 := by
    have := sum_divisors_J2 _ hg
    exact_mod_cast this
  rw [h1]
  unfold gram
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hl0 : (l : ℚ) ≠ 0 := by positivity
  field_simp

theorem Q_eq_smith (N : ℕ) (x : ℕ → ℚ) :
    Q N x = (1 / 12) * ∑ d ∈ Icc 1 N, (J2 d : ℚ) * (smith N x d) ^ 2 := by
  have step : ∀ k ∈ Icc 1 N, ∀ l ∈ Icc 1 N, x k * x l * gram k l =
      (1 / 12) * ∑ d ∈ Icc 1 N,
        (if d ∣ k ∧ d ∣ l then (J2 d : ℚ) * ((x k / k) * (x l / l)) else 0) := by
    intro k hk l hl
    have e : ∑ d ∈ Icc 1 N, (if d ∣ k ∧ d ∣ l then (J2 d : ℚ) * ((x k / k) * (x l / l)) else 0)
        = ((x k / k) * (x l / l)) * ∑ d ∈ (Icc 1 N).filter (fun d => d ∣ k ∧ d ∣ l), (J2 d : ℚ) := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [e, gram_eq hk hl]
    have hk1 : (k : ℚ) ≠ 0 := by have := (mem_Icc.1 hk).1; positivity
    have hl1 : (l : ℚ) ≠ 0 := by have := (mem_Icc.1 hl).1; positivity
    field_simp
  have key : ∀ d : ℕ, ∑ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N,
      (if d ∣ k ∧ d ∣ l then (J2 d : ℚ) * ((x k / k) * (x l / l)) else 0)
      = (J2 d : ℚ) * (smith N x d) ^ 2 := by
    intro d
    unfold smith
    rw [sq, Finset.sum_filter, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hk : d ∣ k <;> by_cases hl : d ∣ l <;> simp [hk, hl]
  unfold Q
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => step k hk l hl]
  simp_rw [← Finset.mul_sum]
  congr 1
  calc _ = ∑ k ∈ Icc 1 N, ∑ d ∈ Icc 1 N, ∑ l ∈ Icc 1 N,
          (if d ∣ k ∧ d ∣ l then (J2 d : ℚ) * ((x k / k) * (x l / l)) else 0) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N,
          (if d ∣ k ∧ d ∣ l then (J2 d : ℚ) * ((x k / k) * (x l / l)) else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => key d

theorem Q_nonneg (N : ℕ) (x : ℕ → ℚ) : 0 ≤ Q N x := by
  rw [Q_eq_smith]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun d hd => ?_)
  have h : (0 : ℚ) < J2 d := by exact_mod_cast J2_pos (mem_Icc.1 hd).1
  exact mul_nonneg h.le (sq_nonneg _)

/-- **Triangularity of the Smith map.** If every Smith coordinate `y_d` (`d ≤ N`) vanishes, so does `x`. -/
theorem eq_zero_of_smith_eq_zero (N : ℕ) (x : ℕ → ℚ) (h : ∀ d ∈ Icc 1 N, smith N x d = 0) :
    ∀ k ∈ Icc 1 N, x k = 0 := by
  have key : ∀ m : ℕ, ∀ k ∈ Icc 1 N, N - k = m → x k = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk hm
      have hk' := mem_Icc.1 hk
      have hs := h k hk
      unfold smith at hs
      have hmem : k ∈ (Icc 1 N).filter (k ∣ ·) := mem_filter.2 ⟨hk, dvd_refl k⟩
      rw [← Finset.add_sum_erase _ _ hmem] at hs
      have hrest : ∑ j ∈ ((Icc 1 N).filter (k ∣ ·)).erase k, x j / j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        obtain ⟨hjk, hj'⟩ := Finset.mem_erase.1 hj
        obtain ⟨hjI, hdvd⟩ := mem_filter.1 hj'
        have hj1 := mem_Icc.1 hjI
        have hlt : k < j := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) (Ne.symm hjk)
        have := ih (N - j) (by omega) j hjI rfl
        simp [this]
      rw [hrest, add_zero] at hs
      have hk0 : 0 < k := by omega
      have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk0.ne'
      rcases div_eq_zero_iff.1 hs with h0 | h0
      · exact h0
      · exact absurd h0 hkq
  intro k hk
  exact key _ k hk rfl

/-- **`Q_N` is positive definite.** -/
theorem eq_zero_of_Q_eq_zero (N : ℕ) (x : ℕ → ℚ) (h : Q N x = 0) : ∀ k ∈ Icc 1 N, x k = 0 := by
  rw [Q_eq_smith] at h
  have h0 : ∑ d ∈ Icc 1 N, (J2 d : ℚ) * (smith N x d) ^ 2 = 0 := by linarith
  have hnn : ∀ d ∈ Icc 1 N, 0 ≤ (J2 d : ℚ) * (smith N x d) ^ 2 := fun d hd => by
    have h : (0 : ℚ) < J2 d := by exact_mod_cast J2_pos (mem_Icc.1 hd).1
    exact mul_nonneg h.le (sq_nonneg _)
  refine eq_zero_of_smith_eq_zero N x fun d hd => ?_
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 d hd
  have hpos : (0 : ℚ) < J2 d := by exact_mod_cast J2_pos (mem_Icc.1 hd).1
  have : (smith N x d) ^ 2 = 0 := by
    rcases mul_eq_zero.1 hz with h1 | h1
    · exact absurd h1 hpos.ne'
    · exact h1
  exact pow_eq_zero_iff (by norm_num) |>.1 this

/-- The integer dilation `V_m`: `e_k ↦ e_{mk}` on coefficient sequences. -/
def dil (m : ℕ) (x : ℕ → ℚ) (k : ℕ) : ℚ := if m ∣ k then x (k / m) else 0

theorem gram_mul {m : ℕ} (hm : 0 < m) (a b : ℕ) : gram (m * a) (m * b) = gram a b := by
  unfold gram
  rw [Nat.gcd_mul_left]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hm' : (m : ℚ) ≠ 0 := by positivity
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp

theorem sum_dil {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : 0 < m) (N : ℕ) (F : ℕ → α) :
    ∑ k' ∈ Icc 1 (m * N), (if m ∣ k' then F (k' / m) else 0) = ∑ k ∈ Icc 1 N, F k := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun k' => k' / m) (fun k => m * k) ?_ ?_ ?_ ?_ ?_
  · intro k' hk'
    obtain ⟨hI, hd⟩ := mem_filter.1 hk'
    obtain ⟨c, rfl⟩ := hd
    have := mem_Icc.1 hI
    rw [Nat.mul_div_cancel_left _ hm]
    refine mem_Icc.2 ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos c with h | h
      · subst h; omega
      · exact h
    · exact Nat.le_of_mul_le_mul_left this.2 hm
  · intro k hk
    have := mem_Icc.1 hk
    exact mem_filter.2 ⟨mem_Icc.2 ⟨by nlinarith, Nat.mul_le_mul_left m this.2⟩, dvd_mul_right m k⟩
  · intro k' hk'
    obtain ⟨_, hd⟩ := mem_filter.1 hk'
    exact Nat.mul_div_cancel' hd
  · intro k hk
    exact Nat.mul_div_cancel_left _ hm
  · intro k' hk'
    rfl

/-- **The integer dilation is an isometry** for the sawtooth form: `Q_{mN}(V_m x) = Q_N(x)`. -/
theorem Q_dil {m : ℕ} (hm : 0 < m) (N : ℕ) (x : ℕ → ℚ) : Q (m * N) (dil m x) = Q N x := by
  set G : ℕ → ℕ → ℚ := fun k l => x k * x l * gram k l with hG
  have term : ∀ k' l' : ℕ, dil m x k' * dil m x l' * gram k' l' =
      if m ∣ k' then (if m ∣ l' then G (k' / m) (l' / m) else 0) else 0 := by
    intro k' l'
    by_cases h1 : m ∣ k'
    · by_cases h2 : m ∣ l'
      · obtain ⟨a, rfl⟩ := h1
        obtain ⟨b, rfl⟩ := h2
        simp only [dil, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hm, hG, gram_mul hm]
      · simp [dil, h1, h2]
    · simp [dil, h1]
  unfold Q
  simp_rw [term]
  have inner : ∀ k' : ℕ, (∑ l' ∈ Icc 1 (m * N), (if m ∣ k' then (if m ∣ l' then G (k' / m) (l' / m) else 0) else 0)) =
      if m ∣ k' then ∑ l ∈ Icc 1 N, G (k' / m) l else 0 := by
    intro k'
    by_cases h : m ∣ k'
    · simp only [h, if_true]
      exact sum_dil hm N (fun l => G (k' / m) l)
    · simp [h]
  simp_rw [inner]
  exact sum_dil hm N (fun k => ∑ l ∈ Icc 1 N, G k l)

end GppSmith

#print axioms GppSmith.sum_divisors_J2
#print axioms GppSmith.J2_pos
#print axioms GppSmith.Q_eq_smith
#print axioms GppSmith.eq_zero_of_Q_eq_zero
#print axioms GppSmith.Q_dil
