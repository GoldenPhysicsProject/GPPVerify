/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements from Turbo's determinant note §27, run 10, gated by Touchstone)
-/
import GppVerify.RiemannHypothesis.FrontBSmith

/-!
# The integer dilations on the Front B completion, in Smith coordinates

With `FrontBSmith` (`gram`, `Q`, `smith`, `Q_eq_smith`, `Q_dil`, `dil`) this file proves, over `ℚ`, the Smith-basis
form of the integer dilation `V_m : e_k ↦ e_{mk}`:

* **`smith_dil`**: `y_c(V_m x) = (1/m) y_{c / gcd(c,m)}(x)`, i.e. `V_m` acts on Smith coordinates by
  `smithDil m y c = (1/m) · y (c / gcd c m)`; equivalently `V_m u_d = (1/m) Σ_{c : c/gcd(c,m) = d} u_c` on the
  orthogonal Smith basis. The divisibility step is `c ∣ m k ↔ c / gcd(c,m) ∣ k`.
* **monoid law**: `smithDil_one` (`V_1 = id`) and `smithDil_mul` (`V_m V_n = V_{mn}`, from the gcd identity
  `div_gcd_comp`); the integer dilations are a representation of `(ℕ, ×)`.
* **`smith_invSmith`**: the explicit Möbius inverse `invSmith` (`x_k = k Σ_{d ≤ N, k | d} μ(d/k) y_d`) satisfies
  `smith N (invSmith N y) = y` on `[1, N]`; the Smith map is onto (`sum_moebius_between` is the Möbius sum).
* **`smithDil_norm`**: for `y` supported on `[1, N]`, `Σ_{c ≤ mN} J₂(c) ((V_m y)_c)² = Σ_{d ≤ N} J₂(d) y_d²`: `V_m` is
  an isometry for the weights `J₂(d)/12`.
* **`fibre_J2`**: `Σ_{c ≤ md, c/gcd(c,m) = d} J₂(c) = m² J₂(d)`, the fibre norm identity, obtained from the
  isometry and the surjectivity of the Smith map.
* **`smithDil_apply_one_eq_apply_self`**: for `m ≥ 1`, every `V_m y` takes equal values at `c = 1` and `c = m`, so the
  coordinate vector `e_1` is outside the range of `V_m` for `m ≥ 2` (`smithDil_ne_unit`): the dilation is a proper
  isometry.

The directed-system packaging (transition maps `V_{n/m}`, the embedding `H ↪ H_∞`, the restriction) is the next layer.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

open Finset
namespace GppSmith

/-- The dilation in Smith coordinates: `(V_m y)_c = (1/m) y_{c / gcd(c, m)}`. -/
def smithDil (m : ℕ) (y : ℕ → ℚ) (c : ℕ) : ℚ := (1 / (m : ℚ)) * y (c / Nat.gcd c m)

theorem dvd_mul_iff_div_gcd_dvd {c m k : ℕ} (hc : 0 < c) :
    c ∣ m * k ↔ c / Nat.gcd c m ∣ k := by
  have hg : 0 < Nat.gcd c m := Nat.gcd_pos_of_pos_left _ hc
  obtain ⟨c', hc'⟩ := Nat.gcd_dvd_left c m
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_right c m
  set g := Nat.gcd c m with hgdef
  have hcop : Nat.Coprime c' m' := by
    have := Nat.coprime_div_gcd_div_gcd (m := c) (n := m) hg
    rwa [show c / g = c' from by rw [hc']; exact Nat.mul_div_cancel_left _ hg,
      show m / g = m' from by rw [hm']; exact Nat.mul_div_cancel_left _ hg] at this
  have e1 : c / g = c' := by rw [hc']; exact Nat.mul_div_cancel_left _ hg
  rw [e1]
  constructor
  · intro h
    have h2 : g * c' ∣ g * (m' * k) := by
      have : m * k = g * (m' * k) := by rw [hm']; ring
      rw [← hc', ← this]; exact h
    have h3 : c' ∣ m' * k := (Nat.mul_dvd_mul_iff_left hg).1 h2
    exact hcop.dvd_of_dvd_mul_left h3
  · intro h
    have h3 : c' ∣ m' * k := Dvd.dvd.mul_left h m'
    have h2 : g * c' ∣ g * (m' * k) := Nat.mul_dvd_mul_left g h3
    have : m * k = g * (m' * k) := by rw [hm']; ring
    rw [this]; rw [hc']; exact h2

/-- **The dilation in Smith coordinates.** For `m ≥ 1`, `c ≥ 1`:
`y_c(V_m x) = (1/m) y_{c / gcd(c,m)}(x)`. -/
theorem smith_dil {m : ℕ} (hm : 0 < m) (N : ℕ) (x : ℕ → ℚ) {c : ℕ} (hc : 0 < c) :
    smith (m * N) (dil m x) c = smithDil m (smith N x) c := by
  unfold smith smithDil
  have h1 : ∑ k' ∈ (Icc 1 (m * N)).filter (c ∣ ·), dil m x k' / k' =
      ∑ k' ∈ Icc 1 (m * N), (if m ∣ k' then
        (if c ∣ m * (k' / m) then x (k' / m) / ((m * (k' / m) : ℕ) : ℚ) else 0) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k' _ => ?_
    by_cases hd : m ∣ k'
    · obtain ⟨a, rfl⟩ := hd
      simp [dil, Nat.mul_div_cancel_left _ hm]
    · simp [dil, hd]
  rw [h1, sum_dil hm N (fun k => if c ∣ m * k then x k / ((m * k : ℕ) : ℚ) else 0)]
  beta_reduce
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : 0 < k := (mem_Icc.1 hk).1
  have hiff := dvd_mul_iff_div_gcd_dvd (m := m) (k := k) hc
  by_cases h : c / Nat.gcd c m ∣ k
  · rw [if_pos (hiff.2 h), if_pos h]
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk0.ne'
    push_cast
    field_simp
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]; simp

theorem smithDil_one (y : ℕ → ℚ) : smithDil 1 y = y := by
  funext c; simp [smithDil]

theorem div_gcd_comp (m n c : ℕ) (hc : 0 < c) :
    c / Nat.gcd c m / Nat.gcd (c / Nat.gcd c m) n = c / Nat.gcd c (m * n) := by
  have hg : 0 < Nat.gcd c m := Nat.gcd_pos_of_pos_left _ hc
  obtain ⟨c', hc'⟩ := Nat.gcd_dvd_left c m
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_right c m
  set g := Nat.gcd c m with hgdef
  have hcop : Nat.Coprime c' m' := by
    have := Nat.coprime_div_gcd_div_gcd (m := c) (n := m) hg
    rwa [show c / g = c' from by rw [hc']; exact Nat.mul_div_cancel_left _ hg,
      show m / g = m' from by rw [hm']; exact Nat.mul_div_cancel_left _ hg] at this
  have e1 : c / g = c' := by rw [hc']; exact Nat.mul_div_cancel_left _ hg
  rw [e1]
  have e2 : Nat.gcd c (m * n) = g * Nat.gcd c' n := by
    have : m * n = g * (m' * n) := by rw [hm']; ring
    rw [this]
    conv_lhs => rw [hc']
    rw [Nat.gcd_mul_left, Nat.Coprime.gcd_mul_left_cancel_right n hcop.symm]
  rw [e2]
  conv_rhs => rw [hc']
  rw [Nat.mul_div_mul_left _ _ hg]

theorem smithDil_mul (m n : ℕ) (y : ℕ → ℚ) (c : ℕ) :
    smithDil m (smithDil n y) c = smithDil (m * n) y c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [smithDil]
    ring
  unfold smithDil
  rw [div_gcd_comp m n c hc]
  push_cast
  rw [one_div, one_div, one_div, mul_inv]
  ring

/-- **Properness of the dilation (coordinatewise).** For `m ≥ 2` every `V_m y` has equal coordinates at
`c = 1` and `c = m`, so the coordinate vector `e_1` is not in the range. -/
theorem smithDil_apply_one_eq_apply_self {m : ℕ} (hm : 1 ≤ m) (y : ℕ → ℚ) :
    smithDil m y 1 = smithDil m y m := by
  unfold smithDil
  have h : m / Nat.gcd m m = 1 := by rw [Nat.gcd_self]; exact Nat.div_self (by omega)
  rw [h]; simp

theorem sum_moebius_divisors (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, ((μ d : ℤ) : ℚ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) (moebius_mul_coe_zeta)
  simp only [mul_apply, one_apply] at h
  have h2 : ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℤ) * ((ζ x.2 : ℕ) : ℤ) = ∑ d ∈ n.divisors, (μ d : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal (fun i j => (μ i : ℤ) * ((ζ j : ℕ) : ℤ))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have : n / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
    simp [ArithmeticFunction.zeta_apply, this]
  simp only [natCoe_apply] at h
  rw [h2] at h
  by_cases h1 : n = 1
  · subst h1; simp
  · rw [if_neg h1]; simp [h1] at h; exact_mod_cast h

theorem sum_moebius_between {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    ∑ k ∈ d.divisors.filter (c ∣ ·), ((μ (d / k) : ℤ) : ℚ) = if d = c then 1 else 0 := by
  by_cases hcd : c ∣ d
  · obtain ⟨e, rfl⟩ := hcd
    have he : 0 < e := Nat.pos_of_mul_pos_left hd
    have hre : ∑ k ∈ (c * e).divisors.filter (c ∣ ·), ((μ (c * e / k) : ℤ) : ℚ)
        = ∑ j ∈ e.divisors, ((μ (e / j) : ℤ) : ℚ) := by
      refine Finset.sum_nbij' (fun k => k / c) (fun j => c * j) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
        obtain ⟨hkd, _⟩ := Nat.mem_divisors.1 hk1
        obtain ⟨a, rfl⟩ := hk2
        rw [Nat.mul_div_cancel_left _ hc]
        exact Nat.mem_divisors.2 ⟨(Nat.mul_dvd_mul_iff_left hc).1 hkd, he.ne'⟩
      · intro j hj
        obtain ⟨hj1, _⟩ := Nat.mem_divisors.1 hj
        exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨Nat.mul_dvd_mul_left c hj1, hd.ne'⟩, dvd_mul_right c j⟩
      · intro k hk
        obtain ⟨_, hk2⟩ := Finset.mem_filter.1 hk
        exact Nat.mul_div_cancel' hk2
      · intro j _
        exact Nat.mul_div_cancel_left _ hc
      · intro k hk
        obtain ⟨_, hk2⟩ := Finset.mem_filter.1 hk
        obtain ⟨a, rfl⟩ := hk2
        rw [Nat.mul_div_cancel_left _ hc, Nat.mul_div_mul_left _ _ hc]
    rw [hre]
    have := Nat.sum_div_divisors e (fun j => ((μ j : ℤ) : ℚ))
    rw [this, sum_moebius_divisors e he]
    by_cases he1 : e = 1
    · subst he1; simp
    · rw [if_neg he1, if_neg]
      intro h
      apply he1
      have : c * e = c * 1 := by rw [h, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hc this
  · have hne : d ≠ c := fun h => hcd (h ▸ dvd_refl d)
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    exact absurd (hk2.trans (Nat.dvd_of_mem_divisors hk1)) hcd

/-- For `m ≥ 2` the unit coordinate vector `e_1` is not of the form `V_m y`: `V_m` is a proper isometry. -/
theorem smithDil_ne_unit {m : ℕ} (hm : 2 ≤ m) (y : ℕ → ℚ) :
    smithDil m y ≠ fun c => if c = 1 then 1 else 0 := by
  intro h
  have h1 := smithDil_apply_one_eq_apply_self (by omega : 1 ≤ m) y
  rw [h] at h1
  have hm1 : m ≠ 1 := by omega
  simp [hm1] at h1

/-- **The explicit Möbius inverse of the Smith map:** `x_k = k Σ_{d ≤ N, k | d} μ(d/k) y_d`. -/
def invSmith (N : ℕ) (y : ℕ → ℚ) (k : ℕ) : ℚ :=
  (k : ℚ) * ∑ d ∈ (Icc 1 N).filter (k ∣ ·), ((μ (d / k) : ℤ) : ℚ) * y d

/-- `smith ∘ invSmith = id` on `[1, N]`: the Smith map is onto. -/
theorem smith_invSmith (N : ℕ) (y : ℕ → ℚ) {c : ℕ} (hc : c ∈ Icc 1 N) :
    smith N (invSmith N y) c = y c := by
  have hc0 : 0 < c := (mem_Icc.1 hc).1
  unfold smith invSmith
  have step : ∀ k ∈ (Icc 1 N).filter (c ∣ ·),
      (k : ℚ) * (∑ d ∈ (Icc 1 N).filter (k ∣ ·), ((μ (d / k) : ℤ) : ℚ) * y d) / k =
      ∑ d ∈ Icc 1 N, (if k ∣ d then ((μ (d / k) : ℤ) : ℚ) * y d else 0) := by
    intro k hk
    have hk0 : (k : ℚ) ≠ 0 := by
      have := (mem_Icc.1 (mem_filter.1 hk).1).1
      exact_mod_cast (by omega : k ≠ 0)
    rw [mul_div_cancel_left₀ _ hk0, Finset.sum_filter]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  have inner : ∀ d ∈ Icc 1 N,
      (∑ k ∈ (Icc 1 N).filter (c ∣ ·), (if k ∣ d then ((μ (d / k) : ℤ) : ℚ) * y d else 0)) =
      if d = c then y d else 0 := by
    intro d hd
    have hd0 : 0 < d := (mem_Icc.1 hd).1
    rw [← Finset.sum_filter]
    have hset : ((Icc 1 N).filter (c ∣ ·)).filter (· ∣ d) = d.divisors.filter (c ∣ ·) := by
      ext k
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hck⟩, hkd⟩; exact ⟨⟨hkd, hd0.ne'⟩, hck⟩
      · rintro ⟨⟨hkd, _⟩, hck⟩
        have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkd hd0
        exact ⟨⟨⟨hk0, (Nat.le_of_dvd hd0 hkd).trans (mem_Icc.1 hd).2⟩, hck⟩, hkd⟩
    rw [hset]
    simp_rw [← Finset.sum_mul]
    rw [sum_moebius_between hc0 hd0]
    by_cases h : d = c <;> simp [h]
  rw [Finset.sum_congr rfl inner]
  simp [hc]

theorem smith_eq_zero_of_gt (N : ℕ) (x : ℕ → ℚ) {e : ℕ} (he : N < e) : smith N x e = 0 := by
  unfold smith
  refine Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
  have hk0 : 0 < k := (mem_Icc.1 hk1).1
  have : e ≤ k := Nat.le_of_dvd hk0 hk2
  have := (mem_Icc.1 hk1).2
  omega

/-- **The dilation is an isometry in Smith coordinates.** For `y` supported on `[1, N]`,
`Σ_{c ≤ mN} J₂(c) ((V_m y)_c)² = Σ_{d ≤ N} J₂(d) y_d²`. -/
theorem smithDil_norm {m : ℕ} (hm : 0 < m) (N : ℕ) (y : ℕ → ℚ) (hy : ∀ e, N < e → y e = 0) :
    ∑ c ∈ Icc 1 (m * N), (J2 c : ℚ) * (smithDil m y c) ^ 2 = ∑ d ∈ Icc 1 N, (J2 d : ℚ) * (y d) ^ 2 := by
  set x := invSmith N y with hx
  have hQ := Q_dil hm N x
  rw [Q_eq_smith, Q_eq_smith] at hQ
  have h12 : ∑ c ∈ Icc 1 (m * N), (J2 c : ℚ) * (smith (m * N) (dil m x) c) ^ 2 =
      ∑ d ∈ Icc 1 N, (J2 d : ℚ) * (smith N x d) ^ 2 := by linarith
  have hy' : ∀ e, 1 ≤ e → smith N x e = y e := by
    intro e he
    by_cases hN : e ≤ N
    · exact smith_invSmith N y (mem_Icc.2 ⟨he, hN⟩)
    · rw [smith_eq_zero_of_gt N x (by omega), hy e (by omega)]
  have h12' : ∑ d ∈ Icc 1 N, (J2 d : ℚ) * (smith N x d) ^ 2 = ∑ d ∈ Icc 1 N, (J2 d : ℚ) * (y d) ^ 2 :=
    Finset.sum_congr rfl fun d hd => by rw [hy' d (mem_Icc.1 hd).1]
  rw [← h12.trans h12']
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc0 : 0 < c := (mem_Icc.1 hc).1
  rw [smith_dil hm N x hc0]
  have he : 1 ≤ c / Nat.gcd c m := Nat.div_pos (Nat.gcd_le_left _ hc0) (Nat.gcd_pos_of_pos_left _ hc0)
  unfold smithDil
  rw [hy' _ he]

/-- **The fibre norm identity** `Σ_{c : c/gcd(c,m) = d} J₂(c) = m² J₂(d)`, a consequence of the isometry
and the surjectivity of the Smith map (no case analysis on primes). -/
theorem fibre_J2 {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    ∑ c ∈ (Icc 1 (m * d)).filter (fun c => c / Nat.gcd c m = d), (J2 c : ℚ) = (m : ℚ) ^ 2 * J2 d := by
  have h := smithDil_norm hm d (fun e => if e = d then 1 else 0) (fun e he => by
    have : e ≠ d := by omega
    simp [this])
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Finset.sum_filter] at *
  have rhs : ∑ x ∈ Icc 1 d, (J2 x : ℚ) * ((fun e => if e = d then (1 : ℚ) else 0) x) ^ 2 = J2 d := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_Icc.2 ⟨hd, le_refl d⟩) h
  rw [rhs] at h
  have lhs : ∑ c ∈ Icc 1 (m * d), (J2 c : ℚ) * (smithDil m (fun e => if e = d then (1 : ℚ) else 0) c) ^ 2 =
      (1 / (m : ℚ)) ^ 2 * ∑ c ∈ Icc 1 (m * d), (if c / Nat.gcd c m = d then (J2 c : ℚ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold smithDil
    by_cases hcd : c / Nat.gcd c m = d
    · simp [hcd]; ring
    · simp [hcd]
  rw [lhs] at h
  field_simp at h
  linarith

end GppSmith

#print axioms GppSmith.smith_dil
#print axioms GppSmith.smithDil_mul
#print axioms GppSmith.smith_invSmith
#print axioms GppSmith.smithDil_norm
#print axioms GppSmith.fibre_J2
#print axioms GppSmith.smithDil_ne_unit
